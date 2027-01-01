//! Linux sampling wrapper for a fixed-duration proof benchmark. Compile with rustc.
//! Arguments: output prefix, duration (seconds), binary, then solve arguments.
//! The child publishes its own Visualis trace and writes the normal result JSON.
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    process::Command,
    sync::mpsc,
    time::{Duration, Instant},
};

fn main() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let prefix = args.next().expect("output prefix");
    let seconds = args.next().unwrap();
    let span = Duration::from_secs(seconds.parse().unwrap());
    let hz: u64 = String::from_utf8(Command::new("getconf").arg("CLK_TCK").output()?.stdout)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let mut file = File::create(format!("{prefix}.ps"))?;
    let mut child = Command::new(args.next().unwrap())
        .args(args)
        .args(["--time-limit", &seconds])
        .stdout(File::create(format!("{prefix}.json"))?)
        .spawn()?;
    let pid = child.id().to_string();
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(child.wait());
    });
    let start = Instant::now();
    let (mut samples, mut blocked, mut threads) = (0, 0, 0);
    let mut cores = 0.;
    let mut status = None;
    while start.elapsed() < span {
        if let Ok(result) = rx.recv_timeout(Duration::from_millis(100)) {
            status = Some(result);
            break;
        }
        let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
            break;
        };
        let ticks: u64 = stat
            .rsplit_once(')')
            .unwrap()
            .1
            .split_whitespace()
            .skip(11)
            .take(2)
            .map(|s| s.parse::<u64>().unwrap())
            .sum();
        let elapsed = start.elapsed().as_secs_f64();
        cores = ticks as f64 / hz as f64 / elapsed;
        let output = Command::new("ps")
            .args(["-L", "-p", &pid, "-o", "tid=,stat=,wchan:32=,comm="])
            .output()?;
        let rows = String::from_utf8_lossy(&output.stdout);
        samples += 1;
        threads += rows.lines().count();
        blocked += rows.matches("futex_do_wait").count();
        writeln!(file, "{elapsed:.6} {ticks}\n{rows}")?;
    }
    let status = status.unwrap_or_else(|| rx.recv().unwrap())?;
    println!(
        "samples={samples} cores={cores:.3} blocked={blocked}/{threads} mean_waiters={:.2}",
        blocked as f64 / samples as f64
    );
    assert!(status.success());
    Ok(())
}
