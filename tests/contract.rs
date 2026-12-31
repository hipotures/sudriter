//! Exercise the actual process boundary with a private runner directory.
use serde_json::Value;
use std::{
    fs,
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use sudriter_telemetry::{Control, uid};
fn sandbox() -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runs")
        .join(uid().unwrap());
    fs::create_dir_all(dir.join(".a2")).unwrap();
    dir.canonicalize().unwrap()
}
#[test]
fn top_level_examples_run_in_order() {
    let exe = env!("CARGO_BIN_EXE_sudriter");
    let help = Command::new(exe).arg("--help").output().unwrap();
    assert!(help.status.success());
    let text = String::from_utf8(help.stdout).unwrap();
    let bare = Command::new(exe).output().unwrap();
    let bare = String::from_utf8([bare.stdout, bare.stderr].concat()).unwrap();
    let dir = sandbox();
    let mut commands = Vec::new();
    for line in text
        .lines()
        .filter_map(|s| s.trim().strip_prefix("sudriter "))
    {
        assert!(bare.contains(line));
        let args: Vec<_> = line.split_ascii_whitespace().collect();
        commands.push(args[0]);
        let result = Command::new(exe)
            .current_dir(&dir)
            .env("VISUALIS_SPOOL", dir.join("spool"))
            .env("CUDA_VISIBLE_DEVICES", "")
            .args(&args)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{line} failed: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        if args[0] == "generate" {
            continue;
        }
        let out: Value = serde_json::from_slice(&result.stdout).unwrap();
        match args[0] {
            "rank" => {
                assert_eq!(out["verdict"], "EXACT");
                assert_eq!(out["rank"], 7);
            }
            "solve" => assert_eq!(out["verdict"], "UNSAT"),
            "verify" => assert_eq!(out["verdict"], "OK"),
            "bench" => assert!(!out["samples"].as_array().unwrap().is_empty()),
            _ => panic!("unexpected command in help"),
        }
    }
    assert_eq!(commands, ["generate", "rank", "solve", "verify", "bench"]);
}
fn job(dir: &Path) -> Command {
    rank_job(dir, "off")
}
fn rank_job(dir: &Path, gpu: &str) -> Command {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/canonical.json")
        .canonicalize()
        .unwrap();
    let mut c = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    c.current_dir(dir)
        .env("A2_SESSION", "sudriter-contract")
        .env("A2_RUN_ID", "568ded72-9667-43df-a6fc-d2298247550c")
        .env("A2_HEARTBEAT", dir.join("heartbeat"))
        .env("VISUALIS_SPOOL", dir.join("spool"))
        .arg("rank")
        .arg(path)
        .args(["--gpu", gpu])
        .args(["--time-limit", "6", "--threads", "4", "--warmup-secs", "2"]);
    c
}
fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}
fn inspect(dir: &Path, status: &str) -> PathBuf {
    let reg = fs::read_to_string(dir.join(".a2/visualis-experiment")).unwrap();
    let id = reg
        .trim_end()
        .strip_prefix("568ded72-9667-43df-a6fc-d2298247550c ")
        .unwrap();
    let batch = dir.join("spool").join(id);
    let path = batch.join("definitions/00000001.json");
    let def = read(&path);
    assert_eq!(def["experiment_id"], id);
    assert_eq!(def["session"]["id"], "sudriter-contract");
    assert_eq!(def["layout"][0]["panels"].as_array().unwrap().len(), 6);
    assert_eq!(
        def["layout"][0]["panels"][0]["widgets"],
        serde_json::json!(["best", "lower", "gap", "target", "verdict", "stage"])
    );
    let widgets = def["widgets"].as_array().unwrap();
    assert_eq!(widgets.iter().filter(|w| w["kind"] == "kpi").count(), 6);
    for kpi in widgets.iter().filter(|w| w["kind"] == "kpi") {
        assert!(kpi["title"].as_str().unwrap().len() <= 7);
    }
    let mut terminal = 0;
    for file in fs::read_dir(batch.join("pending")).unwrap() {
        let path = file.unwrap().path();
        assert_eq!(path.extension().unwrap(), "json");
        let sample = read(&path);
        assert_eq!(sample["experiment_id"], id);
        let progress = &sample["datasets"]["progress"][0];
        let decision = &sample["datasets"]["decision"][0];
        for field in ["stage", "verdict"] {
            assert!(decision[field].as_str().unwrap().len() <= 7);
        }
        assert!(matches!(progress["gpu"].as_str(), Some("on" | "off")));
        assert_eq!(
            decision["gap"].as_u64(),
            progress["best"]
                .as_u64()
                .map(|r| r - progress["lower"].as_u64().unwrap())
        );
        if sample["status"] == status {
            terminal += 1;
            if status == "completed" {
                assert_eq!(decision["verdict"], "EXACT");
                assert_eq!(decision["stage"], "CHECKED");
                assert_eq!(decision["gap"], 0);
            } else if status == "interrupted" {
                assert_eq!(decision["verdict"], "UNKNOWN");
                assert_eq!(decision["stage"], "STOPPED");
            }
        }
    }
    assert_eq!(terminal, 1);
    assert_eq!(
        read(&dir.join("heartbeat")),
        read(&dir.join(".a2/progress.json"))
    );
    batch
}
#[test]
fn runner_rank() {
    let dir = sandbox();
    let r = job(&dir).output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let out: Value = serde_json::from_slice(&r.stdout).unwrap();
    assert_eq!(out["verdict"], "EXACT");
    assert_eq!(out["rank"], 15);
    assert_eq!(out["gpu"], false);
    assert_eq!(out["gpu_flips"], 0);
    assert_eq!(out["cpu_flips"], out["flips"]);
    let batch = inspect(&dir, "completed");
    assert_eq!(read(&dir.join("heartbeat"))["verified"], true);
    if std::env::var_os("SUDRITER_VALIDATE").is_some() {
        let r = Command::new("visualis-protocol")
            .arg("--check-layout")
            .arg(batch.join("definitions/00000001.json"))
            .args(
                fs::read_dir(batch.join("pending"))
                    .unwrap()
                    .map(|f| f.unwrap().path()),
            )
            .output()
            .unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    }
}
#[test]
fn gpu_selection_without_a_device() {
    let dir = sandbox();
    let forced = rank_job(&dir, "on")
        .env("CUDA_VISIBLE_DEVICES", "")
        .output()
        .unwrap();
    assert!(!forced.status.success());
    let error = String::from_utf8_lossy(&forced.stderr);
    assert!(
        error.contains("CUDA") || error.contains("CPU-only"),
        "{error}"
    );
    assert!(!error.contains("panicked"));
    let automatic = rank_job(&dir, "auto")
        .env("CUDA_VISIBLE_DEVICES", "")
        .output()
        .unwrap();
    assert!(
        automatic.status.success(),
        "{}",
        String::from_utf8_lossy(&automatic.stderr)
    );
    let out: Value = serde_json::from_slice(&automatic.stdout).unwrap();
    assert_eq!(out["gpu"], false);
    assert_eq!(out["gpu_batches"], 0);
    assert_eq!(out["verdict"], "EXACT");
    assert_eq!(out["rank"], 15);
}
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires a CUDA device"]
fn gpu_witness_and_independent_cpu_proof() {
    let dir = sandbox();
    let run = rank_job(&dir, "on")
        .args(["--witness", "witness.json"])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let out: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(out["verdict"], "EXACT");
    assert_eq!(out["rank"], 15);
    assert_eq!(out["sat_calls"], 0);
    assert_eq!(out["gpu"], true);
    assert_eq!(out["proof_workers"], 3);
    assert!(out["gpu_batches"].as_u64().unwrap() > 0);
    let device = out["gpu_flips"].as_u64().unwrap();
    assert!(device > 0);
    assert_eq!(out["flips"], out["cpu_flips"].as_u64().unwrap() + device);
    let tensor = sudriter_core::generate::ss(3).unwrap();
    let witness: Vec<sudriter_core::Term> =
        serde_json::from_value(read(&dir.join("witness.json"))).unwrap();
    assert_eq!(witness.len(), 15);
    assert!(sudriter_search::check_entries(&tensor, &witness));
    let compressed = fs::read(dir.join("boundary.sdt.zst")).unwrap();
    sudriter_cert::verify_bytes(&tensor, 14, &compressed).unwrap();
    let batch = inspect(&dir, "completed");
    let mut flips_reported = false;
    for file in fs::read_dir(batch.join("pending")).unwrap() {
        let sample = read(&file.unwrap().path());
        assert!(
            !sample
                .to_string()
                .contains(out["gpu_name"].as_str().unwrap())
        );
        flips_reported |= sample["datasets"]["walks"][0]["cuda"]
            .as_f64()
            .is_some_and(|x| x > 0.);
    }
    assert!(flips_reported);
}
#[test]
fn pause_resume_and_stop_priority() {
    use std::sync::atomic::Ordering::Relaxed;
    let dir = sandbox();
    let mut c = Control::install().unwrap();
    c.dir = Some(dir.clone());
    fs::write(dir.join("pause"), "").unwrap();
    c.check_markers().unwrap();
    assert!(c.paused.load(Relaxed) && dir.join("paused").exists());
    fs::remove_file(dir.join("pause")).unwrap();
    c.check_markers().unwrap();
    assert!(!c.paused.load(Relaxed) && !dir.join("paused").exists());
    fs::write(dir.join("pause"), "").unwrap();
    fs::write(dir.join("stop"), "").unwrap();
    c.check_markers().unwrap();
    assert!(c.interrupted.load(Relaxed) && !c.paused.load(Relaxed));
}
#[test]
fn stop_and_signals() {
    for signal in [0, libc::SIGINT, libc::SIGTERM] {
        let dir = sandbox();
        if signal == 0 {
            fs::write(dir.join(".a2/stop"), "").unwrap();
        }
        let mut child = job(&dir).stderr(Stdio::piped()).spawn().unwrap();
        let mut ready = String::new();
        let mut stderr = BufReader::new(child.stderr.take().unwrap());
        stderr.read_line(&mut ready).unwrap();
        assert!(ready.starts_with("Visualis "));
        if signal != 0 {
            // SAFETY: the PID is the live test child with registered handlers.
            assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
        }
        let status = child.wait().unwrap();
        assert_eq!(status.code(), Some(75));
        inspect(&dir, "interrupted");
        assert_eq!(
            read(&dir.join(".a2/checkpoint.json")),
            read(&dir.join("heartbeat"))
        );
        assert!(!dir.join(".a2/stop").exists());
        assert!(!dir.join("boundary.sdt.zst").exists());
    }
}
