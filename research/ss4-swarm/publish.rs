//! Run a short SS4 check. Only pass programs printing shareable research results.
//! Build with rustc --edition 2024 -O publish.rs -o publish.
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    os::unix::{ffi::OsStrExt, process::ExitStatusExt},
    path::Path,
    process::{self, Command},
    time::Instant,
};

fn read(cmd: &str, args: &[&str]) -> String {
    let v = Command::new(cmd).args(args).output().unwrap();
    assert!(v.status.success(), "{cmd} failed");
    String::from_utf8(v.stdout).unwrap().trim().into()
}
fn uuid() -> String {
    fs::read_to_string("/proc/sys/kernel/random/uuid")
        .unwrap()
        .trim()
        .into()
}
fn quote(s: &str) -> String {
    let mut value = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                value.push('\\');
                value.push(c);
            }
            c if c < ' ' => value.push_str(&format!("\\u{:04x}", c as u32)),
            _ => value.push(c),
        }
    }
    value.push('"');
    value
}
fn publish(path: &Path, doc: &str) -> io::Result<()> {
    unsafe extern "C" {
        fn renameat2(oldfd: i32, old: *const i8, newfd: i32, new: *const i8, flags: u32) -> i32;
    }
    assert!(doc.len() < 1_048_576);
    let dir = path.parent().unwrap();
    fs::create_dir_all(dir)?;
    let tmp = dir.join(format!(".{}.tmp", uuid()));
    let mut file = File::create_new(&tmp)?;
    file.write_all(doc.as_bytes())?;
    file.sync_all()?;
    let name = |p: &Path| std::ffi::CString::new(p.as_os_str().as_bytes()).unwrap();
    // Linux AT_FDCWD and RENAME_NOREPLACE
    if unsafe { renameat2(-100, name(&tmp).as_ptr(), -100, name(path).as_ptr(), 1) } != 0 {
        return Err(io::Error::last_os_error());
    }
    File::open(dir)?.sync_all()
}
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    assert!(args.len() >= 3, "publish GROUP TITLE PROGRAM [args]");
    let group = &args[0];
    assert!(["orbit", "shallow", "lifting", "checks"].contains(&group.as_str()));
    let rev = read("git", &["rev-parse", "--short=7", "HEAD"]);
    let spool = env::var("VISUALIS_SPOOL").unwrap_or_else(|_| read("visualis", &["spool"]));
    let id = format!("ss4-{group}-{}", uuid());
    let local = Path::new(".visualis").join(&id);
    let global = Path::new(&spool).join(&id);
    let title = quote(&format!("SS4 {group} | {} ({rev})", args[1]));
    let definition = format!(
        r#"{{
 "protocol_version":1,"experiment_id":"{id}","version":1,"title":{title},
 "description":"Short SS4 verification at revision {rev}. Summary shows up to 160 lines of 512 characters each. Exact data stay in the local research directory.",
 "session":{{"id":"ss4-swarm","title":"SS4 over F2","group_id":"{group}","group_title":"SS4 {group}"}},
 "datasets":[{{"id":"state","mode":"append","dimensions":[
 {{"id":"time","type":"time"}},{{"id":"wall","type":"number","unit":"s","min":0,"precision":5}},
 {{"id":"exit","type":"integer","nullable":true}}]}},
 {{"id":"results","mode":"snapshot","dimensions":[{{"id":"line","type":"integer"}},{{"id":"result","type":"string"}}]}}],
 "widgets":[{{"id":"duration","kind":"kpi","title":"Elapsed seconds","datasets":["state"],"field":"wall","reduce":"last"}},
 {{"id":"code","kind":"kpi","title":"Exit code","datasets":["state"],"field":"exit","reduce":"last"}},
 {{"id":"summary","kind":"table","title":"Experiment results","datasets":["results"]}}],
 "layout":[{{"title":"SS4 over F2","panels":[{{"title":"Execution","columns":2,"widgets":["duration","code"]}},{{"title":"Evidence","columns":1,"widgets":["summary"]}}]}}]}}"#
    );
    let def = "definitions/00000001.json";
    let lc = local.join(def);
    let validate = |paths: &[&Path]| {
        let v = Command::new("visualis")
            .args(["validate", "--check-layout"])
            .args(paths)
            .output()
            .unwrap();
        assert!(
            v.status.success(),
            "Visualis validation failed: {}",
            String::from_utf8_lossy(&v.stderr)
        );
    };
    publish(&lc, &definition)?;
    validate(&[&lc]);
    publish(&global.join(def), &definition)?;
    let measure = |status: &str, seconds: f64, code: &str, rows: &str| -> io::Result<()> {
        let mid = uuid();
        let now = read("date", &["-u", "+%Y-%m-%dT%H:%M:%S.%3NZ"]);
        let doc = format!(
            r#"{{"protocol_version":1,"experiment_id":"{id}","measurement_id":"{mid}",
 "definition_version":1,"observed_at":"{now}","status":"{status}",
 "datasets":{{"state":[{{"time":"{now}","wall":{seconds},"exit":{code}}}],"results":[{rows}]}}}}"#
        );
        let rel = format!("pending/{mid}.json");
        let sample = local.join(&rel);
        publish(&sample, &doc)?;
        validate(&[&lc, &sample]);
        publish(&global.join(rel), &doc)?;
        eprintln!("Visualis validated and published {id} {status} {seconds:.4}s");
        Ok(())
    };
    measure("running", 0.0, "null", "")?;
    let start = Instant::now();
    let output = Command::new(&args[2])
        .args(&args[3..])
        .stderr(process::Stdio::inherit())
        .output();
    let wall = start.elapsed().as_secs_f64();
    let output = match output {
        Ok(v) => v,
        Err(e) => {
            measure("failed", wall, "127", "")?;
            return Err(e);
        }
    };
    let code = output
        .status
        .code()
        .unwrap_or_else(|| 128 + output.status.signal().unwrap_or_default());
    let rows = String::from_utf8_lossy(&output.stdout)
        .lines()
        .take(160)
        .enumerate()
        .map(|(i, l)| {
            format!(
                r#"{{"line":{},"result":{}}}"#,
                i + 1,
                quote(&l.chars().take(512).collect::<String>())
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    measure(
        if code == 0 { "completed" } else { "failed" },
        wall,
        &code.to_string(),
        &rows,
    )?;
    io::stdout().write_all(&output.stdout)?;
    process::exit(code)
}
