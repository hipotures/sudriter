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
fn job(dir: &Path) -> Command {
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
        .args(["--gpu", "off"])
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
    let mut terminal = 0;
    for file in fs::read_dir(batch.join("pending")).unwrap() {
        let path = file.unwrap().path();
        assert_eq!(path.extension().unwrap(), "json");
        let sample = read(&path);
        assert_eq!(sample["experiment_id"], id);
        if sample["status"] == status {
            terminal += 1;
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
