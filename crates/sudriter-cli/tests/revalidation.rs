//! Periodic checks belong to the running scheduler, never to its checkpoint.
use serde_json::Value;
use std::{fs, path::Path, process::Command};

#[test]
fn live_passes_and_resume_use_separate_timers() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/revalidation-tests")
        .join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    let t = sudriter_core::generate::mm(3, 3, 3).unwrap();
    fs::write(dir.join("tensor.json"), serde_json::to_vec(&t).unwrap()).unwrap();
    let run = |args: &[&str]| -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&dir)
            .env("SUDRITER_STATE_DIR", dir.join("state"))
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env_remove("A2_HEARTBEAT")
            .args([
                "solve",
                "tensor.json",
                "--cap",
                "22",
                "--no-flips",
                "--threads",
                "2",
                "--frontier-mib",
                "512",
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let row: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(row["verdict"], "UNKNOWN");
        row
    };
    let first = run(&[
        "--time-limit",
        "3",
        "--revalidate-secs",
        "1",
        "--experiment",
        "Periodic revalidation and checkpoint isolation",
    ]);
    let stats = &first["revalidation"];
    assert_eq!(stats["interval_s"], 1);
    assert!(stats["passes"].as_u64().unwrap() >= 1);
    assert!(stats["total_s"].as_f64().unwrap() > 0.0);
    let manifest = dir.join(first["checkpoint"].as_str().unwrap());
    let original = fs::read(&manifest).unwrap();
    assert!(
        !std::str::from_utf8(&original)
            .unwrap()
            .contains("\"revalidation\"")
    );
    let id = first["experiment_id"].as_str().unwrap();
    let second = run(&[
        "--resume",
        id,
        "--time-limit",
        "1",
        "--revalidate-secs",
        "60",
    ]);
    assert_eq!(second["resumed_from"], id);
    assert!(second["frontier"]["restored"].as_u64().unwrap() > 0);
    assert_eq!(second["revalidation"]["interval_s"], 60);
    assert_eq!(second["revalidation"]["passes"], 0);
    assert_eq!(second["revalidation"]["total_s"], 0.0);
    let third = run(&[
        "--resume",
        second["experiment_id"].as_str().unwrap(),
        "--time-limit",
        "1",
    ]);
    assert!(third.get("revalidation").is_none());
    assert_eq!(fs::read(manifest).unwrap(), original);
    fs::remove_dir_all(dir).unwrap();
}
