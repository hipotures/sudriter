//! Incremental orbit propagation belongs to the running scheduler, never to its checkpoint.
use serde_json::Value;
use std::{fs, path::Path, process::Command};

#[test]
fn orbit_propagate_is_opt_in_and_isolated_from_checkpoints() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/orbit-propagate-tests")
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

    // Enabled with default depth limit (8).
    let first = run(&[
        "--time-limit",
        "3",
        "--orbit-propagate",
        "--experiment",
        "Incremental orbit propagation test",
    ]);
    let stats = &first["orbit_propagate"];
    assert_eq!(stats["depth_limit"], 8);
    assert!(stats["queued"].as_u64().unwrap() >= 1);
    assert!(stats["completed"].as_u64().unwrap() >= 1);
    assert!(first.get("revalidation").is_none());

    let manifest = dir.join(first["checkpoint"].as_str().unwrap());
    let original = fs::read(&manifest).unwrap();
    assert!(
        !std::str::from_utf8(&original)
            .unwrap()
            .contains("\"orbit_propagate\"")
    );

    // Resume with unlimited depth (=0).
    let id = first["experiment_id"].as_str().unwrap();
    let second = run(&[
        "--resume",
        id,
        "--time-limit",
        "2",
        "--orbit-propagate=0",
    ]);
    assert_eq!(second["resumed_from"], id);
    assert!(second["orbit_propagate"]["depth_limit"].is_null());
    assert!(second["orbit_propagate"]["queued"].as_u64().unwrap() >= 1);

    // Resume with option omitted: disabled cleanly, original manifest untouched.
    let third = run(&[
        "--resume",
        second["experiment_id"].as_str().unwrap(),
        "--time-limit",
        "1",
    ]);
    assert!(third.get("orbit_propagate").is_none());
    assert_eq!(fs::read(manifest).unwrap(), original);
    fs::remove_dir_all(dir).unwrap();
}
