//! An offline proof-only search with an exhausted frontier must terminate cleanly
//! instead of spinning and flooding telemetry samples.
use serde_json::Value;
use std::{fs, path::Path, process::Command, time::Instant};

#[test]
fn exhausted_no_flips_frontier_exits_without_spinning_or_flooding_spool() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/proof-exhausted-tests")
        .join(sudriter_telemetry::uid().unwrap());
    let spool = dir.join("spool");
    fs::create_dir_all(&spool).unwrap();
    let t = sudriter_core::generate::mm(2, 3, 5).unwrap();
    fs::write(dir.join("mm235.json"), serde_json::to_vec(&t).unwrap()).unwrap();

    let started = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_sudriter"))
        .current_dir(&dir)
        .env("SUDRITER_STATE_DIR", dir.join("state"))
        .env("VISUALIS_SPOOL", &spool)
        .env_remove("A2_SESSION")
        .env_remove("A2_RUN_ID")
        .env_remove("A2_HEARTBEAT")
        .args([
            "rank",
            "mm235.json",
            "--warmup-secs",
            "0",
            "--no-flips",
            "--threads",
            "2",
            "--time-limit",
            "30",
            "--frontier-mib",
            "256",
            "--experiment",
            "Exhausted no-flips test",
        ])
        .output()
        .unwrap();
    let elapsed = started.elapsed();

    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(
        stderr.contains("Proof frontier exhausted"),
        "expected diagnostic on stderr, got: {stderr}"
    );
    assert!(
        elapsed.as_secs() < 15,
        "expected prompt exit, took {elapsed:?}"
    );

    let row: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(row["verdict"], "UNKNOWN");
    assert_eq!(row["rule"], "ProofExhausted");
    assert_eq!(row["cap"], 29);

    let id = row["experiment_id"].as_str().unwrap();
    let pending = spool.join(id).join("pending");
    let sample_count = fs::read_dir(&pending).unwrap().count();
    assert!(
        sample_count <= 5,
        "expected only boundary/end samples, found {sample_count} in {}",
        pending.display()
    );

    fs::remove_dir_all(dir).unwrap();
}
