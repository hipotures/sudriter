//! Replay a branched proof in a process with no access to the solver cache.
use serde_json::Value;
use std::{fs, path::Path, process::Command};
use sudriter_cert::{Step, decode, encode};
use sudriter_core::frontier::testing::branched;

// Coordinate changes do not count as levels of geometric descent.
fn nested_cover(p: &mut Step, depth: usize) -> Option<&mut Vec<Step>> {
    match p {
        Step::Project(_, _, child) | Step::Swap(_, child) => nested_cover(child, depth),
        Step::Cover(_, _, children) => {
            assert!(children.len() >= 2, "expected a branching cover");
            if depth == 1 {
                Some(children)
            } else {
                children
                    .iter_mut()
                    .find_map(|child| nested_cover(child, depth + 1))
            }
        }
        _ => None,
    }
}

#[test]
fn cached_quotients_replay_and_reject_missing_or_invalid_evidence() {
    let (tensor, cap, proof, hits) = branched();
    assert!(hits > 0, "the proof must reuse a closed quotient");
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runs")
        .join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor).unwrap()).unwrap();

    let verify = |file: &str, step: &Step| {
        // Even the corrupt proofs must have a valid encoding and transport digest.
        let (bytes, _) = encode(&tensor, cap, step).unwrap();
        assert_eq!(&decode(&tensor, cap, &bytes).unwrap().0, step);
        fs::write(dir.join(file), bytes).unwrap();
        Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&dir)
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env_remove("A2_HEARTBEAT")
            .env("VISUALIS_SPOOL", dir.join("spool"))
            .args(["verify", "input.json", "--cap", &cap.to_string()])
            .args(["--cert", file, "--threads", "4"])
            .output()
            .unwrap()
    };
    let valid = verify("cached.sdt.zst", &proof);
    assert!(
        valid.status.success(),
        "{}",
        String::from_utf8_lossy(&valid.stderr)
    );
    let out: Value = serde_json::from_slice(&valid.stdout).unwrap();
    assert_eq!(out["verdict"], "OK");

    let mut missing = proof.clone();
    nested_cover(&mut missing, 0)
        .expect("two nested covers")
        .pop()
        .unwrap();
    let mut invalid = proof;
    nested_cover(&mut invalid, 0).unwrap()[0] = Step::Flat(3);
    for (file, step, reason) in [
        ("missing.sdt.zst", missing, "cover"),
        ("invalid.sdt.zst", invalid, "axis"),
    ] {
        let rejected = verify(file, &step);
        let error = String::from_utf8_lossy(&rejected.stderr);
        assert_eq!(rejected.status.code(), Some(1), "{file}: {error}");
        assert!(error.contains(reason), "{file}: {error}");
    }
}
