//! Exercise the public JSON file boundary without touching any user state.
use serde_json::Value;
use std::{fs, path::Path, process::Command};

#[test]
fn analyze_once_and_reuse_for_both_objectives() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/analysis-tests")
        .join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    // Four coordinate terms collapse to one product.
    let input = br#"{"field":"f2","dims":[2,2,2],"bits":[1,1,1,1]}"#;
    fs::write(dir.join("tensor.json"), input).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&dir)
            .env("SUDRITER_STATE_DIR", dir.join("state"))
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env_remove("A2_HEARTBEAT")
            .args(args)
            .output()
            .unwrap()
    };
    let run = |args: &[&str]| -> Value {
        let out = invoke(args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let result = run(&["analyze", "tensor.json", "--out", "map.json"]);
    assert_eq!(result["seed_terms"], 1);
    let bytes = fs::read(dir.join("map.json")).unwrap();
    let map: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(run(&["research", "tensor.json"]), map);
    assert!(
        !invoke(&["analyse", "tensor.json", "--out", "map.json"])
            .status
            .success()
    );
    for (mode, expected) in [("solve", "SAT"), ("rank", "EXACT")] {
        let mut args = vec![
            mode,
            "tensor.json",
            "--analysis",
            "map.json",
            "--no-flips",
            "--threads",
            "1",
        ];
        if mode == "solve" {
            args.extend(["--cap", "1"]);
        }
        let row = run(&args);
        assert_eq!(row["analysis"]["seed_terms"], 1);
        assert_eq!(row["verdict"], expected);
        assert_eq!(row["rank"], 1);
    }
    assert!(
        !invoke(&[
            "rank",
            "tensor.json",
            "--analysis",
            "map.json",
            "--witness",
            "map.json"
        ])
        .status
        .success()
    );
    assert_eq!(bytes, fs::read(dir.join("map.json")).unwrap());
    assert_eq!(input.as_slice(), fs::read(dir.join("tensor.json")).unwrap());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn profiles_have_a_separate_clock_and_toggleable_series() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/analysis-tests")
        .join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    let t = sudriter_core::generate::ss(4).unwrap();
    fs::write(dir.join("ss4.json"), serde_json::to_vec(&t).unwrap()).unwrap();
    let run = |args: &[&str]| -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&dir)
            .env("SUDRITER_STATE_DIR", dir.join("state"))
            .env("VISUALIS_SPOOL", dir.join("spool"))
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env_remove("A2_HEARTBEAT")
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    run(&["analyse", "ss4.json", "--out", "map.json"]);
    let mut last = None::<String>;
    for interval in [None, Some("1"), Some("0")] {
        let mut args = vec![
            "solve",
            "ss4.json",
            "--analysis",
            "map.json",
            "--time-limit",
            "2",
            "--no-flips",
            "--cap",
            "27",
            "--threads",
            "2",
            "--frontier-mib",
            "256",
        ];
        if let Some(value) = interval {
            args.extend(["--analysis-secs", value]);
        }
        if let Some(id) = last.as_deref() {
            args.extend(["--resume", id]);
        }
        let result = run(&args);
        let id = result["experiment_id"].as_str().unwrap();
        let base = dir.join("spool").join(id);
        let read = |path| serde_json::from_slice::<Value>(&fs::read(path).unwrap()).unwrap();
        let def = read(base.join("definitions/00000001.json"));
        let chart = def["widgets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|w| w["id"] == "activation_counts")
            .unwrap();
        if interval.is_none() {
            assert!(chart["description"].as_str().unwrap().contains("60 s"));
        }
        let series = chart["option"]["series"].as_array().unwrap();
        assert_eq!(series.len(), 8);
        let selected = &chart["option"]["legend"]["selected"];
        for s in series {
            assert!(selected[s["name"].as_str().unwrap()].is_boolean());
        }
        assert_eq!(selected["Zero excess"], true);
        assert_eq!(selected["Two extra"], false);
        let mut samples = 0;
        for entry in fs::read_dir(base.join("pending")).unwrap() {
            let item = read(entry.unwrap().path());
            if let Some(rows) = item["datasets"]["analysis_profile"].as_array() {
                for row in rows {
                    assert_eq!(row["profiled"], 67581);
                    assert_eq!(row["minimum_masks"], 256);
                    let total: u64 = ["tight_a", "tight_b", "tight_c"]
                        .map(|k| row[k].as_u64().unwrap())
                        .iter()
                        .sum();
                    assert_eq!(row["tight"], total);
                    samples += 1;
                }
            }
        }
        if interval == Some("1") {
            assert!(samples >= 3);
        } else {
            assert_eq!(samples, 2);
        }
        last = Some(id.to_owned());
    }
    fs::remove_dir_all(&dir).unwrap();
}
