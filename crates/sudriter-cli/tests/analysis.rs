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
        let id = row["experiment_id"].as_str().unwrap();
        let marker = dir.join("state").join(format!("{id}.resolved"));
        let receipt: Value = serde_json::from_slice(&fs::read(marker).unwrap()).unwrap();
        assert_eq!(receipt["analysis"], row["analysis"]);
        assert_eq!(row["analysis"]["interval_s"], 60);
        let path = row["analysis"]["file"].as_str().unwrap();
        let export: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        assert_eq!(export["snapshot"]["verdict"], expected);
        assert_eq!(export["snapshot"]["model"].as_array().unwrap().len(), 1);
        assert_eq!(export["axes"], map["axes"]);
        assert_eq!(export["checksum"], map["checksum"]);
        assert_eq!(
            run(&["rank", "tensor.json", "--analysis", path, "--no-flips"])["rank"],
            1
        );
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
    let auto = run(&["rank", "tensor.json", "--analysis-secs", "60", "--no-flips"]);
    assert_eq!(auto["analysis"]["interval_s"], 60);
    assert_eq!(auto["rank"], 1);
    // An unavailable export directory must not prevent persisting the result.
    let folder = dir.join("state/analysis");
    fs::rename(&folder, dir.join("saved")).unwrap();
    fs::write(&folder, b"occupied").unwrap();
    let row = run(&["rank", "tensor.json", "--analysis-secs", "0", "--no-flips"]);
    assert_eq!(row["verdict"], "EXACT");
    assert!(row["analysis"]["export_error"].is_string());
    assert_eq!(fs::read(folder).unwrap(), b"occupied");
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

    let mut last = None::<String>;
    for (interval, expected) in [
        (Some("60"), 60),
        (Some("1"), 1),
        (None, 1),
        (Some("0"), 0),
        (Some("off"), -1),
    ] {
        let mut args = vec![
            "solve",
            "ss4.json",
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
        match interval {
            Some("off") => args.push("--no-analysis"),
            Some(value) => args.extend(["--analysis-secs", value]),
            None => (),
        }
        if let Some(id) = last.as_deref() {
            args.extend(["--resume", id]);
        }
        let result = run(&args);
        let id = result["experiment_id"].as_str().unwrap();
        let base = dir.join("spool").join(id);
        let read = |path| serde_json::from_slice::<Value>(&fs::read(path).unwrap()).unwrap();
        let def = read(base.join("definitions/00000001.json"));
        if expected == 60 {
            // Mirror a recovered Visualis segment with a fresh ID. The
            // solver must continue to use its original checkpoint ID.
            let alias = "recovered-ss4";
            let mut mirror = def.clone();
            mirror["experiment_id"] = serde_json::json!(alias);
            let folder = dir.join("spool").join(alias).join("definitions");
            fs::create_dir_all(&folder).unwrap();
            fs::write(
                folder.join("00000001.json"),
                serde_json::to_vec(&mirror).unwrap(),
            )
            .unwrap();
            let links = dir.join("state/visualis");
            fs::create_dir_all(&links).unwrap();
            fs::write(links.join(id), format!("{alias}\n")).unwrap();
        } else if interval == Some("1") {
            assert_eq!(def["continuation"]["from"], "recovered-ss4");
            assert_eq!(result["resumed_from"], last.as_deref().unwrap());
        } else {
            assert_eq!(def["continuation"]["from"], last.as_deref().unwrap());
        }
        let checkpoint = read(
            result["checkpoint"]
                .as_str()
                .map(std::path::PathBuf::from)
                .unwrap(),
        );
        assert_eq!(checkpoint["analysis"], result["analysis"]);
        if expected == -1 {
            assert!(result.get("analysis").is_none());
            assert!(
                !def["widgets"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|w| w["id"] == "activation_counts")
            );
            break;
        }
        let summary = &result["analysis"];
        assert_eq!(summary["interval_s"], expected);
        let path = std::path::PathBuf::from(summary["file"].as_str().unwrap());
        let export = read(path.clone());
        assert_eq!(
            export["snapshot"]["analysis"]["profile"],
            summary["profile"]
        );
        assert_eq!(export["snapshot"]["model"], checkpoint["model"]);
        assert_eq!(export["snapshot"]["experiment_id"], id);
        // Keep only the checkpoint before resuming.
        fs::remove_file(path).unwrap();
        let fields = |name: &str| {
            def["datasets"]
                .as_array()
                .unwrap()
                .iter()
                .find(|d| d["id"] == name)
                .unwrap()["dimensions"]
                .as_array()
                .unwrap()
                .iter()
                .map(|d| d["id"].as_str().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            fields("analysis_profile"),
            [
                "wall",
                "sample_terms",
                "plateau_s",
                "profiled",
                "tight",
                "one_extra",
                "two_extra",
                "tight_a",
                "tight_b",
                "tight_c",
                "minimum_masks",
                "minimum_tight",
                "minimum_one_extra",
            ]
        );
        assert_eq!(fields("analysis_motion").len(), 18);
        let chart = def["widgets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|w| w["id"] == "activation_counts")
            .unwrap();
        if expected == 60 {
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
        let dynamics = def["widgets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|w| w["id"] == "walk_returns")
            .unwrap();
        assert_eq!(dynamics["option"]["series"].as_array().unwrap().len(), 4);
        assert_eq!(dynamics["datasets"][0], "analysis_motion");
        assert_eq!(chart["datasets"][0], "analysis_profile");
        let mut samples = 0;
        for entry in fs::read_dir(base.join("pending")).unwrap() {
            let item = read(entry.unwrap().path());
            if let Some(rows) = item["datasets"]["analysis_profile"].as_array() {
                for row in rows {
                    assert_eq!(row["profiled"], 67581);
                    let motion = &item["datasets"]["analysis_motion"][0];
                    assert_eq!(row.as_object().unwrap().len(), 13);
                    assert_eq!(motion.as_object().unwrap().len(), 18);
                    assert_eq!(motion["wall"], row["wall"]);
                    assert_eq!(motion["unique_structures"], 1);
                    assert_eq!(motion["observations"], 1);
                    assert_eq!(motion["walk_comparisons"], 0);
                    assert_eq!(motion["distance_from_start"], 0);
                    assert!(motion["return_pct"].is_null());
                    assert!(motion["revisit_pct"].is_null());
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
        if expected == 1 {
            assert!(samples >= 3);
        } else {
            assert_eq!(samples, 2);
        }
        last = Some(id.to_owned());
    }
    fs::remove_dir_all(&dir).unwrap();
}
