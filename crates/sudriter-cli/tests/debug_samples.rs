//! Exercise the real CLI with independent state and output paths.
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use sudriter_core::{TensorF2, debug_samples::PER_RULE, generate};

struct Scratch(PathBuf);
impl Scratch {
    fn new(t: &TensorF2) -> Self {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/debug-sample-tests")
            .join(sudriter_telemetry::uid().unwrap());
        fs::create_dir_all(&path).unwrap();
        fs::write(path.join("input.json"), serde_json::to_vec(t).unwrap()).unwrap();
        Self(path)
    }

    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&self.0)
            .env("SUDRITER_STATE_DIR", self.0.join("state"))
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env_remove("A2_HEARTBEAT")
            .args([
                "solve",
                "input.json",
                "--no-flips",
                "--threads",
                "2",
                "--frontier-mib",
                "64",
            ])
            .args(args)
            .output()
            .unwrap()
    }
    fn json(&self, args: &[&str]) -> Value {
        let output = self.run(args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice(&output.stdout).unwrap()
    }

    fn read_archive(&self, run: &Value, t: &TensorF2) -> Value {
        let path = self.0.join(run["debug"]["path"].as_str().unwrap());
        let compressed = fs::read(&path).unwrap();
        assert_eq!(compressed.len() as u64, run["debug"]["bytes"]);
        let bytes = zstd::decode_all(&compressed[..]).unwrap();
        let data: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(data["format"], "sudriter-rule-samples-v1");
        assert_eq!(data["experiment_id"], run["experiment_id"]);
        assert_eq!(data["input"], serde_json::to_value(t).unwrap());
        let mut counts = std::collections::BTreeMap::new();
        let mut total = 0;
        for stream in data["streams"].as_array().unwrap() {
            let rule = stream["rule"].as_str().unwrap();
            let samples = stream["samples"].as_array().unwrap();
            *counts.entry(rule).or_insert(0) += samples.len();
            for sample in samples {
                let input: TensorF2 = serde_json::from_value(sample["tensor"].clone()).unwrap();
                input.validate().unwrap();
                assert_ne!(sample["outcome"], "Incomplete");
                assert_eq!(sample["target"], run["cap"]);
                assert!(sample["ordinal"].as_u64().unwrap() <= stream["calls"].as_u64().unwrap());
                total += 1;
            }
        }
        assert!(counts.values().all(|&count| count <= PER_RULE));
        assert!(total > 0);
        assert_eq!(run["debug"]["samples"], total);
        data
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn opt_in_preserves_the_proof_and_writes_reusable_inputs() {
    let mut t = TensorF2::zero([2; 3]);
    t.add([1; 3]);
    t.add([2; 3]);
    let dir = Scratch::new(&t);
    let reference = dir.json(&[
        "--cap",
        "1",
        "--cert",
        "ref.sdt.zst",
        "--experiment",
        "Debug reference",
    ]);
    assert!(reference.get("debug").is_none());
    assert!(fs::read_dir(&dir.0).unwrap().all(|f| {
        !f.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with("sudriter-debug-")
    }));
    let run = dir.json(&[
        "--cap",
        "1",
        "--debug",
        "--experiment",
        "Debug input replay",
    ]);
    assert_eq!(run["verdict"], "UNSAT");
    assert_eq!(
        run["debug"]["path"],
        format!(
            "sudriter-debug-{}.json.zst",
            run["experiment_id"].as_str().unwrap()
        )
    );
    let data = dir.read_archive(&run, &t);
    let cut = &data["streams"][0]["samples"][0];
    assert_eq!(cut["outcome"], "Excluded");
    let payload: TensorF2 = serde_json::from_value(cut["tensor"].clone()).unwrap();
    let proof = fs::read(dir.0.join("boundary.sdt.zst")).unwrap();
    assert_eq!(proof, fs::read(dir.0.join("ref.sdt.zst")).unwrap());
    sudriter_cert::verify_bytes(&payload, cut["cap"].as_u64().unwrap() as usize, &proof).unwrap();
}

#[test]
fn debug_output_never_overwrites_an_input_or_aliases_a_proof() {
    let dir = Scratch::new(&TensorF2::zero([2; 3]));
    let input = dir.0.join("input.json");
    let before = fs::read(&input).unwrap();
    for flag in ["--debug=input.json", "--debug=boundary.sdt.zst"] {
        let result = dir.run(&["--cap", "1", flag]);
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("output"));
    }
    assert_eq!(fs::read(input).unwrap(), before);
    assert!(!dir.0.join("boundary.sdt.zst").exists());
}

#[test]
fn resume_can_enable_sampling_for_only_the_new_segment() {
    let t = generate::mm(3, 3, 3).unwrap();
    let dir = Scratch::new(&t);
    let run = dir.json(&[
        "--cap",
        "22",
        "--time-limit",
        "1",
        "--experiment",
        "Debug resume test",
    ]);
    assert_eq!(run["verdict"], "UNKNOWN");
    let checkpoint = dir.0.join(run["checkpoint"].as_str().unwrap());
    let saved = fs::read(&checkpoint).unwrap();
    let resumed = dir.json(&[
        "--cap",
        "22",
        "--time-limit",
        "1",
        "--resume",
        run["experiment_id"].as_str().unwrap(),
        "--debug=segment.json.zst",
    ]);
    assert_eq!(resumed["resumed_from"], run["experiment_id"]);
    assert!(resumed["frontier"]["restored"].as_u64().unwrap() > 0);
    assert_eq!(fs::read(&checkpoint).unwrap(), saved);
    assert_eq!(resumed["debug"]["path"], "segment.json.zst");
    let archive = dir.read_archive(&resumed, &t);
    assert!(archive["streams"].as_array().unwrap().iter().any(|stream| {
        stream["samples"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["cap"].as_u64().unwrap() < 22)
    }));
    let next = fs::read(dir.0.join(resumed["checkpoint"].as_str().unwrap())).unwrap();
    let manifest: Value = serde_json::from_slice(&next).unwrap();
    assert!(manifest.get("debug").is_none());
}
