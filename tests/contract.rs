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
        .join("../../target/cli-tests")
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
    let (examples, resume) = text.split_once("Resume an unfinished search").unwrap();
    for example in [
        "rank input.json --resume",
        "solve input.json --cap 20 --resume ID --time-limit",
    ] {
        assert!(resume.contains(example) && bare.contains(example));
    }
    let dir = sandbox();
    let mut commands = Vec::new();
    for line in examples
        .lines()
        .filter_map(|s| s.trim().strip_prefix("sudriter "))
    {
        assert!(bare.contains(line));
        let args: Vec<_> = line.split_ascii_whitespace().collect();
        if args[0] == "solve" {
            assert!(args.contains(&"--time-limit"));
        }
        commands.push(args[0]);
        let result = Command::new(exe)
            .current_dir(&dir)
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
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
                assert_eq!(out["name"], "MM222");
            }
            "analyze" => {
                assert_eq!(out["directions"], serde_json::json!([15, 15, 15]));
                assert!(dir.join(out["analysis"].as_str().unwrap()).is_file());
            }
            "solve" => {
                assert_eq!(out["verdict"], "UNSAT");
                assert!(out["analysis"]["seed_terms"].is_number());
            }
            "verify" => assert_eq!(out["verdict"], "OK"),
            "bench" => assert!(!out["samples"].as_array().unwrap().is_empty()),
            _ => panic!("unexpected command in help"),
        }
    }
    assert_eq!(
        commands,
        ["generate", "rank", "analyze", "solve", "verify", "bench"]
    );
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
    let panels = def["layout"][1]["panels"].as_array().unwrap();
    assert_eq!(panels.len(), 9);
    assert_eq!(panels[1]["columns"], 2);
    assert_eq!(
        panels[1]["widgets"],
        serde_json::json!(["bounds", "frontier_trend"])
    );
    assert_eq!(panels[2]["columns"], 2);
    assert_eq!(
        panels[2]["widgets"],
        serde_json::json!(["frontier_speed", "root_coverage", "tree", "storage"])
    );
    assert_eq!(panels[3]["columns"], 3);
    assert_eq!(
        panels[3]["widgets"],
        serde_json::json!(["counts", "jobs", "bridge", "child_rules", "root_decisions"])
    );
    assert_eq!(
        panels[0]["widgets"],
        serde_json::json!([
            "best",
            "lower",
            "gap",
            "target",
            "verdict",
            "stage",
            "engine",
            "flips",
            "total_flips"
        ])
    );
    let widgets = def["widgets"].as_array().unwrap();
    let tree = widgets.iter().find(|w| w["id"] == "tree").unwrap();
    assert_eq!(tree["datasets"], serde_json::json!(["frontier_summary"]));
    let bridge = widgets.iter().find(|w| w["id"] == "bridge").unwrap();
    assert_eq!(bridge["datasets"], serde_json::json!(["exchange_totals"]));
    let trend = widgets
        .iter()
        .find(|w| w["id"] == "frontier_trend")
        .unwrap();
    assert_eq!(trend["datasets"], serde_json::json!(["frontier_history_v2"]));
    assert_eq!(
        trend["option"]["legend"]["selected"],
        serde_json::json!({
            "Live open": true,
            "Dirty / uncollected": false,
            "Total unclosed": false
        })
    );
    let dataset = def["datasets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["id"] == "frontier_history")
        .unwrap();
    assert_eq!(dataset["mode"], "append");
    let dataset_v2 = def["datasets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["id"] == "frontier_history_v2")
        .unwrap();
    assert_eq!(dataset_v2["mode"], "append");
    let series = trend["option"]["series"].as_array().unwrap();
    assert_eq!(series.len(), 3);
    for (line, (field, name)) in series.iter().zip([
        ("live_open", "Live open"),
        ("dirty_open", "Dirty / uncollected"),
        ("open", "Total unclosed"),
    ]) {
        assert_eq!(line["step"], "end");
        assert_eq!(line["name"], name);
        assert_eq!(line["encode"], serde_json::json!({"x":"wall","y":field}));
    }
    let rates = widgets
        .iter()
        .find(|w| w["id"] == "frontier_speed")
        .unwrap();
    let series = rates["option"]["series"].as_array().unwrap();
    assert_eq!(series.len(), 3);
    for (line, field) in series
        .iter()
        .zip(["expanded_s", "refuted_s", "exclusions_s"])
    {
        assert_eq!(line["type"], "line");
        assert_eq!(line["step"], "start");
        assert_eq!(line["encode"], serde_json::json!({"x":"wall","y":field}));
    }
    assert_eq!(widgets.iter().filter(|w| w["kind"] == "kpi").count(), 10);
    for kpi in widgets.iter().filter(|w| w["kind"] == "kpi") {
        assert!(kpi["title"].as_str().unwrap().chars().count() <= 7);
    }
    let mut terminal = 0;
    for file in fs::read_dir(batch.join("pending")).unwrap() {
        let path = file.unwrap().path();
        assert_eq!(path.extension().unwrap(), "json");
        let sample = read(&path);
        assert_eq!(sample["experiment_id"], id);
        let progress = &sample["datasets"]["progress"][0];
        let data = &sample["datasets"];
        let point = &data["frontier_history"][0];
        assert_eq!(point["wall"], progress["wall"]);
        let point_v2 = &data["frontier_history_v2"][0];
        assert_eq!(point_v2["wall"], progress["wall"]);
        assert_eq!(point_v2["open"], point["open"]);
        assert_eq!(
            point_v2["live_open"].as_u64().unwrap() + point_v2["dirty_open"].as_u64().unwrap(),
            point_v2["open"].as_u64().unwrap()
        );
        let detail = &data["proof_frontier_v2"][0];
        let storage = &data["proof_storage"][0];
        assert_eq!(storage["budget_used"], detail["memory"]);
        for key in ["pages", "page_ram", "reads", "read_mib", "hits", "evicted"] {
            assert!(storage[key].is_number(), "{key} missing in {storage}");
        }
        let coverage = &data["root_coverage"][0];
        for field in [
            "root_settled",
            "models_a",
            "models_b",
            "models_c",
            "feasible_a",
            "feasible_b",
            "feasible_c",
            "root_fibers",
        ] {
            assert!(
                coverage[field].is_number(),
                "{field} missing from {coverage}"
            );
        }
        let rates = &data["frontier_rates"][0];
        assert_eq!(rates["wall"], progress["wall"]);
        for field in ["expanded_s", "refuted_s", "exclusions_s"] {
            assert!(
                rates
                    .get(field)
                    .is_some_and(|v| v.is_null() || v.as_f64().is_some_and(|n| n >= 0.0))
            );
        }
        for field in ["open", "refuted", "exclusions"] {
            assert_eq!(point[field], detail[field]);
        }
        let mut visible = detail.clone();
        for field in ["memory", "limited", "memory_pending"] {
            visible.as_object_mut().unwrap().remove(field).unwrap();
        }
        assert_eq!(data["frontier_summary"][0], visible);
        assert_eq!(
            data["outcome"][0]["result"]
                .as_str()
                .unwrap()
                .contains(" · Memory "),
            detail["limited"] != 0 || detail["memory_pending"] != 0
        );
        let rows = data["exchange_totals"].as_array().unwrap();
        assert_eq!(rows.len(), 5);
        for (row, field) in rows.iter().zip([
            "dispatched",
            "candidates",
            "lifted",
            "gpu_lifts",
            "lift_hits",
        ]) {
            assert_eq!(row["count"], data["exchange"][0][field]);
        }
        assert_eq!(rows[4]["activity"], "Parent models");
        let decision = &sample["datasets"]["decision"][0];
        for field in ["stage", "verdict"] {
            assert!(decision[field].as_str().unwrap().len() <= 7);
        }
        assert!(matches!(progress["gpu"].as_str(), Some("on" | "off")));
        let summary = &sample["datasets"]["flip_summary"][0];
        for field in ["engine", "total_flips"] {
            assert!(summary[field].as_str().unwrap().chars().count() <= 7);
        }
        let flips = summary["flips"].as_str().unwrap();
        assert!(
            flips.len() <= 11 && (flips == "0" || flips.ends_with("/s")),
            "{flips}"
        );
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
                assert_eq!(
                    sample["datasets"]["milestones"]
                        .as_array()
                        .unwrap()
                        .last()
                        .unwrap()["exact_end"],
                    progress["best"]
                );
                assert!(
                    sample["datasets"]["outcome"][0]["result"]
                        .as_str()
                        .unwrap()
                        .contains("Optimal rank proved")
                );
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
    check_flip_counts(&batch, &out, "CPU");
    assert_eq!(read(&dir.join("heartbeat"))["verified"], true);
    validate_spool(&batch);
}
fn validate_spool(batch: &Path) {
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
    assert_eq!(out["proof_workers"], 3);
    assert_eq!(out["gpu_batches"], 0);
    assert!(out["cpu_flips"].as_u64().unwrap() > 0);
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
    assert_eq!(out["proof_workers"], 4);
    assert!(out["gpu_batches"].as_u64().unwrap() > 0);
    let device = out["gpu_flips"].as_u64().unwrap();
    assert!(device > 0);
    assert_eq!(out["cpu_flips"], 0);
    assert_eq!(out["flips"], device);
    let tensor = sudriter_core::generate::ss(3).unwrap();
    let witness: Vec<sudriter_core::Term> =
        serde_json::from_value(read(&dir.join("witness.json"))).unwrap();
    assert_eq!(witness.len(), 15);
    assert!(sudriter_search::check_entries(&tensor, &witness));
    let compressed = fs::read(dir.join("boundary.sdt.zst")).unwrap();
    sudriter_cert::verify_bytes(&tensor, 14, &compressed).unwrap();
    let batch = inspect(&dir, "completed");
    check_flip_counts(&batch, &out, "GPU");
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
        let mut rest = String::new();
        std::io::Read::read_to_string(&mut stderr, &mut rest).unwrap();
        let status = child.wait().unwrap();
        assert_eq!(status.code(), Some(75));
        assert!(rest.contains("Stopping..."), "missing stop notice: {rest:?}");
        assert!(
            rest.contains("Saving checkpoint "),
            "missing saving notice: {rest:?}"
        );
        inspect(&dir, "interrupted");
        assert_eq!(
            read(&dir.join(".a2/checkpoint.json")),
            read(&dir.join("heartbeat"))
        );
        assert!(!dir.join(".a2/stop").exists());
        assert!(!dir.join("boundary.sdt.zst").exists());
    }
}

fn segment(dir: &Path, args: &[&str]) -> Command {
    segment_with_engine(dir, args, "off")
}

fn segment_with_engine(dir: &Path, args: &[&str], engine: &str) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    c.current_dir(dir)
        .env_remove("SUDRITER_STATE_DIR")
        .env_remove("A2_RUN_ID")
        .env("A2_SESSION", "segment-contract")
        .env("VISUALIS_SPOOL", dir.join("spool"))
        .args(args)
        .args(["--gpu", engine, "--time-limit", "1", "--threads", "2"]);
    c
}

fn success(c: &mut Command) -> Value {
    let r = c.output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    serde_json::from_slice(&r.stdout).unwrap()
}

#[test]
fn indexed_seed_supplies_only_a_verified_upper_bound() {
    let dir = sandbox();
    let input = sudriter_core::generate::mm(2, 2, 2).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&input).unwrap()).unwrap();
    let seed = "# field=F2\n# rank=7\nshape=2x2x2\n0: 3 3 5\n1: 8 8 8\n2: f 4 4\n3: 2 f 2\n4: 4 2 f\n5: 7 7 7\n6: 5 5 3\n";
    let path = dir.join("best.scheme.txt");
    fs::write(&path, seed).unwrap();
    let solve = |cap| {
        segment(
            &dir,
            &[
                "solve",
                "input.json",
                "--seed",
                "best.scheme.txt",
                "--cap",
                cap,
            ],
        )
    };
    let hit = success(&mut solve("7"));
    assert_eq!(hit["verdict"], "SAT");
    assert_eq!(hit["rank"], 7);
    assert_eq!(hit["flips"], 0);
    let lower = success(&mut solve("6"));
    assert_eq!(lower["verdict"], "UNSAT");
    let proof = fs::read(dir.join("boundary.sdt.zst")).unwrap();
    sudriter_cert::verify_bytes(&input, 6, &proof).unwrap();
    fs::write(path, seed.replace("f 4 4", "e 4 4")).unwrap();
    let bad = solve("7").output().unwrap();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("seed does not reproduce"));
}

#[test]
fn ss4_pair_bound_is_certified_but_does_not_decide_the_next_cap() {
    let dir = sandbox();
    let t = sudriter_core::generate::ss(4).unwrap();
    fs::write(dir.join("ss.json"), serde_json::to_vec(&t).unwrap()).unwrap();
    let cert = "lower.sdt.zst";
    let out = success(&mut segment(
        &dir,
        &["solve", "ss.json", "--cap", "23", "--cert", cert],
    ));
    assert_eq!(out["verdict"], "UNSAT");
    assert_eq!(out["rule"], "Packing");
    let bytes = fs::read(dir.join(cert)).unwrap();
    let (proof, _) = sudriter_cert::verify_bytes(&t, 23, &bytes).unwrap();
    assert_eq!(proof, sudriter_cert::Step::PairPacking(2));
    assert!(sudriter_cert::verify(&t, 24, &proof).is_err());
    let mut verify = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    verify
        .current_dir(&dir)
        .env_remove("A2_RUN_ID")
        .env("VISUALIS_SPOOL", dir.join("spool"))
        .args(["verify", "ss.json", "--cap", "23", "--cert", cert]);
    assert_eq!(success(&mut verify)["verdict"], "OK");
}

#[test]
fn large_root_reports_real_skips_and_rechecks_packing_on_resume() {
    let dir = sandbox();
    let mut input = sudriter_core::TensorF2::zero([10, 10, 16]);
    let mut seed = 0x519048991acea1u64;
    for word in &mut input.bits {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        *word = seed as u32 & 0xffff;
    }
    fs::write(dir.join("random.json"), serde_json::to_vec(&input).unwrap()).unwrap();
    for resume in [false, true] {
        let mut args = vec!["solve", "random.json", "--cap", "32"];
        if resume {
            args.push("--resume");
        }
        let out = success(&mut segment(&dir, &args));
        assert_eq!(out["verdict"], "UNKNOWN");
        assert_eq!(out["lower"], 25);
        let file = dir.join(out["checkpoint"].as_str().unwrap());
        let manifest = read(&file);
        let graph = &manifest["frontier"];
        assert_eq!(graph["version"], 5);
        assert_eq!(graph["compact_charges"], true);
        assert_eq!(graph["nodes"], serde_json::json!([]));
        assert_eq!(graph["lifts"], serde_json::json!([]));
        assert_eq!(graph["metrics"], out["frontier"]);
        let pack = file.with_extension("sdb");
        assert_eq!(
            out["checkpoint_bytes_written"],
            file.metadata().unwrap().len() + pack.metadata().map_or(0, |m| m.len())
        );
        if !resume {
            let bytes = fs::read(&pack).unwrap();
            let retry = || segment(&dir, &["solve", "random.json", "--cap", "32", "--resume"]);
            let missing = pack.with_extension("missing");
            fs::rename(&pack, &missing).unwrap();
            rejected(&mut retry(), "missing frontier pack");
            fs::write(&pack, &bytes[..bytes.len() - 1]).unwrap();
            rejected(&mut retry(), "invalid frontier blocks");
            fs::rename(missing, &pack).unwrap();
            assert_eq!(read(&file), manifest);
        } else {
            assert!(out["frontier"]["restored"].as_u64().unwrap() > 0);
        }
        let rows = out["root_pass"].as_array().unwrap();
        let called = rows
            .iter()
            .filter(|row| row["action"] == "Called")
            .map(|r| r["rule"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(called, ["Concision", "Capacity", "Packing", "SimultaneousLifts", "SkewAugmentation", "MovingSkew", "MovingProducts", "AnisotropicKrawtchouk", "OutputTransfer", "CoupledConductors", "ProjectionMoments"]);
        for row in rows {
            assert_eq!(row["shape"], "10×10×16");
            assert_eq!(row["target"], 32);
            if row["action"] == "Skipped" {
                assert!(!row["reason"].as_str().unwrap().is_empty());
                let metric = out["metrics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|m| m["rule"] == row["rule"])
                    .unwrap();
                assert_eq!(metric["calls"], 0);
            }
        }
        let batch = dir
            .join("spool")
            .join(out["experiment_id"].as_str().unwrap());
        validate_spool(&batch);
        let end = fs::read_dir(batch.join("pending"))
            .unwrap()
            .map(|f| read(&f.unwrap().path()))
            .find(|m| m["status"] == "completed")
            .unwrap();
        assert_eq!(end["datasets"]["root_pass"], out["root_pass"]);
        assert_eq!(end["datasets"]["decision"][0]["stage"], "TIMEOUT");
    }
}

fn check_flip_counts(batch: &Path, out: &Value, engine: &str) {
    let end = fs::read_dir(batch.join("pending"))
        .unwrap()
        .map(|f| read(&f.unwrap().path()))
        .find(|m| m["status"] == "completed")
        .unwrap();
    let data = &end["datasets"];
    assert_eq!(data["flip_summary"][0]["engine"], engine);
    assert!(
        data["flip_summary"][0]["flips"]
            .as_str()
            .unwrap()
            .ends_with("/s")
    );
    let rows = data["flip_counts"].as_array().unwrap();
    for (name, field) in [("CPU", "cpu_flips"), ("GPU", "gpu_flips"), ("All", "flips")] {
        let row = rows.iter().find(|row| row["engine"] == name).unwrap();
        assert_eq!(row["this_run"], out[field].as_u64().unwrap().to_string());
        assert_eq!(
            row["all_runs"],
            out["cumulative"][field].as_u64().unwrap().to_string()
        );
    }
}

#[test]
fn rule_totals_are_cumulative_sorted_and_independent_of_sample_count() {
    let dir = sandbox();
    let input = sudriter_core::generate::mm(3, 3, 3).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&input).unwrap()).unwrap();
    let mut previous = 0;
    for i in 0..3 {
        let mut args = vec!["solve", "input.json", "--cap", "22"];
        if i > 0 {
            args.push("--resume");
        }
        let out = success(&mut segment(&dir, &args));
        let metrics = out["metrics"].as_array().unwrap();
        let calls: u64 = metrics.iter().map(|r| r["calls"].as_u64().unwrap()).sum();
        assert!(calls > 0);
        let batch = dir
            .join("spool")
            .join(out["experiment_id"].as_str().unwrap());
        let mut paths: Vec<_> = fs::read_dir(batch.join("pending"))
            .unwrap()
            .map(|f| f.unwrap().path())
            .collect();
        paths.sort();
        let mut totals = Vec::new();
        let def = read(&batch.join("definitions/00000001.json"));
        let widgets = def["widgets"].as_array().unwrap();
        assert!(widgets.iter().all(|w| w["id"] != "frontier"));
        assert!(widgets.iter().any(|w| w["id"] == "frontier_trend"));
        let mut observed = 0;
        for file in paths {
            let sample = read(&file);
            assert!(
                sample["datasets"]["outcome"][0]["result"]
                    .as_str()
                    .unwrap()
                    .starts_with("MM 3×3×3")
            );
            for event in sample["datasets"]["rule_calls"].as_array().unwrap() {
                observed += event["count"].as_u64().unwrap();
                assert!(
                    event["wall"].as_f64().unwrap()
                        <= sample["datasets"]["progress"][0]["wall"].as_f64().unwrap()
                );
            }
            let rows = sample["datasets"]["rule_totals"].as_array().unwrap();
            let values: Vec<_> = rows.iter().map(|r| r["calls"].as_u64().unwrap()).collect();
            assert!(values.windows(2).all(|p| p[0] >= p[1]));
            totals.push(values.iter().sum::<u64>());
        }
        assert_eq!(totals.first(), Some(&previous));
        assert_eq!(observed, calls);
        previous += calls;
        assert_eq!(totals.last(), Some(&previous));
        assert_eq!(out["cumulative"]["rules"]["partial"], false);
        validate_spool(&batch);
    }
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires a CUDA device"]
fn gpu_resume_keeps_prior_cpu_flips_out_of_the_active_run() {
    let dir = sandbox();
    let input = sudriter_core::generate::mm(6, 2, 2).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&input).unwrap()).unwrap();
    let x = success(&mut segment(
        &dir,
        &["rank", "input.json", "--warmup-secs", "1"],
    ));
    assert!(x["cpu_flips"].as_u64().unwrap() > 0);
    let y = success(&mut segment_with_engine(
        &dir,
        &["rank", "input.json", "--resume"],
        "auto",
    ));
    assert_eq!(y["resumed_from"], x["experiment_id"]);
    assert_eq!(y["gpu"], true);
    assert!(y["gpu_flips"].as_u64().unwrap() > 0);
    assert_eq!(y["cpu_flips"], 0);
    assert_eq!(y["cumulative"]["cpu_flips"], x["flips"]);
    assert_eq!(y["cumulative"]["gpu_flips"], y["flips"]);
    let batch = dir.join("spool").join(y["experiment_id"].as_str().unwrap());
    check_flip_counts(&batch, &y, "GPU");
    validate_spool(&batch);
    for file in fs::read_dir(batch.join("pending")).unwrap() {
        let m = read(&file.unwrap().path());
        assert!(m["datasets"]["walks"][0]["cpu"].is_null());
        assert_eq!(m["datasets"]["flip_summary"][0]["engine"], "GPU");
    }
}

fn rejected(c: &mut Command, reason: &str) {
    let r = c.output().unwrap();
    let err = String::from_utf8_lossy(&r.stderr);
    assert!(!r.status.success() && err.contains(reason), "{err}");
}

#[test]
fn rank_resume_rechecks_bounds_and_continues_one_session() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::mm(3, 3, 3).unwrap();
    let input = dir.join("input.json");
    fs::write(&input, serde_json::to_vec(&tensor).unwrap()).unwrap();
    let terms = serde_json::to_vec(&tensor.terms()).unwrap();
    fs::write(dir.join("best.json"), &terms).unwrap();
    rejected(
        &mut segment(
            &dir,
            &["rank", "input.json", "--resume", "--witness", "best.json"],
        ),
        "Start the first run without --resume",
    );
    assert_eq!(fs::read(dir.join("best.json")).unwrap(), terms);
    let x = success(
        segment(
            &dir,
            &[
                "rank",
                "input.json",
                "--name",
                "Private walk",
                "--session",
                "Session test",
                "--warmup-secs",
                "1",
                "--witness",
                "best.json",
            ],
        )
        .env_remove("A2_SESSION"),
    );
    assert_eq!(x["verdict"], "UNKNOWN");
    let id = x["experiment_id"].as_str().unwrap();
    let checkpoint = dir.join(x["checkpoint"].as_str().unwrap());
    let saved = read(&checkpoint);
    assert_eq!(saved["model"], read(&dir.join("best.json")));
    let explicit = || {
        let mut c = segment(&dir, &["rank", "input.json", "--resume", id]);
        c.env_remove("A2_SESSION");
        c
    };
    rejected(
        explicit().env("A2_SESSION", "different"),
        "cannot change session",
    );
    rejected(
        explicit().args(["--session", "Other session"]),
        "cannot change session",
    );
    rejected(
        explicit().args(["--experiment", "Other group"]),
        "cannot change the experiment group",
    );
    rejected(
        explicit().args(["--seed", "best.json"]),
        "cannot be used with",
    );
    rejected(
        &mut segment(
            &dir,
            &["solve", "input.json", "--cap", "20", "--resume", id],
        ),
        "does not match",
    );
    let mut wrong = tensor.clone();
    wrong.bits[0] ^= 1;
    fs::write(&input, serde_json::to_vec(&wrong).unwrap()).unwrap();
    rejected(&mut explicit(), "does not match");
    fs::write(&input, serde_json::to_vec_pretty(&tensor).unwrap()).unwrap();
    for (field, value, reason) in [
        (
            "model",
            serde_json::json!([]),
            "invalid checkpoint decomposition",
        ),
        (
            "lower",
            serde_json::json!(17),
            "invalid checkpoint lower bound",
        ),
    ] {
        let mut bad = saved.clone();
        bad[field] = value;
        fs::write(&checkpoint, serde_json::to_vec(&bad).unwrap()).unwrap();
        rejected(&mut explicit(), reason);
    }
    fs::write(&checkpoint, serde_json::to_vec(&saved).unwrap()).unwrap();
    let spool = dir.join("spool");
    assert_eq!(fs::read_dir(&spool).unwrap().count(), 1);
    let y = success(segment(&dir, &["rank", "input.json", "--resume"]).env_remove("A2_SESSION"));
    assert_eq!(y["resumed_from"], id);
    assert_eq!(y["name"], "Private walk");
    assert_eq!(y["session_id"], x["session_id"]);
    assert_ne!(x["experiment_id"], y["experiment_id"]);
    assert_eq!(y["cumulative"]["budget_s"], 2);
    assert_eq!(
        y["cumulative"]["flips"],
        x["flips"].as_u64().unwrap() + y["flips"].as_u64().unwrap()
    );
    assert_eq!(read(&checkpoint), saved);
    let first = spool.join(id);
    let second = spool.join(y["experiment_id"].as_str().unwrap());
    check_flip_counts(&second, &y, "CPU");
    validate_spool(&first);
    validate_spool(&second);
    let dx = read(&first.join("definitions/00000001.json"));
    let dy = read(&second.join("definitions/00000001.json"));
    assert_eq!(dx["session"], dy["session"]);
    assert!(dy["title"].as_str().unwrap().starts_with("Private walk · "));
    assert_eq!(dy["session"]["title"], "Session test");
    assert_eq!(dy["session"]["group_title"], "Private walk");
    assert_eq!(dx["run"], dy["run"]);
    assert_eq!(dy["run"]["budget_s"], 1);
    assert!(dx.get("continuation").is_none());
    assert_eq!(
        dy["continuation"],
        serde_json::json!({"from": id, "elapsed": ["wall"]})
    );
    let start = read(
        &fs::read_dir(second.join("pending"))
            .unwrap()
            .map(|f| f.unwrap().path())
            .min()
            .unwrap(),
    );
    let row = &start["datasets"]["progress"][0];
    assert_eq!(row["phase"], "BOUNDARY_RACE");
    assert_eq!(row["best"], x["upper"]);
    assert_eq!(row["lower"], x["lower"]);
    assert_eq!(row["lifts"], x["cumulative"]["lifts"]);
    assert_eq!(start["datasets"]["flip_summary"][0]["flips"], "0");
    let inherited = &start["datasets"]["flip_counts"][2];
    assert_eq!(
        inherited["all_runs"],
        x["flips"].as_u64().unwrap().to_string()
    );
}

#[test]
fn resolved_rank_is_a_noop_on_resume() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::mm(2, 2, 2).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor).unwrap()).unwrap();
    let initial = success(&mut segment(
        &dir,
        &["rank", "input.json", "--warmup-secs", "0"],
    ));
    assert_eq!(initial["verdict"], "EXACT");
    let id = initial["experiment_id"].as_str().unwrap();
    let samples = || fs::read_dir(dir.join("spool")).unwrap().count();
    let before = samples();
    for args in [
        vec!["rank", "input.json", "--resume"],
        vec!["rank", "input.json", "--resume", id],
    ] {
        let out = success(&mut segment(&dir, &args));
        assert_eq!(out["status"], "already_resolved");
        assert_eq!(out["previous"]["prior_verdict"], "EXACT");
        assert_eq!(out["previous"]["prior_rank"], 7);
        assert_eq!(out["previous"]["experiment_id"], id);
        assert_eq!(samples(), before);
    }
}

#[test]
fn explicit_solve_resume_after_stop_checks_cap_and_inherits_session() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::mm(2, 2, 2).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor).unwrap()).unwrap();
    let solve = ["solve", "input.json", "--cap", "6"];
    fs::write(dir.join(".a2/stop"), "").unwrap();
    let r = segment(&dir, &solve)
        .env("A2_RUN_ID", "halt")
        .output()
        .unwrap();
    assert_eq!(r.status.code(), Some(75));
    let registration = fs::read_to_string(dir.join(".a2/visualis-experiment")).unwrap();
    let id = registration.trim().strip_prefix("halt ").unwrap();
    rejected(
        &mut segment(&dir, &["solve", "input.json", "--cap", "7", "--resume", id]),
        "does not match",
    );
    let out = success(
        segment(&dir, &solve)
            .env_remove("A2_SESSION")
            .args(["--resume", id]),
    );
    assert_eq!(out["resumed_from"], id);
    assert_eq!(out["verdict"], "UNSAT");
    sudriter_cert::verify_bytes(&tensor, 6, &fs::read(dir.join("boundary.sdt.zst")).unwrap())
        .unwrap();
    let child = dir
        .join("spool")
        .join(out["experiment_id"].as_str().unwrap());
    let def = read(&child.join("definitions/00000001.json"));
    assert_eq!(def["session"]["id"], "segment-contract");
    assert_eq!(def["continuation"]["from"], id);
    validate_spool(&child);
    let done = success(segment(&dir, &solve).arg("--resume"));
    assert_eq!(done["status"], "already_resolved");
    assert_eq!(done["previous"]["prior_verdict"], "UNSAT");
    assert_eq!(done["previous"]["prior_cap"], 6);
}

#[test]
fn session_title_reuses_metadata_and_ambiguous_titles_need_ids() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::mm(2, 2, 2).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor).unwrap()).unwrap();
    let run = |selector: &str, name: &str| {
        let mut c = segment(&dir, &["solve", "input.json", "--cap", "8"]);
        c.env_remove("A2_SESSION")
            .args(["--session", selector, "--experiment", name]);
        c
    };
    let a = success(&mut run("Research trials", "Walk A"));
    let id = a["session_id"].as_str().unwrap();
    let b = success(&mut run("Research trials", "Walk B"));
    assert_eq!(b["session_id"], id);
    let def = |result: &Value| {
        read(
            &dir.join("spool")
                .join(result["experiment_id"].as_str().unwrap())
                .join("definitions/00000001.json"),
        )
    };
    let original = def(&a);
    assert_eq!(original["session"]["title"], "Research trials");
    assert_eq!(def(&b)["session"]["group_title"], "Walk B");
    assert_ne!(
        original["session"]["group_id"],
        def(&b)["session"]["group_id"]
    );
    let other = dir.join("spool/other/definitions");
    fs::create_dir_all(&other).unwrap();
    let mut existing = original.clone();
    existing["experiment_id"] = serde_json::json!("other");
    existing["session"]["id"] = serde_json::json!("other-id");
    existing["session"]["planned_trials"] = serde_json::json!(42);
    fs::write(
        other.join("00000001.json"),
        serde_json::to_vec(&existing).unwrap(),
    )
    .unwrap();
    rejected(
        &mut run("Research trials", "Walk C"),
        "ambiguous session title",
    );
    let c = success(&mut run("other-id", "Walk C"));
    assert_eq!(def(&c)["session"]["planned_trials"], 42);
    let d = success(&mut run(id, "Walk A"));
    assert_eq!(def(&d)["session"], original["session"]);
}

#[test]
fn large_product_certificates_and_high_bits() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::wide_mm(10, 10, 10).unwrap();
    let file = dir.join("input.json");
    let status = Command::new(env!("CARGO_BIN_EXE_sudriter"))
        .args(["generate", "mm", "10", "10", "10", "--out"])
        .arg(&file)
        .status()
        .unwrap();
    assert!(status.success());
    let raw: sudriter_core::wide::Tensor =
        serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    assert_eq!(tensor, raw);
    assert_eq!(tensor.dims, [100; 3]);
    assert_eq!(tensor.ranks(), [100; 3]);
    assert_eq!(tensor.bits[9999], 1 << 99);
    for i in 0..10 {
        for k in 0..10 {
            for j in 0..10 {
                assert_eq!(
                    tensor.bits[(i * 10 + j) * 100 + j * 10 + k],
                    1 << (i * 10 + k)
                );
            }
        }
    }
    let out = success(&mut segment(
        &dir,
        &["solve", "input.json", "--cap", "1000"],
    ));
    assert_eq!(out["verdict"], "SAT");
    let terms: Vec<sudriter_core::wide::Term> =
        serde_json::from_value(out["terms"].clone()).unwrap();
    assert!(sudriter_core::wide::check_entries(&raw, &terms));
    for cap in ["99", "100"] {
        let out = success(&mut segment(
            &dir,
            &["solve", "input.json", "--cap", cap, "--cert", "proof.zst"],
        ));
        assert_eq!(out["verdict"], "UNSAT");
        let mut verify = Command::new(env!("CARGO_BIN_EXE_sudriter"));
        verify
            .current_dir(&dir)
            .env("VISUALIS_SPOOL", dir.join("spool"))
            .env_remove("A2_RUN_ID")
            .args(["verify", "input.json", "--cap", cap, "--cert", "proof.zst"]);
        assert_eq!(success(&mut verify)["verdict"], "OK");
        let mut changed = tensor.clone();
        changed.bits[0] ^= 1 << 99;
        let mut bytes = fs::read(dir.join("proof.zst")).unwrap();
        let r = cap.parse().unwrap();
        assert!(sudriter_cert::verify_input(&changed, r, &bytes).is_err());
        bytes[7] ^= 1;
        assert!(sudriter_cert::verify_input(&raw, r, &bytes).is_err());
    }
    let out = success(&mut segment(
        &dir,
        &["rank", "input.json", "--warmup-secs", "0"],
    ));
    assert!(out["cpu_flips"].as_u64().unwrap() > 0);
    assert_eq!(out["gpu_flips"], 0);
    let next = success(&mut segment(&dir, &["rank", "input.json", "--resume"]));
    assert_eq!(next["resumed_from"], out["experiment_id"]);
    assert!(next["upper"].as_u64() <= out["upper"].as_u64());
    assert!(next["lower"].as_u64().unwrap() >= 100);
    validate_spool(
        &dir.join("spool")
            .join(next["experiment_id"].as_str().unwrap()),
    );
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires a CUDA device"]
fn wide_cuda_returns_only_verified_parent_candidates() {
    let dir = sandbox();
    let tensor = sudriter_core::generate::wide_mm(10, 10, 10).unwrap();
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor).unwrap()).unwrap();
    let run = success(&mut segment_with_engine(
        &dir,
        &[
            "rank",
            "input.json",
            "--warmup-secs",
            "0",
            "--witness",
            "out.json",
        ],
        "on",
    ));
    assert!(run["gpu_flips"].as_u64().unwrap() > 0);
    assert_eq!(run["cpu_flips"], 0);
    let w: Vec<sudriter_core::wide::Term> =
        serde_json::from_slice(&fs::read(dir.join("out.json")).unwrap()).unwrap();
    assert!(sudriter_core::wide::check_entries(&tensor, &w));
    assert_eq!(w.len(), run["upper"].as_u64().unwrap() as usize);
}

#[test]
fn no_flips_uses_all_threads_for_proofs_and_conflicts_with_gpu_options() {
    let dir = sandbox();
    let exe = env!("CARGO_BIN_EXE_sudriter");
    let canonical = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/canonical.json")
        .canonicalize()
        .unwrap();
    let base = || {
        let mut c = Command::new(exe);
        c.current_dir(&dir)
            .env_remove("A2_SESSION")
            .env_remove("A2_RUN_ID")
            .env("VISUALIS_SPOOL", dir.join("spool"))
            .env("CUDA_VISIBLE_DEVICES", "");
        c
    };

    // Proof-only solve without --gpu uses every thread for proofs and does zero flips.
    let run = base()
        .args(["solve"])
        .arg(&canonical)
        .args(["--cap", "14", "--no-flips", "--threads", "4", "--time-limit", "6"])
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let out: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(out["verdict"], "UNSAT");
    assert_eq!(out["proof_workers"], 4);
    assert_eq!(out["gpu"], false);
    assert_eq!(out["flips"], 0);
    assert_eq!(out["cpu_flips"], 0);
    assert_eq!(out["gpu_flips"], 0);
    let batch = dir.join("spool").join(out["experiment_id"].as_str().unwrap());
    let end = fs::read_dir(batch.join("pending"))
        .unwrap()
        .map(|f| read(&f.unwrap().path()))
        .find(|m| m["status"] == "completed")
        .unwrap();
    let data = &end["datasets"];
    assert_eq!(data["flip_summary"][0]["engine"], "OFF");
    assert_eq!(data["flip_summary"][0]["flips"], "0");
    for row in data["flip_counts"].as_array().unwrap() {
        assert_eq!(row["this_run"], "0");
        assert_eq!(row["all_runs"], "0");
    }

    // Rank with --no-flips suppresses the default warmup instead of conflicting.
    let rank_run = base()
        .args(["rank"])
        .arg(&canonical)
        .args(["--no-flips", "--threads", "4", "--time-limit", "1"])
        .output()
        .unwrap();
    assert!(
        rank_run.status.success(),
        "{}",
        String::from_utf8_lossy(&rank_run.stderr)
    );
    let rank_out: Value = serde_json::from_slice(&rank_run.stdout).unwrap();
    assert_eq!(rank_out["proof_workers"], 4);
    assert_eq!(rank_out["flips"], 0);
    assert_eq!(rank_out["cpu_flips"], 0);
    assert_eq!(rank_out["gpu_flips"], 0);

    // Explicit --gpu / --device / positive --warmup-secs conflict with --no-flips.
    for extra in [
        &["--gpu", "on"][..],
        &["--gpu", "auto"][..],
        &["--gpu", "off"][..],
        &["--device", "0"][..],
        &["--warmup-secs", "1"][..],
    ] {
        let bad = base()
            .args(["solve"])
            .arg(&canonical)
            .args(["--cap", "14", "--no-flips"])
            .args(extra)
            .output()
            .unwrap();
        assert!(
            !bad.status.success(),
            "expected conflict for solve --no-flips {extra:?}"
        );
    }
    let bad_rank = base()
        .args(["rank"])
        .arg(&canonical)
        .args(["--no-flips", "--warmup-secs", "1"])
        .output()
        .unwrap();
    assert!(
        !bad_rank.status.success(),
        "expected conflict for rank --no-flips --warmup-secs 1"
    );
}
