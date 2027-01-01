//! Run individually in release mode on an idle CUDA device, with --nocapture.
//! Keep raw results in a private directory for each problem and resume pair.
use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::Mutex,
    time::{Duration, SystemTime},
};
use sudriter_core::{NAMES, TensorF2, Term, generate};

static DEVICE: Mutex<()> = Mutex::new(());

fn fixture(tensor: &TensorF2) -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runs")
        .join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&path).unwrap();
    fs::write(path.join("input.json"), serde_json::to_vec(tensor).unwrap()).unwrap();
    path.canonicalize().unwrap()
}

fn run(dir: &Path, mode: &str, name: &str, seconds: u64, args: &[&str]) -> Value {
    let mut cli = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    cli.current_dir(dir)
        .env("SUDRITER_STATE_DIR", dir.join("state"))
        .env_remove("A2_RUN_ID")
        .env_remove("A2_HEARTBEAT")
        .args([mode, "input.json", "--gpu", "on", "--time-limit"])
        .arg(seconds.to_string())
        .args(["--experiment", name])
        .args(args);
    if env::var_os("VISUALIS_SPOOL").is_none() {
        cli.env("VISUALIS_SPOOL", dir.join("spool"));
    }
    let started = SystemTime::now();
    let output = cli.output().unwrap();
    assert!(
        output.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let out: Value = serde_json::from_slice(&output.stdout).unwrap();
    let id = out["experiment_id"].as_str().unwrap();
    let file = dir.join(format!("{id}.json"));
    fs::write(&file, output.stdout).unwrap();
    println!(
        "{name} {} {} {} flips={} upper={}",
        file.display(),
        out["gpu_name"],
        out["verdict"],
        out["gpu_flips"],
        out["upper"]
    );
    assert_eq!(out["gpu"], true);
    assert_eq!(out["cpu_flips"], 0);
    assert_eq!(out["sat_calls"], 0);
    assert!(count(&out, "gpu_flips") > 0);
    assert_eq!(out["flips"], out["gpu_flips"]);
    // The first save creates the state directory. A heartbeat at five seconds
    // must not create it during these longer, fresh searches.
    if seconds >= 15
        && let Ok(created) = dir.join("state").metadata().unwrap().created()
    {
        assert!(created.duration_since(started).unwrap() >= Duration::from_secs(seconds - 1));
    }
    out
}

fn count(value: &Value, key: &str) -> u64 {
    value[key]
        .as_u64()
        .unwrap_or_else(|| panic!("missing counter {key}"))
}

fn warmup(tensor: TensorF2, name: &str, seconds: u64, target: u64) {
    let dir = fixture(&tensor);
    let out = run(
        &dir,
        "rank",
        name,
        seconds,
        &[
            "--warmup-secs",
            &seconds.to_string(),
            "--witness",
            "best.json",
        ],
    );
    if seconds == 15 {
        assert!(out["gpu_name"].as_str().unwrap().contains("RTX 4090"));
    }
    let witness: Vec<Term> =
        serde_json::from_slice(&fs::read(dir.join("best.json")).unwrap()).unwrap();
    assert!(sudriter_search::check_entries(&tensor, &witness));
    assert_eq!(witness.len() as u64, count(&out, "upper"));
    assert!(
        out["metrics"]
            .as_array()
            .unwrap()
            .iter()
            .all(|m| count(m, "calls") == 0)
    );
    let mut previous = tensor.terms().len() as u64;
    let mut first_hit = None;
    println!("{name} descent={}", out["descent"]);
    for row in out["descent"].as_array().unwrap() {
        let rank = count(row, "upper");
        assert!(rank < previous);
        if rank <= target {
            first_hit.get_or_insert(row["ms"].as_f64().unwrap());
        }
        previous = rank;
    }
    assert_eq!(previous, count(&out, "upper"));
    assert!(
        first_hit.is_some_and(|ms| ms <= seconds as f64 * 1000.0),
        "{name}: target {target} missed"
    );
}

#[test]
#[ignore = "gate 1A requires an idle RTX 4090"]
fn gate_1a_symmetric_descent() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    warmup(generate::ss(4).unwrap(), "Test · SS 4 CUDA descent", 15, 32);
}

#[test]
#[ignore = "gate 1B requires an idle CUDA device"]
fn gate_1b_matrix_descent() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    warmup(
        generate::mm(3, 3, 3).unwrap(),
        "Test · MM 333 CUDA descent",
        60,
        23,
    );
}

fn diagnostics(tensor: TensorF2, name: &str, cap: &str, check_overlap: bool) {
    // Keep the full overlap interval independent of the pressure guard.
    // The tight-memory gate below exercises early termination separately.
    let out = run(
        &fixture(&tensor),
        "solve",
        name,
        15,
        &["--cap", cap, "--frontier-mib", "4096"],
    );
    let front = &out["frontier"];
    println!("{name} frontier={front}");
    assert_eq!(
        count(front, "closed"),
        count(front, "witnesses") + count(front, "refuted")
    );
    assert!(count(front, "memory_pending") <= count(front, "open"));
    let rows = out["descendant_metrics"].as_array().unwrap();
    println!("rule\tran_count\tprunes\ttime_ms");
    for name in NAMES {
        let row = rows.iter().find(|r| r["rule"] == name).unwrap();
        println!(
            "{name}\t{}\t{}\t{}",
            row["ran_count"], row["prunes"], row["time_ms"]
        );
        assert!(count(row, "prunes") <= count(row, "ran_count"));
        assert!(row["time_ms"].as_f64().unwrap() >= 0.);
    }
    // Both timelines use the host monotonic clock. A GPU sample spans
    // launch to synchronization, including driver overhead. Count only
    // the intersection of measured activity on the two timelines.
    let mut observed_ns = 0u64;
    let mut current_ns = 0u64;
    let mut longest_ns = 0u64;
    let mut gap_at_end_ns = 0u64;
    let mut largest_gap_ns = 0u64;
    let mut prior_end = 0.;
    println!(
        "start_ms\tend_ms\tcpu_start_ms\tcpu_end_ms\tgpu_launch_ms\tgpu_sync_ms\tflips/s\tnodes\trules\tcpu_busy_ns\tgpu_busy_ns\toverlap_ns\tmax_gap_ns"
    );
    for row in out["race_windows"].as_array().unwrap() {
        let start = row["start_ms"].as_f64().unwrap();
        let end = row["end_ms"].as_f64().unwrap();
        assert!(end > start);
        assert_eq!(start, prior_end, "missing race window");
        assert_eq!(row["truncated"], false, "incomplete timing evidence");
        let duration = count(row, "duration_ns");
        assert_eq!(((end - start) * 1e6).round() as u64, duration);
        let cpu = count(row, "cpu_busy_ns");
        let gpu = count(row, "gpu_busy_ns");
        let overlap = count(row, "overlap_ns");
        let gap = count(row, "max_gap_ns");
        let leading = count(row, "leading_gap_ns");
        let trailing = count(row, "trailing_gap_ns");
        assert!(cpu.max(gpu) <= duration && overlap <= cpu.min(gpu));
        assert!(cpu + gpu - overlap <= duration);
        assert!(gap <= duration - overlap && leading.max(trailing) <= gap);
        largest_gap_ns = largest_gap_ns.max(gap).max(gap_at_end_ns + leading);
        gap_at_end_ns = if overlap == 0 {
            gap_at_end_ns + duration
        } else {
            trailing
        };
        observed_ns += overlap;
        let flips = count(row, "flips");
        let nodes = count(row, "nodes");
        let rules = count(row, "rules");
        let rate = flips as f64 * 1e9 / duration as f64;
        println!(
            "{start}\t{end}\t{}\t{}\t{}\t{}\t{rate}\t{nodes}\t{rules}\t{cpu}\t{gpu}\t{overlap}\t{gap}",
            row["cpu_start_ms"], row["cpu_end_ms"], row["gpu_start_ms"], row["gpu_end_ms"]
        );
        let witness = match ["cpu_start_ms", "cpu_end_ms", "gpu_start_ms", "gpu_end_ms"]
            .map(|k| row[k].as_f64())
        {
            [Some(a), Some(b), Some(c), Some(d)] => a.max(c).max(start) < b.min(d).min(end),
            _ => false,
        };
        assert_eq!(witness, overlap > 0, "timestamp and overlap mismatch");
        if overlap > 0 && flips > 0 && nodes > 0 && rules > 0 {
            current_ns += overlap;
            longest_ns = longest_ns.max(current_ns);
        } else {
            current_ns = 0;
        }
        prior_end = end;
    }
    println!(
        "host_overlap_ns={observed_ns} qualifying_overlap_ns={longest_ns} largest_gap_ns={largest_gap_ns}"
    );
    assert_eq!(out["rule"], "TimeLimit");
    assert_eq!(rows.len(), NAMES.len());
    assert!(count(front, "max_depth") >= 2);
    assert!(count(front, "expanded") > 1);
    assert!(count(front, "dispatched") > 0);
    assert!(
        rows.iter()
            .any(|r| count(r, "ran_count") > 0 && r["rule"] != "Lift")
    );
    if check_overlap {
        assert!(
            longest_ns >= Duration::from_secs(10).as_nanos() as u64,
            "only {longest_ns} ns of measured overlap across consecutive active windows"
        );
    }
}

#[test]
#[ignore = "gates 2 and 3A require an idle CUDA device"]
fn gate_2_and_3a_symmetric_overlap() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    diagnostics(
        generate::ss(4).unwrap(),
        "Test · SS 4 concurrent frontier",
        "31",
        true,
    );
}

#[test]
#[ignore = "gate 3B requires an idle CUDA device"]
fn gate_3b_matrix_frontier() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    diagnostics(
        generate::mm(3, 3, 3).unwrap(),
        "Test · MM 333 concurrent frontier",
        "22",
        false,
    );
}

#[test]
#[ignore = "requires an idle CUDA device"]
fn stalled_frontier_stops_and_checkpoints_before_deadline() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    let dir = fixture(&generate::ss(4).unwrap());
    let out = run(
        &dir,
        "solve",
        "Test · CUDA proof stall under memory pressure",
        10,
        &["--cap", "31", "--frontier-mib", "64"],
    );
    let tree = &out["frontier"];
    println!("guard at {} ms, frontier={tree}", out["wall_ms"]);
    assert_eq!(out["verdict"], "UNKNOWN");
    assert_eq!(out["rule"], "ReclaimStalled");
    assert!(out["wall_ms"].as_f64().unwrap() < 10_000.);
    assert_eq!(tree["reclaim_stalled"], true);
    assert_eq!(tree["idle"], true);
    assert!(count(tree, "reclaim_streak") >= 3);
    assert!(count(tree, "collected_nodes") > 0);
    assert!(count(tree, "open") > 0);
    assert!(dir.join(out["checkpoint"].as_str().unwrap()).is_file());
}

#[test]
#[ignore = "gate 4 requires an idle CUDA device"]
fn gate_4_timeout_and_resume() {
    let _guard = DEVICE.lock().unwrap_or_else(|e| e.into_inner());
    let dir = fixture(&generate::ss(4).unwrap());
    let name = "Test · SS 4 frontier resume";
    let x = run(&dir, "solve", name, 5, &["--cap", "31"]);
    assert_eq!(x["rule"], "TimeLimit");
    let id = x["experiment_id"].as_str().unwrap();
    let checkpoint = dir.join(x["checkpoint"].as_str().unwrap());
    let modified = fs::metadata(&checkpoint).unwrap().modified().unwrap();
    let y = run(&dir, "solve", name, 5, &["--cap", "31", "--resume", id]);
    let (a, b) = (&x["frontier"], &y["frontier"]);
    println!("saved={a}\nresumed={b}");
    assert_eq!(y["rule"], "TimeLimit");
    assert_eq!(
        fs::metadata(checkpoint).unwrap().modified().unwrap(),
        modified
    );
    assert_ne!(x["experiment_id"], y["experiment_id"]);
    assert_eq!(y["resumed_from"], id);
    assert_eq!(x["session_id"], y["session_id"]);
    assert_eq!(y["cumulative"]["budget_s"], 10);
    assert_eq!(
        count(&y["cumulative"], "flips"),
        count(&x, "flips") + count(&y, "flips")
    );
    assert!(count(b, "restored") > 1);
    assert_eq!(count(b, "restored"), count(a, "open") + count(a, "closed"));
    assert_eq!(b["restored_closed"], a["closed"]);
    assert_eq!(b["restored_exclusions"], a["exclusions"]);
    assert_eq!(b["reopened"], 0);
    // The saved counts describe the retained DAG. Every drop must be
    // accounted for by a collection in this segment.
    let removed = count(b, "collected_nodes") - count(a, "collected_nodes");
    for field in ["closed", "witnesses", "max_depth"] {
        assert!(count(b, field) + removed >= count(a, field), "{field}");
    }
    let exclusions = |v: &Value| count(v, "exclusions") + count(v, "collected_exclusions");
    assert!(exclusions(b) >= exclusions(a));
    assert_eq!(
        count(b, "closed"),
        count(b, "witnesses") + count(b, "refuted")
    );
    for axis in 0..3 {
        for field in ["feasible_rank", "root_feasible"] {
            assert!(b[field][axis].as_u64().unwrap() >= a[field][axis].as_u64().unwrap());
        }
    }
    for counter in [
        "expanded",
        "refuted",
        "cumulative_refuted",
        "cumulative_exclusions",
        "root_settled",
        "root_fibers",
        "cache_hits",
        "collections",
        "collected_nodes",
        "collected_exclusions",
        "reclaimed_bytes",
        "dispatched",
        "candidates",
        "lifted",
        "gpu_lifts",
        "lift_hits",
        "limited",
        "proof_limits",
    ] {
        assert!(
            count(b, counter) >= count(a, counter),
            "{counter} regressed on resume"
        );
    }
    for rule in NAMES {
        let counts = |out: &Value| {
            count(
                out["descendant_metrics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["rule"] == rule)
                    .unwrap(),
                "ran_count",
            )
        };
        assert!(counts(&y) >= counts(&x), "{rule} regressed on resume");
    }
}
