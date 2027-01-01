//! Gate 5C. Observe actual publication events from the CLI under a private
//! A2 runner fixture. Keep a complete local spool for offline validation.
#![cfg(all(target_os = "linux", feature = "cuda"))]

use serde_json::Value;
use std::{
    env,
    ffi::CString,
    fs,
    io::Read,
    os::fd::FromRawFd,
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    time::Instant,
};
use sudriter_core::{NAMES, generate};
use sudriter_telemetry::{atomic, uid};

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

// Skip node payloads here. The subsequent CLI resume validates the full graph.
#[derive(serde::Deserialize)]
struct Saved {
    id: String,
    frontier: Frontier,
}

#[derive(serde::Deserialize)]
struct Frontier {
    metrics: Value,
}

// Inspect publications in kernel order, even if a writer overwrites the same
// checkpoint repeatedly. Use blocking notifications instead of timed probes.
struct Watch {
    file: fs::File,
    runner: i32,
    states: i32,
}

impl Watch {
    fn new(a2: &Path, state: &Path) -> Self {
        // SAFETY: inotify_init1 returns a new file descriptor on success.
        let fd = unsafe { libc::inotify_init1(libc::IN_CLOEXEC) };
        assert!(fd >= 0);
        // SAFETY: file becomes the sole owner of the valid descriptor.
        let file = unsafe { fs::File::from_raw_fd(fd) };
        let add = |dir: &Path| {
            let path = CString::new(dir.as_os_str().as_encoded_bytes()).unwrap();
            // SAFETY: file and the NUL-terminated path remain live for the call.
            let wd = unsafe {
                libc::inotify_add_watch(
                    fd,
                    path.as_ptr(),
                    libc::IN_CREATE | libc::IN_MOVED_TO | libc::IN_MODIFY,
                )
            };
            assert!(wd >= 0);
            wd
        };
        Self {
            file,
            runner: add(a2),
            states: add(state),
        }
    }

    fn run(mut self, a2: &Path, child: Child, stop: bool) -> (Output, Vec<String>, usize) {
        let mut writes = vec![];
        let mut checkpoints = 0;
        let pid = child.id();
        let result = std::thread::scope(|s| {
            let done = s.spawn(move || {
                let output = child.wait_with_output();
                fs::write(a2.join("test-ended"), []).unwrap();
                output.unwrap()
            });
            let mut buffer = [0u8; 8192];
            'events: loop {
                let n = self.file.read(&mut buffer).unwrap();
                let mut bytes = &buffer[..n];
                while !bytes.is_empty() {
                    let header = size_of::<libc::inotify_event>();
                    assert!(bytes.len() >= header);
                    // SAFETY: the kernel returned a full event header. The
                    // backing byte array need not have native alignment.
                    let e = unsafe {
                        bytes
                            .as_ptr()
                            .cast::<libc::inotify_event>()
                            .read_unaligned()
                    };
                    assert_eq!(e.mask & libc::IN_Q_OVERFLOW, 0);
                    let end = header + e.len as usize;
                    let name = std::str::from_utf8(&bytes[header..end])
                        .unwrap()
                        .trim_end_matches('\0');
                    bytes = &bytes[end..];
                    if name == "test-ended" {
                        break 'events;
                    }
                    if e.wd == self.states {
                        if name.ends_with(".json") || name.ends_with(".resolved") {
                            // A synced temp file may be hard-linked (CREATE)
                            // or renamed (MOVED_TO). Its public path must
                            // never receive a write after publication.
                            assert_eq!(e.mask & libc::IN_MODIFY, 0, "non-atomic state {name}");
                            checkpoints += 1;
                            writes.push(name.to_owned());
                        }
                    } else if e.wd == self.runner && e.mask & libc::IN_MOVED_TO != 0 {
                        if stop && name == "heartbeat" {
                            let live = read(a2.join(name));
                            if live["phase"] == "BOUNDARY_RACE"
                                && live["wall_s"].as_f64().unwrap() >= 5.
                            {
                                assert_eq!(checkpoints, 0, "checkpoint published by heartbeat");
                                fs::write(a2.join("pause"), []).unwrap();
                            }
                        }
                        if stop && name == "paused" {
                            fs::write(a2.join("stop"), []).unwrap();
                        }
                        writes.push(name.to_owned());
                    }
                }
            }
            done.join().unwrap()
        });
        // GNU timeout creates a process group. Check it is empty after reap.
        // SAFETY: signal zero tests for existence without delivering a signal.
        assert_eq!(unsafe { libc::kill(-(pid as i32), 0) }, -1);
        assert_eq!(
            std::io::Error::last_os_error().raw_os_error(),
            Some(libc::ESRCH)
        );
        (result, writes, checkpoints)
    }
}

fn validate(root: &Path, id: &str, heartbeat: &Value, phase: &str, from: Option<&str>) {
    let dir = root.join("spool").join(id);
    let def = dir.join("definitions/00000001.json");
    let mut files: Vec<_> = fs::read_dir(dir.join("pending"))
        .unwrap()
        .map(|f| f.unwrap().path())
        .collect();
    files.sort();
    let result = Command::new("visualis-protocol")
        .arg("--check-layout")
        .arg(&def)
        .args(&files)
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    // The source may consume pending files immediately. Publish a byte-exact
    // copy of the validated documents, definition first, at the real spool.
    let target = PathBuf::from(env::var_os("VISUALIS_SPOOL").expect("set VISUALIS_SPOOL")).join(id);
    for path in std::iter::once(&def).chain(&files) {
        let dst = target.join(path.strip_prefix(&dir).unwrap());
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        atomic(&dst, &fs::read(path).unwrap(), false).unwrap();
    }
    let spec = read(def);
    assert_eq!(spec["session"]["id"], "sudriter-lifecycle");
    assert_eq!(spec["continuation"]["from"].as_str(), from);
    assert_eq!(spec["experiment_id"], id);
    assert!(files.len() >= 2);
    let (last, running) = files.split_last().unwrap();
    for path in running {
        assert_eq!(read(path)["status"], "running");
    }
    let end = read(last);
    assert_eq!(
        end["status"],
        if phase == "STOPPED" {
            "interrupted"
        } else {
            "completed"
        }
    );
    let data = &end["datasets"];
    assert_eq!(data["progress"][0]["phase"], phase);
    assert_eq!(data["progress"][0]["event"], "end");
    assert_eq!(
        data["decision"][0]["verdict"],
        if phase == "SAT" { "SAT" } else { "UNKNOWN" }
    );
    let metrics = &heartbeat["frontier"];
    let detail = &data["proof_frontier_v2"][0];
    for (field, value) in data["proof_frontier"][0].as_object().unwrap() {
        assert_eq!(&detail[field.as_str()], value, "{field}");
    }
    let count = |field: &str| metrics[field].as_u64().unwrap();
    assert_eq!(count("closed"), count("witnesses") + count("refuted"));
    assert!(count("memory_pending") <= count("open"));
    for (dataset, fields) in [
        (
            "proof_frontier_v2",
            &["witnesses", "refuted", "memory_pending", "proof_limits"][..],
        ),
        (
            "proof_frontier",
            &[
                "expanded",
                "open",
                "closed",
                "max_depth",
                "cache_hits",
                "exclusions",
                "restored",
                "limited",
            ][..],
        ),
        (
            "exchange",
            &[
                "dispatched",
                "candidates",
                "lifted",
                "gpu_lifts",
                "lift_hits",
            ][..],
        ),
    ] {
        for &field in fields {
            assert!(metrics[field].is_u64(), "missing {field}");
            assert_eq!(data[dataset][0][field], metrics[field], "{field}");
        }
    }
    assert!(heartbeat["lifts"].is_u64());
    assert_eq!(data["walks"][0]["lifts"], heartbeat["lifts"]);
    assert_eq!(heartbeat["cpu_flips"], 0);
    assert_eq!(data["flip_counts"][1]["this_run"], "0");
    assert_eq!(
        data["flip_counts"][0]["this_run"],
        heartbeat["gpu_flips"].to_string()
    );
    if phase != "SAT" {
        assert!(heartbeat["gpu_flips"].as_u64().unwrap() > 0);
        assert!(heartbeat["gpu_batches"].as_u64().unwrap() > 0);
        assert!(metrics["max_depth"].as_u64().unwrap() >= 2);
        let rules = data["descendant_rules"].as_array().unwrap();
        assert_eq!(rules.len(), NAMES.len());
        for name in NAMES {
            assert!(
                rules
                    .iter()
                    .any(|r| r["rule"] == name && r["ran_count"].is_u64())
            );
        }
    }
    println!(
        "visualis-protocol --check-layout exit=0 id={id} measurements={} terminal={} heartbeat={heartbeat}",
        files.len(),
        end["status"]
    );
}

#[test]
#[ignore = "gate 5C requires RTX 4090, Visualis and Linux inotify"]
fn gate_5c_lifecycle() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runs")
        .join(uid().unwrap());
    fs::create_dir_all(root.join("state")).unwrap();
    let root = root.canonicalize().unwrap();
    println!("gate 5C artifacts {}", root.display());
    let tensor = generate::ss(4).unwrap();
    fs::write(
        root.join("input.json"),
        serde_json::to_vec(&tensor).unwrap(),
    )
    .unwrap();
    let mut previous = None::<String>;
    for phase in ["STOPPED", "TIME LIMIT", "SAT"] {
        let dir = root.join(phase);
        let a2 = dir.join(".a2");
        fs::create_dir_all(&a2).unwrap();
        let run = uid().unwrap();
        let stop = phase == "STOPPED";
        let sat = phase == "SAT";
        let state = root.join("state");
        let watch = Watch::new(&a2, &state);
        let mut cli = Command::new("timeout");
        cli.current_dir(&dir)
            .env("SUDRITER_STATE_DIR", &state)
            .env("VISUALIS_SPOOL", root.join("spool"))
            .env("A2_SESSION", "sudriter-lifecycle")
            .env("A2_RUN_ID", &run)
            .env("A2_HEARTBEAT", a2.join("heartbeat"))
            .args([
                "--kill-after=3s",
                "25s",
                env!("CARGO_BIN_EXE_sudriter"),
                "solve",
                "../input.json",
                "--gpu",
                "on",
                "--threads",
                "8",
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if sat {
            cli.args([
                "--experiment",
                "5C immediate SAT and atomic witness",
                "--cap",
                "100",
                "--time-limit",
                "1",
                "--warmup-secs",
                "1",
                "--witness",
                "model.json",
            ]);
        } else {
            cli.args([
                "--experiment",
                "5C CUDA pause, stop and continuation",
                "--cap",
                "31",
                "--time-limit",
                if stop { "15" } else { "2" },
            ]);
            if let Some(id) = &previous {
                cli.args(["--resume", id]);
            }
        }
        let start = Instant::now();
        let (output, writes, publications) = watch.run(&a2, cli.spawn().unwrap(), stop);
        let elapsed = start.elapsed().as_secs_f64();
        fs::write(dir.join("stdout.json"), &output.stdout).unwrap();
        fs::write(dir.join("stderr.log"), &output.stderr).unwrap();
        println!(
            "phase={phase} exit={:?} elapsed_s={elapsed:.6} group_empty=true atomic={writes:?}",
            output.status.code()
        );
        assert_eq!(
            output.status.code(),
            Some(if stop { 75 } else { 0 }),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let reg = fs::read_to_string(a2.join("visualis-experiment")).unwrap();
        let id = reg.trim_end().strip_prefix(&format!("{run} ")).unwrap();
        let heartbeat = read(a2.join("heartbeat"));
        assert_eq!(heartbeat, read(a2.join("progress.json")));
        assert_eq!(heartbeat["phase"], phase);
        let moves = |key: &str| writes.iter().filter(|s| *s == key).count();
        assert_eq!(publications, 1, "expected one state publication");
        assert!(moves("heartbeat") >= 2);
        assert_eq!(moves("heartbeat"), moves("progress.json"));
        assert_eq!(moves("checkpoint.json"), usize::from(stop));
        assert_eq!(moves("visualis-experiment"), 1);
        let file = format!("{id}.{}", if sat { "resolved" } else { "json" });
        assert_eq!(moves(&file), 1);
        if !sat {
            let input = std::io::BufReader::new(fs::File::open(state.join(&file)).unwrap());
            let saved: Saved = serde_json::from_reader(input).unwrap();
            assert_eq!(saved.id, id);
            assert_eq!(saved.frontier.metrics, heartbeat["frontier"]);
        }
        assert!(!dir.join("boundary.sdt.zst").exists());
        assert!(!a2.join("stop").exists() && !a2.join("paused").exists());
        validate(&root, id, &heartbeat, phase, previous.as_deref());
        if stop {
            assert_eq!(moves("paused"), 1);
            assert!(moves("heartbeat") >= 3);
            assert_eq!(read(a2.join("checkpoint.json")), heartbeat);
            assert!(elapsed < 15.);
            previous = Some(id.to_owned());
        } else {
            let out: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(out["experiment_id"], id);
            assert_eq!(out["frontier"], heartbeat["frontier"]);
            if sat {
                assert_eq!(out["verdict"], "SAT");
                assert_eq!(read(state.join(&file))["prior_verdict"], "SAT");
                assert_eq!(out["flips"], 0);
                let terms: Vec<sudriter_core::Term> =
                    serde_json::from_value(read(dir.join("model.json"))).unwrap();
                assert!(sudriter_search::check_entries(&tensor, &terms));
            } else {
                assert_eq!(out["resumed_from"].as_str(), previous.as_deref());
                assert_eq!(out["verdict"], "UNKNOWN");
                assert_eq!(out["rule"], "TimeLimit");
                assert!(elapsed >= 2.);
                assert!(out["frontier"]["restored"].as_u64().unwrap() > 1);
                assert_eq!(out["frontier"]["reopened"], 0);
            }
            previous = None;
        }
    }
}
