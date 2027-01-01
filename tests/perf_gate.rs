//! Gate 5C. Set SDT_BASELINE to the saved CUDA binary and VISUALIS_SPOOL
//! to the live spool. Run this test alone on an idle RTX 4090.
use serde_json::Value;
use std::{env, fs, path::Path, process::Command};

#[derive(Default)]
struct Measurements {
    flips: u64,
    ms: f64,
}

impl Measurements {
    fn rate(&self) -> f64 {
        self.flips as f64 * 1000. / self.ms
    }
}

#[test]
#[ignore = "requires a saved CUDA baseline and an idle RTX 4090"]
fn gate_5c_abab() {
    let a = fs::canonicalize(env::var_os("SDT_BASELINE").expect("set SDT_BASELINE")).unwrap();
    let b = fs::canonicalize(env!("CARGO_BIN_EXE_sudriter")).unwrap();
    assert_ne!(a, b, "baseline and candidate resolve to the same file");
    assert!(env::var_os("VISUALIS_SPOOL").is_some_and(|s| !s.is_empty()));
    let uid = sudriter_telemetry::uid().unwrap();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../runs")
        .join(&uid);
    fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let input = sudriter_core::generate::ss(4).unwrap();
    fs::write(dir.join("ss4.json"), serde_json::to_vec(&input).unwrap()).unwrap();
    println!("A={} B={} logs={}", a.display(), b.display(), dir.display());
    // Both binaries derive their random walk salt from the experiment ID.
    // Fix the input, placement, worker count and budget, retain all four
    // independent walks and measure flips over the full reported wall time.
    println!("SS4 rank, 4 physical threads, 3 s warmup, 3 s total per trial");
    println!(
        "backend\tarm\tid\tcpu_flips\tgpu_flips\twall_ms\tflips/s\tkernel_flips/s\tupper\tdevice"
    );
    let mut regressions = Vec::new();
    for (backend, gpu) in [("CPU", "off"), ("GPU", "on")] {
        let mut totals = [Measurements::default(), Measurements::default()];
        for (arm, index) in [("A1", 0), ("B1", 1), ("A2", 0), ("B2", 1)] {
            let label = format!("{backend}-{arm}");
            let sample = dir.join(&label);
            fs::create_dir(&sample).unwrap();
            let mut cli = Command::new([&a, &b][index]);
            if index == 0 {
                cli.env(
                    "SUDRITER_REV",
                    env::var("SDT_BASELINE_REV").unwrap_or_else(|_| "saved-baseline".into()),
                );
            }
            let output = cli
                .current_dir(&sample)
                .env("SUDRITER_STATE_DIR", sample.join("state"))
                .env_remove("A2_RUN_ID")
                .env_remove("A2_HEARTBEAT")
                .args(["rank", "../ss4.json", "--gpu", gpu, "--threads", "4"])
                .args([
                    "--pin",
                    "physical",
                    "--time-limit",
                    "3",
                    "--warmup-secs",
                    "3",
                ])
                .arg("--experiment")
                .arg(format!(
                    "Gate 5C · SS4 walk throughput {label} · {}",
                    &uid[..8]
                ))
                .output()
                .unwrap();
            fs::write(sample.join("result.json"), &output.stdout).unwrap();
            fs::write(sample.join("stderr.log"), &output.stderr).unwrap();
            assert!(
                output.status.success(),
                "{label} {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            );
            let out: Value = serde_json::from_slice(&output.stdout).unwrap();
            let cpu = out["cpu_flips"].as_u64().unwrap();
            let cuda = out["gpu_flips"].as_u64().unwrap();
            let ms = out["wall_ms"].as_f64().unwrap();
            let flips = out["flips"].as_u64().unwrap();
            println!(
                "{backend}\t{arm}\t{}\t{cpu}\t{cuda}\t{ms:.3}\t{:.1}\t{}\t{}\t{}",
                out["experiment_id"].as_str().unwrap(),
                flips as f64 * 1000. / ms,
                out["gpu_kernel_flips_per_s"],
                out["upper"],
                out["gpu_name"]
            );
            assert_eq!(out["rule"], "TimeLimit");
            assert!(ms >= 2900. && flips > 0);
            assert_eq!(out["gpu"], gpu == "on");
            assert_eq!(cpu + cuda, flips);
            if gpu == "on" {
                assert!(out["gpu_name"].as_str().unwrap().contains("RTX 4090"));
                assert_eq!(cpu, 0);
            } else {
                assert_eq!(cuda, 0);
            }
            totals[index].flips += flips;
            totals[index].ms += ms;
        }
        let [before, after] = totals.map(|m| m.rate());
        println!(
            "{backend} total flips / total wall seconds A={before:.1} B={after:.1} delta={:+.3}%",
            100. * (after / before - 1.)
        );
        if after < before {
            regressions.push(backend);
        }
    }
    assert!(
        regressions.is_empty(),
        "lower measured aggregate throughput on {regressions:?}"
    );
}
