//! Reproduce the release acceptance run and retain its independent proof checks.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

struct Run {
    bin: PathBuf,
    out: PathBuf,
}
impl Run {
    fn invoke(&self, program: &str, tag: &str, args: &[&str]) -> Result<Value> {
        let mut job = if program == "sdt-check" && env::var_os("VISUALIS_SPOOL").is_some() {
            let mut gate = Command::new(self.bin.join("sdt-gate"));
            gate.arg(format!("Independent proof · {tag}"))
                .arg(self.bin.join(program));
            gate
        } else {
            Command::new(self.bin.join(program))
        };
        let out = job
            .current_dir(&self.out)
            .env("RAYON_NUM_THREADS", "16")
            .args(args)
            .output()?;
        let log = String::from_utf8_lossy(&out.stderr);
        ensure!(out.status.success(), "{tag} failed. {log}");
        if env::var_os("SUDRITER_VALIDATE").is_some() {
            ensure!(
                log.lines().any(|s| s.starts_with("Visualis ")),
                "no Visualis spool for {tag}"
            );
        }
        fs::write(self.out.join(format!("{tag}.json")), &out.stdout)?;
        if let Some(path) = log.lines().find_map(|s| s.strip_prefix("Visualis ")) {
            let path = Path::new(path);
            fs::write(
                self.out.join(format!("{tag}.id")),
                path.file_name().unwrap().as_encoded_bytes(),
            )?;
            if env::var_os("SUDRITER_VALIDATE").is_some() {
                let mut files = vec![path.join("definitions/00000001.json")];
                for file in fs::read_dir(path.join("pending"))? {
                    files.push(file?.path());
                }
                ensure!(
                    files.len() > 1
                        && Command::new("visualis-protocol")
                            .arg("--check-layout")
                            .args(files)
                            .status()?
                            .success(),
                    "validation failed for {tag}"
                );
            }
        }
        Ok(serde_json::from_slice(&out.stdout)?)
    }
    fn boundary(&self, label: &str, rank: usize, tensor: &str, autonomous: bool) -> Result<()> {
        let input = format!("{label}.json");
        let text = if autonomous { "rank" } else { "solve" };
        let tag = format!("{label}-{text}");
        let proof = format!("{tag}.sdt.zst");
        let cap = (rank - 1).to_string();
        let positive = rank.to_string();
        let calls: Vec<(&str, &str, Vec<&str>)> = if autonomous {
            vec![("EXACT", &cap, vec!["rank", &input, "--warmup-secs", "2"])]
        } else {
            vec![
                ("SAT", &positive, vec!["solve", &input, "--cap", &positive]),
                ("UNSAT", &cap, vec!["solve", &input, "--cap", &cap]),
            ]
        };
        for (verdict, bound, mut args) in calls {
            let trial = format!("{tag}-{bound}");
            args.extend([
                "--cert",
                &proof,
                "--time-limit",
                "8",
                "--threads",
                "16",
                "--gpu",
                "off",
                "--field",
                "f2",
            ]);
            let v = self.invoke("sudriter", &trial, &args)?;
            ensure!(
                v["verdict"] == verdict && v["sat_calls"] == 0 && v["gpu"] == false,
                "unexpected verdict in {trial}"
            );
            if verdict != "UNSAT" {
                ensure!(v["rank"] == rank, "unexpected model length");
            }
            if verdict != "SAT" {
                ensure!(
                    v["zstd_bytes"].as_u64().unwrap() < 1_000_000,
                    "oversized proof"
                );
                let check = self.invoke(
                    "sudriter",
                    &format!("{trial}-verify"),
                    &["verify", &input, "--cert", &proof, "--cap", bound],
                )?;
                let bare = self.invoke(
                    "sdt-check",
                    &format!("{trial}-standalone"),
                    &[&input, bound, &proof],
                )?;
                ensure!(
                    check["verdict"] == "OK" && bare["verdict"] == "OK",
                    "verification failure"
                );
            }
            let solve = v["solve_ms"].as_f64().unwrap();
            let verify = v["verify_ms"].as_f64().unwrap();
            let bytes = |x: &str| v[x].as_f64().unwrap_or_default() / 1000.;
            println!(
                "| {tensor} | {text} {bound} | {verdict} | {solve:.3} | {verify:.4} | {:.1} | {:.3} | {:.3} | 0 | {} |",
                solve / verify,
                bytes("raw_bytes"),
                bytes("zstd_bytes"),
                v["rule"].as_str().unwrap()
            );
        }
        Ok(())
    }
}
fn main() -> Result<()> {
    let bin = env::current_exe()?
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let dir = PathBuf::from(
        env::args_os()
            .nth(1)
            .context("provide a fresh output directory")?,
    );
    fs::create_dir(&dir)?;
    let run = Run {
        bin,
        out: dir.canonicalize()?,
    };
    println!(
        "| Tensor | Operation and cap | Verdict | Solve ms | Check ms | Ratio | Raw kB | Zstd kB | SAT calls | Decisive step |"
    );
    println!("|---|---|---|---:|---:|---:|---:|---:|---:|---|");
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    for name in ["canonical", "dense"] {
        let file = format!("{name}.json");
        fs::copy(tests.join(&file), run.out.join(&file))?;
        run.boundary(name, 15, &format!("SS3 {name}"), false)?;
    }
    run.boundary("canonical", 15, "SS3 canonical", true)?;
    for (n, p, r, dense) in [
        ("2", "2", 7, false),
        ("2", "3", 11, false),
        ("2", "4", 14, false),
        ("3", "3", 15, false),
        ("3", "3", 15, true),
    ] {
        let label = format!("mm2{n}{p}{}", if dense { "d" } else { "" });
        let file = format!("{label}.json");
        let mut g = Command::new(run.bin.join("sudriter"));
        g.current_dir(&run.out)
            .args(["generate", "mm", "2", n, p, "--out", &file]);
        if dense {
            g.args(["--gl", "0x5353335f474c2026"]);
        }
        ensure!(g.status()?.success(), "generator failure");
        run.boundary(
            &label,
            r,
            &format!("⟨2,{n},{p}⟩{}", if dense { " dense" } else { "" }),
            false,
        )?;
    }
    for name in ["canonical", "dense"] {
        let file = format!("{name}.json");
        let v = run.invoke(
            "sudriter",
            &format!("{name}-abab"),
            &[
                "bench",
                &file,
                "--cap",
                "14",
                "--threads",
                "16",
                "--rounds",
                "2",
            ],
        )?;
        println!("\n{name} ABAB means in milliseconds");
        for arm in ["A", "B"] {
            let rows = v["samples"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|x| x["arm"] == arm)
                .collect::<Vec<_>>();
            ensure!(rows.len() == 4);
            let mean = |k: &str| {
                rows.iter().map(|x| x[k].as_f64().unwrap()).sum::<f64>() / rows.len() as f64
            };
            let (s, e, c) = (mean("solve_ms"), mean("emit_ms"), mean("verify_ms"));
            println!(
                "- {arm} search {s:.3}, emit {e:.3}, check {c:.3}, total {:.3}, compressed {:.0} bytes",
                s + e + c,
                mean("compressed")
            );
        }
    }
    Ok(())
}
