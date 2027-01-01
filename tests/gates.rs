//! Release gates. Run with --ignored --test-threads=1 --nocapture. To split
//! the two checks across processes, give both the same fresh SUDRITER_GATE_DIR.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
    time::{Duration, Instant},
};
use sudriter_core::{TensorF2, Term, frontier::testing::branched, generate};

const CLI: &str = env!("CARGO_BIN_EXE_sudriter");
const CASES: [(&str, usize); 7] = [
    ("canonical", 15),
    ("dense", 15),
    ("mm222", 7),
    ("mm223", 11),
    ("mm224", 14),
    ("mm233", 15),
    ("mm233d", 15),
];

fn directory() -> Result<PathBuf> {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    let path = ROOT.get_or_init(|| {
        env::var_os("SUDRITER_GATE_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../../runs")
                    .join(sudriter_telemetry::uid().unwrap())
            })
    });
    fs::create_dir_all(path)?;
    Ok(path.canonicalize()?)
}

fn reference(name: &str) -> Result<Vec<u8>> {
    let t = match name {
        "canonical" => return Ok(include_bytes!("canonical.json").to_vec()),
        "dense" => return Ok(include_bytes!("dense.json").to_vec()),
        "mm222" => generate::mm(2, 2, 2)?,
        "mm223" => generate::mm(2, 2, 3)?,
        "mm224" => generate::mm(2, 2, 4)?,
        "mm233" => generate::mm(2, 3, 3)?,
        "mm233d" => generate::dense(generate::mm(2, 3, 3)?, 0x5353_335f_474c_2026)?.0,
        _ => unreachable!(),
    };
    Ok(serde_json::to_vec(&t)?)
}

fn invoke(dir: &Path, tag: &str, mut cmd: Command) -> Result<(Value, Duration)> {
    cmd.current_dir(dir)
        .env("SUDRITER_STATE_DIR", dir.join("state"))
        .env("RAYON_NUM_THREADS", "16")
        .env_remove("A2_RUN_ID")
        .env_remove("A2_HEARTBEAT");
    if env::var_os("VISUALIS_SPOOL").is_none() {
        cmd.env("VISUALIS_SPOOL", dir.join("spool"));
    }
    let start = Instant::now();
    let out = cmd.output().with_context(|| format!("{tag}: {cmd:?}"))?;
    let elapsed = start.elapsed();
    fs::write(dir.join(format!("{tag}.json")), &out.stdout)?;
    fs::write(dir.join(format!("{tag}.stderr")), &out.stderr)?;
    ensure!(
        out.status.success(),
        "{} {tag}: {} {}",
        dir.display(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok((serde_json::from_slice(&out.stdout)?, elapsed))
}

fn boundary(root: &Path, name: &str, rank: usize) -> Result<()> {
    let dir = root.join(name);
    fs::create_dir(&dir)?;
    let bytes = reference(name)?;
    let tensor: TensorF2 = serde_json::from_slice(&bytes)?;
    fs::write(dir.join("input.json"), bytes)?;
    for (verdict, cap) in [("SAT", rank), ("UNSAT", rank - 1)] {
        let mut cmd = Command::new(CLI);
        cmd.args(["solve", "input.json", "--cap"])
            .arg(cap.to_string())
            .args(["--gpu", "off", "--threads", "16", "--time-limit", "8"])
            .arg("--experiment")
            .arg(format!("Gate 5A · {name} · cap {cap}"));
        if verdict == "UNSAT" {
            cmd.args(["--cert", "proof.sdt.zst"]);
        }
        let (v, elapsed) = invoke(&dir, verdict, cmd)?;
        let entries = if verdict == "SAT" && v["verdict"] == "SAT" {
            let terms: Vec<Term> = serde_json::from_value(v["terms"].clone())?;
            ensure!(v["rank"] == rank && terms.len() == rank, "{name} rank");
            ensure!(
                sudriter_search::check_entries(&tensor, &terms),
                "{name} entries"
            );
            tensor.dims.iter().product::<usize>()
        } else {
            0
        };
        println!(
            "{}",
            json!({
                "gate":"5A", "case":name, "cap":cap, "verdict":v["verdict"], "rank":v["rank"],
                "entries_verified":entries, "solve_ms":v["solve_ms"], "verify_ms":v["verify_ms"],
                "process_ms":elapsed.as_secs_f64()*1000., "rule":v["rule"], "zstd_bytes":v["zstd_bytes"],
                "raw":dir.join(format!("{verdict}.json"))
            })
        );
        ensure!(
            v["verdict"] == verdict && v["cap"] == cap,
            "{name} cap {cap}"
        );
        ensure!(v["gpu"] == false && v["sat_calls"] == 0, "{name} backend");
        if verdict == "UNSAT" && matches!(name, "canonical" | "dense") {
            ensure!(
                elapsed < Duration::from_secs(1),
                "SS3 {name} took {elapsed:?}"
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "release boundary regression with a strict process time limit"]
fn gate_5a_reference_boundaries() -> Result<()> {
    let root = directory()?;
    let mut errors = Vec::new();
    for (name, rank) in CASES {
        if let Err(e) = boundary(&root, name, rank) {
            errors.push(format!("{name}: {e:#}"));
        }
    }
    ensure!(errors.is_empty(), "{errors:?}");
    Ok(())
}

fn replay(dir: &Path, name: &str, cap: usize, hits: Option<u64>) -> Result<()> {
    let mut cli = Command::new(CLI);
    cli.args(["verify", "input.json", "--cap"])
        .arg(cap.to_string())
        .args(["--cert", "proof.sdt.zst"]);
    let (a, _) = invoke(dir, "verify", cli)?;
    let bin = Path::new(CLI);
    let mut independent = Command::new(bin.with_file_name("sdt-gate"));
    independent
        .arg(format!("Gate 5B · independent replay · {name}"))
        .arg(bin.with_file_name("sdt-check"))
        .arg("input.json")
        .arg(cap.to_string())
        .arg("proof.sdt.zst");
    let (b, _) = invoke(dir, "standalone", independent)?;
    let size = fs::metadata(dir.join("proof.sdt.zst"))?.len();
    println!(
        "{}",
        json!({
            "gate":"5B", "case":name, "cap":cap, "cache_hits":hits, "sudriter_verify":a["verdict"],
            "sdt_check":b["verdict"], "rule":b["rule"], "zstd_bytes":size, "verify_ms":a["verify_ms"],
            "standalone_ms":b["verify_ms"], "file":dir.join("proof.sdt.zst")
        })
    );
    for v in [a, b] {
        ensure!(
            v["verdict"] == "OK" && v["cap"] == cap,
            "{name} verification"
        );
        ensure!(v["zstd_bytes"] == size && size > 0, "{name} size");
    }
    Ok(())
}

#[test]
#[ignore = "requires the release CLI, sdt-gate and standalone sdt-check"]
fn gate_5b_proof_replay() -> Result<()> {
    let root = directory()?;
    if env::var_os("SUDRITER_GATE_DIR").is_none() && !root.join("canonical").exists() {
        gate_5a_reference_boundaries()?;
    }
    for (name, rank) in CASES {
        let dir = root.join(name);
        ensure!(
            fs::read(dir.join("input.json"))? == reference(name)?,
            "{name} input"
        );
        replay(&dir, name, rank - 1, None)?;
    }

    // Two full covers are expanded before the leaf checks. The fixture counts
    // revisits to already refuted nodes and checks the scheduler's hit counter.
    let (tensor, cap, proof, hits) = branched();
    ensure!(hits > 0, "tree has no cache hit");
    let dir = root.join("cached");
    fs::create_dir(&dir)?;
    fs::write(dir.join("input.json"), serde_json::to_vec(&tensor)?)?;
    fs::write(
        dir.join("proof.sdt.zst"),
        sudriter_cert::encode(&tensor, cap, &proof)?.0,
    )?;
    replay(&dir, "cached", cap, Some(hits))
}

#[test]
fn satisfying_initial_model_precedes_warmup_and_deadline() -> Result<()> {
    let dir = directory()?.join(sudriter_telemetry::uid()?);
    fs::create_dir(&dir)?;
    let input = br#"{"field":"f2","dims":[2,2,2],"bits":[2,1,1,0]}"#;
    fs::write(dir.join("input.json"), input)?;
    let mut cmd = Command::new(CLI);
    cmd.args([
        "solve",
        "input.json",
        "--cap",
        "3",
        "--gpu",
        "off",
        "--threads",
        "1",
        "--time-limit",
        "1",
        "--warmup-secs",
        "1",
        "--experiment",
        "Initial witness before warmup",
    ]);
    let (result, elapsed) = invoke(&dir, "initial", cmd)?;
    let tensor: TensorF2 = serde_json::from_slice(input)?;
    let terms: Vec<Term> = serde_json::from_value(result["terms"].clone())?;
    ensure!(result["verdict"] == "SAT" && terms.len() == 3 && result["flips"] == 0);
    ensure!(sudriter_search::check_entries(&tensor, &terms));
    println!(
        "initial cap=3 SAT terms={} flips={} process_ms={:.3}",
        terms.len(),
        result["flips"],
        elapsed.as_secs_f64() * 1000.
    );
    Ok(())
}
