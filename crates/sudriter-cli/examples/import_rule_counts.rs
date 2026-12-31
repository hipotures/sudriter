//! Recover counts from a chain of legacy Visualis archives with one proof
//! budget per run. Never infer durations from rounded percentages.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use sudriter_core::NAMES;

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let output = PathBuf::from(args.next().context("missing output directory")?);
    let bytes = fs::read(args.next().context("missing checkpoint")?)?;
    let checkpoint: Value = serde_json::from_slice(&bytes)?;
    let mut previous = Value::Null;
    let mut counts = BTreeMap::new();
    for file in args {
        let archive: Value = serde_json::from_slice(&fs::read(file)?)?;
        let def = archive["definitions"]
            .as_array()
            .and_then(|v| v.last())
            .context("no definition")?;
        ensure!(
            def["session"] == checkpoint["session"]
                && def["run"]["work_id"] == checkpoint["work_id"]
                && def["continuation"]["from"] == previous
                && def["experiment_id"] == archive["experiment_id"],
            "inconsistent archive chain"
        );
        previous = def["experiment_id"].clone();
        let samples = archive["measurements"]
            .as_array()
            .context("no measurements")?;
        let end = samples.last().context("empty archive")?;
        ensure!(
            end["experiment_id"] == previous
                && matches!(end["status"].as_str(), Some("completed" | "interrupted")),
            "unfinished run"
        );
        let mut boundary = None;
        for sample in samples {
            let progress = &sample["datasets"]["progress"][0];
            if let Some(cap) = progress["target"].as_u64() {
                ensure!(
                    *boundary.get_or_insert(cap) == cap,
                    "cannot recover earlier budgets from a last snapshot"
                );
            }
        }
        let rows = end["datasets"]["rules"]
            .as_array()
            .context("missing terminal counts")?;
        ensure!(rows.len() == NAMES.len(), "rule inventory mismatch");
        for name in NAMES {
            let row = rows
                .iter()
                .find(|r| r["rule"] == name)
                .context("missing rule")?;
            let calls = row["calls"].as_u64().context("invalid call count")?;
            let hits = row["hits"].as_u64().context("invalid hit count")?;
            ensure!(hits <= calls, "invalid hit count");
            let total = counts
                .entry(name)
                .or_insert(BTreeMap::from([("calls", 0u64), ("hits", 0u64)]));
            for (field, n) in [("calls", calls), ("hits", hits)] {
                let v = total.get_mut(field).unwrap();
                *v = v.checked_add(n).context("counter overflow")?;
            }
        }
    }
    ensure!(
        previous.is_string() && previous == checkpoint["id"],
        "wrong final checkpoint"
    );
    let file = output.join(format!("{:x}.json", Sha256::digest(bytes)));
    fs::create_dir_all(output)?;
    let data = serde_json::to_vec(&counts)?;
    if file.exists() {
        ensure!(fs::read(&file)? == data, "conflicting count supplement");
    } else {
        sudriter_telemetry::atomic(&file, &data, false)?;
    }
    println!("{}", file.display());
    Ok(())
}
