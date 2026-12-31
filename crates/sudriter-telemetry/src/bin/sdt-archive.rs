//! Assemble a retained producer spool into an offline Visualis archive.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::path::Path;
fn load(dir: &Path) -> Result<Vec<Value>> {
    let mut list = Vec::new();
    for file in std::fs::read_dir(dir)? {
        let path = file?.path();
        if path.extension().is_some_and(|x| x == "json") {
            list.push(serde_json::from_slice(&std::fs::read(path)?)?);
        }
    }
    Ok(list)
}
fn main() -> Result<()> {
    let path = std::env::args_os()
        .nth(1)
        .context("usage: sdt-archive RUN")?;
    let run = Path::new(&path);
    let id = run
        .file_name()
        .and_then(|s| s.to_str())
        .context("experiment ID")?;
    let mut definitions = load(&run.join("definitions"))?;
    let mut measurements = load(&run.join("pending"))?;
    ensure!(
        !definitions.is_empty() && !measurements.is_empty(),
        "archive requires retained definitions and samples"
    );
    ensure!(
        definitions
            .iter()
            .chain(&measurements)
            .all(|d| d["experiment_id"] == id),
        "inconsistent ID"
    );
    definitions.sort_by_key(|d| d["version"].as_u64());
    measurements.sort_by_cached_key(|m| {
        let time = m["observed_at"]
            .as_str()
            .and_then(|x| chrono::DateTime::parse_from_rfc3339(x).ok())
            .map(|x| x.timestamp_millis());
        (time, m["measurement_id"].to_string())
    });
    let out = json!({"protocol_version":1,"experiment_id":id,"definitions":definitions,"measurements":measurements});
    serde_json::to_writer(std::io::stdout().lock(), &out)?;
    Ok(())
}
