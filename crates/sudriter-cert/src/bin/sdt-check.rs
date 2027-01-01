//! Minimal command line for a verifier-only deployment.
use anyhow::{Context, Result, ensure};
use std::{fs, time::Instant};
use sudriter_cert::{read_certificate, verify_input, wide};
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(args.len() == 3, "usage: sdt-check TENSOR CAP PROOF");
    let tensor: wide::Tensor = serde_json::from_slice(&fs::read(&args[0])?)?;
    tensor.validate()?;
    let cap: usize = args[1].to_str().context("missing cap")?.parse()?;
    let bytes = read_certificate(&args[2])?;
    let threads = rayon::current_num_threads();
    let start = Instant::now();
    let (step, raw) = verify_input(&tensor, cap, &bytes)?;
    println!(
        "{}",
        serde_json::json!({"verdict":"OK","cap":cap,"rule":step.name(),"verify_ms":start.elapsed().as_secs_f64()*1000.,"threads":threads,"raw_bytes":raw,"zstd_bytes":bytes.len()})
    );
    Ok(())
}
