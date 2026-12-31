//! Minimal command line for a verifier-only deployment.
use anyhow::{Context, Result, ensure};
use std::{fs, io::Read, time::Instant};
use sudriter_cert::{MAX_BYTES, TensorF2, verify_bytes};
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(args.len() == 3, "usage: sdt-check TENSOR CAP PROOF");
    let tensor: TensorF2 = serde_json::from_slice(&fs::read(&args[0])?)?;
    tensor.validate()?;
    let cap: usize = args[1].to_str().context("missing cap")?.parse()?;
    let mut bytes = Vec::new();
    fs::File::open(&args[2])?
        .take((MAX_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    let threads = rayon::current_num_threads();
    let start = Instant::now();
    let (step, raw) = verify_bytes(&tensor, cap, &bytes)?;
    println!(
        "{}",
        serde_json::json!({"verdict":"OK","cap":cap,"rule":step.name(),"verify_ms":start.elapsed().as_secs_f64()*1000.,"threads":threads,"raw_bytes":raw,"zstd_bytes":bytes.len()})
    );
    Ok(())
}
