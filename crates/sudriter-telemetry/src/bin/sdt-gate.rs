//! Give external checks (including Lean and Cargo) a distinct experiment identity.
use anyhow::{Context, Result};
fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let view = sudriter_telemetry::View::gate(&args.next().context("missing title")?)?;
    view.event("running")?;
    let job = std::process::Command::new(args.next().context("missing executable")?)
        .args(args)
        .status();
    let code = job?.code().unwrap_or(1);
    view.event(if code == 0 { "completed" } else { "failed" })?;
    std::process::exit(code)
}
