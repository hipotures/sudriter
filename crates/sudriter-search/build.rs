use std::{env, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=device");
    println!("cargo:rerun-if-env-changed=SUDRITER_NV_RUSTC");
    if env::var_os("CARGO_FEATURE_CUDA").is_none() {
        return;
    }
    // Only the device crate needs the experimental kernel ABI. The host,
    // including the independent proof checker, uses the stable compiler.
    let mut compiler = match env::var_os("SUDRITER_NV_RUSTC") {
        Some(bin) => Command::new(bin),
        None => {
            let mut cmd = Command::new("rustup");
            cmd.args(["run", "nightly-2026-10-15", "rustc"]);
            cmd
        }
    };
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("walk.ptx");
    let status = compiler
        .args([
            "--edition=2024",
            "--target=nvptx64-nvidia-cuda",
            "--crate-type=lib",
            "--emit=asm",
            "-Copt-level=3",
            "-Cpanic=abort",
            "-Ccodegen-units=1",
            "device/walk.rs",
            "-o",
        ])
        .arg(out)
        .status()
        .expect("could not run the Rust NVPTX compiler");
    assert!(
        status.success(),
        "install the nightly device toolchain described in README.md"
    );
}
