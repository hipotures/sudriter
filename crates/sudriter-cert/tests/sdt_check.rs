use anyhow::Result;
use std::{fs, process::Command};
use sudriter_cert::{Step, encode_input, wide::Tensor};

#[test]
fn standalone_checker_accepts_both_widths_and_binds_the_cap() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("sdt-check-{}", std::process::id()));
    fs::create_dir(&dir)?;
    let input = dir.join("input.json");
    let cert = dir.join("proof.sdt.zst");
    for c in [1, 128] {
        let tensor = Tensor {
            dims: [1, 1, c],
            bits: vec![1u128 << (c - 1)],
        };
        fs::write(&input, serde_json::to_vec(&tensor)?)?;
        fs::write(&cert, encode_input(&tensor, 0, &Step::Flat(2))?.0)?;
        let run = |cap: &str| {
            Command::new(env!("CARGO_BIN_EXE_sdt-check"))
                .env("RAYON_NUM_THREADS", "1")
                .arg(&input)
                .arg(cap)
                .arg(&cert)
                .output()
        };
        let ok = run("0")?;
        assert!(
            ok.status.success(),
            "{}",
            String::from_utf8_lossy(&ok.stderr)
        );
        let row: serde_json::Value = serde_json::from_slice(&ok.stdout)?;
        assert_eq!(row["verdict"], "OK");
        let bad = run("1")?;
        assert!(!bad.status.success());
        assert!(String::from_utf8_lossy(&bad.stderr).contains("wrong tensor, cap or version"));
    }
    fs::remove_file(input)?;
    fs::remove_file(cert)?;
    fs::remove_dir(dir)?;
    Ok(())
}
