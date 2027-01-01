pub fn run(dir: &Path, cmd: &[&str]) -> Value {
    let mut c = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    if std::env::var_os("VISUALIS_SPOOL").is_none() {
        c.env("VISUALIS_SPOOL", dir.join("spool"));
    }
    c.current_dir(dir).args(cmd);
    if matches!(cmd[0], "solve" | "rank") {
        c.args(["--gpu", "off"]);
    }
    let result = c.output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let out: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(out["sat_calls"], 0);
    assert_eq!(out["gpu"], false);
    out
}
pub fn directory() -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join("target/cli-tests").join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    dir.canonicalize().unwrap()
}
