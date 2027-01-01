//! Check the full rule inventory and ask Lean for the dependencies of every theorem.
use anyhow::{Result, ensure};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

fn inventory(path: &str, ext: &str) -> BTreeMap<String, String> {
    let mut files = BTreeMap::new();
    for file in fs::read_dir(path).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|e| e == ext) {
            let name = path.file_stem().unwrap().to_str().unwrap();
            let key = name.to_ascii_lowercase().replace('_', "");
            assert!(files.insert(key, name.to_owned()).is_none());
        }
    }
    files
}

fn main() -> Result<()> {
    std::env::set_current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))?;
    let lean = inventory("lean/Sudriter/Rules", "lean");
    let rust = inventory("crates/sudriter-core/src/rules", "rs");
    ensure!(
        lean.keys().eq(rust.keys()) && rust.len() == sudriter_core::N,
        "rule inventory mismatch"
    );
    let mut file = String::new();
    for name in lean.values() {
        file.push_str(&format!("import Sudriter.Rules.{name}\n"));
    }
    let mut n = 0;
    for (key, name) in lean
        .iter()
        .map(|(k, n)| (k.as_str(), format!("Rules/{n}")))
        .chain([("core", "Core".into())])
    {
        let source = fs::read_to_string(format!("lean/Sudriter/{name}.lean"))?;
        ensure!(
            !source
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|x| matches!(
                    x,
                    "sorry" | "sorryAx" | "admit" | "axiom" | "native_decide" | "unsafe" | "opaque"
                )),
            "unexpected placeholder"
        );
        let mut count = 0;
        for line in source.lines() {
            if let Some(t) = line.strip_prefix("theorem ") {
                let t = t.split_whitespace().next().unwrap();
                file.push_str(&format!("#print axioms Sudriter.{t}\n"));
                count += 1;
            }
        }
        ensure!(count > 0);
        if key != "core" {
            let rule = &rust[key];
            let code = fs::read_to_string(format!("crates/sudriter-core/src/rules/{rule}.rs"))?;
            ensure!(code.matches("impl Rule for ").count() == 1);
        }
        println!("{name}.lean {count}");
        n += count;
    }
    let dir = Path::new("runs").join(sudriter_telemetry::uid()?);
    fs::create_dir_all(&dir)?;
    let path = dir.join("Inventory.lean");
    fs::write(&path, file)?;
    let result = Command::new("lake")
        .args(["env", "lean"])
        .arg(path.canonicalize()?)
        .current_dir("lean")
        .output()?;
    let text = String::from_utf8(result.stdout)?;
    println!("{text}");
    ensure!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    ensure!(!text.contains("sorryAx") && text.matches("Sudriter.").count() == n);
    for line in text.lines() {
        if let Some((_, deps)) = line.split_once('[') {
            for dep in deps.trim_end_matches(']').split(", ") {
                ensure!(
                    matches!(dep, "propext" | "Classical.choice" | "Quot.sound"),
                    "unapproved axiom {dep}"
                );
            }
        }
    }
    println!("{} mirrored rules, {n} theorems checked", rust.len());
    Ok(())
}
