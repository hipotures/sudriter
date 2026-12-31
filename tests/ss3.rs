//! Rebuild both raw inputs, including the public deterministic basis change.
//! No fixture term is ever supplied to a solver.
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use sudriter_cert::{decode, encode, image, verify, verify_bytes};
use sudriter_core::*;
use sudriter_search::check_entries;
type Maps = [Vec<u32>; 3];
const SEED: u64 = 0x5353_335f_474c_2026;
fn draw(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
fn inverse(rows: &[u32]) -> Option<Vec<u32>> {
    let n = rows.len();
    let mut a = rows.to_vec();
    let mut b: Vec<u32> = (0..n).map(|i| 1 << i).collect();
    for i in 0..n {
        let p = (i..n).find(|&j| a[j] >> i & 1 != 0)?;
        a.swap(p, i);
        b.swap(p, i);
        for j in 0..n {
            if j != i && a[j] >> i & 1 != 0 {
                a[j] ^= a[i];
                b[j] ^= b[i];
            }
        }
    }
    assert!(a.iter().enumerate().all(|(i, &r)| r == 1 << i));
    Some(b)
}
fn draw_map(n: usize, s: &mut u64) -> Vec<u32> {
    loop {
        let m: Vec<_> = (0..n).map(|_| draw(s) as u32 & ((1 << n) - 1)).collect();
        if m.iter().all(|v| v.count_ones() >= 2)
            && (0..n).all(|i| m.iter().filter(|v| *v >> i & 1 != 0).count() >= 2)
            && 2 * m.iter().map(|v| v.count_ones() as usize).sum::<usize>() >= n * n
            && inverse(&m).is_some()
        {
            return m;
        }
    }
}
// Independent multiplication on elementary symmetric matrix inputs.
fn multiply(n: usize) -> TensorF2 {
    let pairs: Vec<_> = (0..n).flat_map(|i| (i..n).map(move |j| (i, j))).collect();
    let mut t = TensorF2::zero([pairs.len(), pairs.len(), n * n]);
    let entry = |pair, i: usize, j: usize| pair == (i.min(j), i.max(j));
    for (a, &x) in pairs.iter().enumerate() {
        for (b, &y) in pairs.iter().enumerate() {
            for i in 0..n {
                for k in 0..n {
                    let v = (0..n).filter(|&j| entry(x, i, j) && entry(y, j, k)).count() % 2;
                    t.bits[pairs.len() * a + b] |= (v as u32) << (i * n + k);
                }
            }
        }
    }
    t
}
fn run(dir: &Path, cmd: &[&str]) -> Value {
    let mut c = Command::new(env!("CARGO_BIN_EXE_sudriter"));
    if std::env::var_os("VISUALIS_SPOOL").is_none() {
        c.env("VISUALIS_SPOOL", dir.join("spool"));
    }
    let result = c.current_dir(dir).args(cmd).output().unwrap();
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
fn directory() -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join("runs").join(sudriter_telemetry::uid().unwrap());
    fs::create_dir_all(&dir).unwrap();
    dir.canonicalize().unwrap()
}
fn fixture(name: &str) -> (PathBuf, TensorF2, Maps) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests")
        .join(format!("{name}.json"))
        .canonicalize()
        .unwrap();
    let record: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let t: TensorF2 = serde_json::from_value(record.clone()).unwrap();
    let mut state = SEED;
    let map: Maps = t.dims.map(|n| {
        if name == "canonical" {
            (0..n).map(|i| 1 << i).collect()
        } else {
            draw_map(n, &mut state)
        }
    });
    let inv = map.clone().map(|m| inverse(&m).unwrap());
    assert_eq!(record["matrix_rows"], serde_json::json!(map));
    assert_eq!(record["inverse_rows"], serde_json::json!(inv));
    let mut raw = multiply(3);
    for (i, m) in map.iter().enumerate() {
        raw = raw.map(i, m)
    }
    assert_eq!(raw, t);
    (path, t, inv)
}
#[test]
fn free_decisions_and_rank() {
    let dir = directory();
    for name in ["canonical", "dense"] {
        let (path, t, inv) = fixture(name);
        let input = path.to_str().unwrap();
        let sat = run(&dir, &["solve", input, "--cap", "15", "--time-limit", "5"]);
        assert_eq!(sat["verdict"], "SAT");
        let v: Vec<Term> = serde_json::from_value(sat["terms"].clone()).unwrap();
        assert_eq!(v.len(), 15);
        assert!(check_entries(&t, &v));
        let canonical: Vec<_> = v
            .iter()
            .map(|w| std::array::from_fn(|i| image(&inv[i], w[i])))
            .collect();
        assert!(check_entries(&multiply(3), &canonical));
        let z = "free.sdt.zst";
        let no = run(
            &dir,
            &[
                "solve",
                input,
                "--cap",
                "14",
                "--time-limit",
                "5",
                "--cert",
                z,
            ],
        );
        assert_eq!(no["verdict"], "UNSAT");
        assert!(no["zstd_bytes"].as_u64().unwrap() < 1_000_000);
        let check = run(&dir, &["verify", input, "--cap", "14", "--cert", z]);
        assert_eq!(check["verdict"], "OK");
        let bytes = fs::read(dir.join(z)).unwrap();
        tamper(&t, &bytes);
        if name == "canonical" {
            let result = run(
                &dir,
                &[
                    "rank",
                    input,
                    "--warmup-secs",
                    "2",
                    "--time-limit",
                    "6",
                    "--cert",
                    z,
                ],
            );
            assert_eq!(result["verdict"], "EXACT");
            assert_eq!(result["rank"], 15);
            assert_eq!(bytes, fs::read(dir.join(z)).unwrap());
            assert_eq!(
                run(&dir, &["verify", input, "--cap", "14", "--cert", z])["verdict"],
                "OK"
            );
        }
    }
}
fn tamper(t: &TensorF2, bytes: &[u8]) {
    for i in [0, 7, bytes.len() / 2, bytes.len() - 1] {
        let mut changed = bytes.to_vec();
        changed[i] ^= 64;
        assert!(verify_bytes(t, 14, &changed).is_err())
    }
    assert!(verify_bytes(t, 15, bytes).is_err());
    let mut other = t.clone();
    other.bits[2] ^= 1;
    assert!(verify_bytes(&other, 14, bytes).is_err());
    let (Step::Grid(mut g), _) = decode(t, 14, bytes).unwrap() else {
        panic!()
    };
    let invalid = |g: &Grid| {
        let (z, _) = encode(t, 14, &Step::Grid(g.clone())).unwrap();
        assert!(verify_bytes(t, 14, &z).is_err())
    };
    let h = g.masks[0];
    g.masks[0] = 0;
    invalid(&g);
    g.masks[0] = h;
    g.masks[0] ^= 1;
    invalid(&g);
    g.masks[0] = h;
    let cell = g
        .cells
        .iter()
        .position(|c| matches!(c, Some(Step::Labels(_))))
        .unwrap();
    let old = g.cells[cell].take();
    g.cells[cell] = Some(Step::Labels(vec![0]));
    invalid(&g);
    g.cells[cell] = old;
    if let Some(Step::Labels(v)) = &mut g.cells[cell] {
        v.pop();
    }
    assert!(verify(t, 14, &Step::Grid(g)).is_err())
}
#[test]
fn cross_and_tight_both_certify() {
    let (_, t, _) = fixture("dense");
    let mut s = NodeState::new(t.clone(), 14);
    let mut budget = Budget::new(500000, std::time::Duration::from_secs(3));
    budget.optimized = false;
    let RuleOutcome::Excluded(p) = dispatch(
        &rules::mixed_grid::MixedGrid,
        &mut s,
        EventMask::ROOT,
        &budget,
    ) else {
        panic!()
    };
    assert_eq!(p.name(), "Cross");
    verify(&t, 14, &p).unwrap();
}
