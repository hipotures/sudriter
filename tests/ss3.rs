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
include!("cli.inc.rs");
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
            let rank_bytes = fs::read(dir.join(z)).unwrap();
            verify_bytes(&t, 14, &rank_bytes).unwrap();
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
    let (step, _) = decode(t, 14, bytes).unwrap();
    match step {
        Step::Grid(mut g) => {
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
        Step::Cover(axis, _, mut children) => {
            assert!(!children.is_empty());
            let bad = Step::Cover(axis, 0, children.clone());
            let (z, _) = encode(t, 14, &bad).unwrap();
            assert!(verify_bytes(t, 14, &z).is_err());
            children.pop();
            assert!(verify(t, 14, &Step::Cover(axis, 1, children)).is_err());
        }
        Step::TightCover(mut w) => {
            assert!(!w.images.is_empty());
            w.images[0].1.fill(0);
            assert!(verify(t, 14, &Step::TightCover(w)).is_err());
        }
        Step::OrbitTransport(axis, mut w) => {
            assert!(!w.reps.is_empty());
            let mut bad_mask = w.clone();
            bad_mask.mask = 0;
            assert!(verify(t, 14, &Step::OrbitTransport(axis, bad_mask)).is_err());
            w.reps.pop();
            assert!(verify(t, 14, &Step::OrbitTransport(axis, w)).is_err());
        }
        Step::SubspaceConflict(axis, mut w) => {
            assert!(!w.reps.is_empty());
            w.reps.pop();
            assert!(verify(t, 14, &Step::SubspaceConflict(axis, w)).is_err());
        }
        Step::SimultaneousLifts(mut w) => {
            w.masks[0][0] = 0;
            assert!(verify(t, 14, &Step::SimultaneousLifts(w)).is_err());
        }
        Step::HyperedgeConflict(axis, mut w) => {
            assert!(!w.reps.is_empty());
            w.reps.pop();
            assert!(verify(t, 14, &Step::HyperedgeConflict(axis, w)).is_err());
        }
        Step::OutputTransfer(mut w) => {
            w.masks[0][0] = 0;
            assert!(verify(t, 14, &Step::OutputTransfer(w)).is_err());
        }
        Step::SkewAugmentation(mut w) => {
            w.masks[0][0] = 0;
            assert!(verify(t, 14, &Step::SkewAugmentation(w)).is_err());
        }
        Step::MovingSkew(mut w) => {
            w.a_polys[0][0] = 0;
            assert!(verify(t, 14, &Step::MovingSkew(w)).is_err());
        }
        Step::MovingProducts(mut w) => {
            w.a_polys[0][0] = 0;
            assert!(verify(t, 14, &Step::MovingProducts(w)).is_err());
        }
        Step::CoupledConductors(mut w) => {
            w.a_masks[0] = 0;
            assert!(verify(t, 14, &Step::CoupledConductors(w)).is_err());
        }
        Step::ProjectionMoments(mut w) => {
            w.a_masks[0] = 0;
            assert!(verify(t, 14, &Step::ProjectionMoments(w)).is_err());
        }
        Step::OrbitResidual(mut w) => {
            w.targets[0] = 0;
            assert!(verify(t, 14, &Step::OrbitResidual(w)).is_err());
        }
        Step::AnisotropicKrawtchouk(a, mut w) => {
            match w.as_mut() {
                sudriter_cert::anisotropic_krawtchouk::Witness::CutParity { score } => {
                    score.iter_mut().for_each(|v| *v = -*v);
                }
                sudriter_cert::anisotropic_krawtchouk::Witness::AnisotropicDual {
                    terms,
                    pencils,
                    ..
                } => {
                    terms.clear();
                    pencils.clear();
                }
            }
            assert!(verify(t, 14, &Step::AnisotropicKrawtchouk(a, w)).is_err());
        }
        other => panic!("unexpected proof {}", other.name()),
    }
}
#[test]
fn cross_and_tight_both_certify() {
    let (_, t, _) = fixture("dense");
    let mut s = NodeState::new(t.clone(), 14);
    // 1024 cells: pass a total node budget shared across all cells (~500k/cell,
    // matching the original test's per-cell search depth) now that root enforces
    // within_slice and divides b.nodes by m * n.
    let mut budget = Budget::new(512_000_000, std::time::Duration::from_secs(30));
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
