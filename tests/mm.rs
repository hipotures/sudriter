//! Exercise the public generators, both decisions, portable proof decoding
//! and the scalar entry oracle. No input decomposition is supplied.
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use sudriter_cert::{Step, decode, encode, image, verify_bytes};
use sudriter_core::{FieldSpec, TensorF2, Term, generate};
use sudriter_search::check_entries;
include!("cli.inc.rs");

fn generate_file(dir: &Path, args: &[&str]) -> TensorF2 {
    let output = Command::new(env!("CARGO_BIN_EXE_sudriter"))
        .current_dir(dir)
        .args(["--field", "f2", "generate"])
        .args(args)
        .args(["--out", "next.json"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::rename(dir.join("next.json"), dir.join("input.json")).unwrap();
    serde_json::from_slice(&fs::read(dir.join("input.json")).unwrap()).unwrap()
}
fn damage(t: &TensorF2, r: usize, bytes: &[u8]) {
    let (mut step, _) = decode(t, r, bytes).unwrap();
    let corrupted = match &mut step {
        Step::Swap(_, child) => child.as_mut(),
        p => p,
    };
    match corrupted {
        Step::Grid(g) => g.masks[0] = 0,
        Step::Multiplicity(w) if !w.masks.is_empty() => {
            assert!(matches!(w.units[0].1, Step::Flag(_)));
            w.units[0].1 = Step::Flag(0);
        }
        Step::Multiplicity(w) => w.conflicts.clear(),
        Step::TightCover(w) => {
            assert!(!w.images.is_empty());
            let mut k = w.clone();
            k.maps[0] = k.maps[1].clone();
            let bad = Step::Swap(1, Box::new(Step::TightCover(k)));
            let z = encode(t, r, &bad).unwrap().0;
            assert!(verify_bytes(t, r, &z).is_err());
            w.images[0].1.fill(0);
        }
        Step::SplitCompatibility(a) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            *a = 3;
        }
        Step::PencilDual(a, w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            if let Some(pos) = w
                .cuts
                .iter()
                .position(|c| matches!(c.cut, sudriter_cert::pencil_dual::Cut::Pencil { .. }))
            {
                if let sudriter_cert::pencil_dual::Cut::Pencil { l, .. } = &mut w.cuts[pos].cut {
                    l[0] ^= l[1];
                }
            } else {
                *a = 3;
            }
        }
        Step::SubspaceConflict(a, w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            if !w.reps.is_empty() {
                w.reps.pop();
            } else {
                *a = 3;
            }
        }
        Step::SimultaneousLifts(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.masks[0][0] = 0;
        }
        Step::HyperedgeConflict(a, w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            if !w.reps.is_empty() {
                w.reps.pop();
            } else {
                *a = 3;
            }
        }
        Step::OutputTransfer(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.masks[0][0] = 0;
        }
        Step::SkewAugmentation(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.masks[0][0] = 0;
        }
        Step::MovingSkew(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.a_polys[0][0] = 0;
        }
        Step::MovingProducts(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.a_polys[0][0] = 0;
        }
        Step::CoupledConductors(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.a_masks[0] = 0;
        }
        Step::ProjectionMoments(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.a_masks[0] = 0;
        }
        Step::OrbitResidual(w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
            w.targets[0] = 0;
        }
        Step::AnisotropicKrawtchouk(_, w) => {
            assert!(verify_bytes(t, r + 1, bytes).is_err());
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
        }
        other => panic!("unexpected proof {}", other.name()),
    }
    let z = encode(t, r, &step).unwrap().0;
    assert!(verify_bytes(t, r, &z).is_err());
}
#[test]
fn free_rectangular_boundaries() {
    let dir = directory();
    for (m, n, p, r, dense) in [
        (2, 2, 2, 7, false),
        (2, 2, 3, 11, false),
        (2, 2, 4, 14, false),
        (2, 3, 3, 15, false),
        (2, 3, 3, 15, true),
    ] {
        let dims = [m, n, p].map(|v| v.to_string());
        let mut args = vec!["mm", &dims[0], &dims[1], &dims[2]];
        if dense {
            args.extend(["--gl", "0x5353335f474c2026"]);
        }
        let t = generate_file(&dir, &args);
        let canonical = generate::mm(m, n, p).unwrap();
        assert_eq!(t.dims, [m * n, n * p, m * p]);
        for i in 0..m * n {
            for j in 0..n * p {
                let u = if i % n == j / p {
                    1 << ((i / n) * p + j % p)
                } else {
                    0
                };
                assert_eq!(canonical.bits[i * n * p + j], u);
            }
        }
        let sat = run(
            &dir,
            &[
                "solve",
                "input.json",
                "--time-limit",
                "6",
                "--cap",
                &r.to_string(),
            ],
        );
        assert_eq!(sat["verdict"], "SAT");
        let v: Vec<Term> = serde_json::from_value(sat["terms"].clone()).unwrap();
        assert_eq!(v.len(), r);
        assert!(check_entries(&t, &v));
        if dense {
            let (changed, maps, inverse) =
                generate::dense(canonical.clone(), 0x5353_335f_474c_2026).unwrap();
            assert_eq!(changed, t);
            for g in maps {
                assert!(g.iter().all(|x| x.count_ones() >= 2));
                assert!((0..g.len()).all(|i| g.iter().filter(|x| *x >> i & 1 == 1).count() >= 2));
                assert!(
                    g.iter().map(|x| x.count_ones() as usize).sum::<usize>() * 2
                        >= g.len() * g.len()
                );
            }
            let w: Vec<_> = v
                .iter()
                .map(|w| std::array::from_fn(|i| image(&inverse[i], w[i])))
                .collect();
            assert!(check_entries(&canonical, &w));
        } else {
            assert_eq!(t, canonical)
        }
        let cut = (r - 1).to_string();
        let no = run(
            &dir,
            &[
                "solve",
                "input.json",
                "--time-limit",
                "6",
                "--cap",
                &cut,
                "--cert",
                "proof.sdt.zst",
            ],
        );
        assert_eq!(no["verdict"], "UNSAT");
        let ok = run(
            &dir,
            &[
                "verify",
                "input.json",
                "--cap",
                &cut,
                "--cert",
                "proof.sdt.zst",
            ],
        );
        assert_eq!(ok["verdict"], "OK");
        let bytes = fs::read(dir.join("proof.sdt.zst")).unwrap();
        assert!(bytes.len() < 1_000_000);
        damage(&t, r - 1, &bytes);
    }
}
#[test]
fn arbitrary_inputs_and_reserved_fields() {
    let dir = directory();
    let mm = generate::mm(2, 2, 2).unwrap();
    assert_eq!(
        generate_file(&dir, &["masked", "2", "2", "2", "1111", "1111", "1111"]),
        mm
    );
    assert_eq!(generate_file(&dir, &["raw", "input.json"]), mm);
    let mut ref_t = TensorF2::zero([2, 2, 1]);
    ref_t.add([1, 1, 1]);
    ref_t.add([2, 2, 1]);
    assert_eq!(
        generate_file(&dir, &["masked", "2", "2", "2", "1100", "1010", "1000"]),
        ref_t
    );
    for (name, t) in [
        ("us", generate::us(3)),
        ("uu", generate::uu(3)),
        ("ss", generate::ss(3)),
    ] {
        let t = t.unwrap();
        assert_eq!(t, generate_file(&dir, &[name, "3"]));
        assert_eq!(t.dims, [6, 6, if name == "uu" { 6 } else { 9 }]);
        assert_eq!(t.bits[0], 1);
    }
    assert!(generate::masked_mm(2, 2, 3, &[true], &[], &[]).is_err());
    let mut doc = serde_json::to_value(&mm).unwrap();
    assert_eq!(doc["field"], "f2");
    for name in ["fp:3", "fq:2:5"] {
        let f: FieldSpec = name.parse().unwrap();
        doc["field"] = serde_json::to_value(f).unwrap();
        assert!(serde_json::from_value::<TensorF2>(doc.clone()).is_err());
        let out = Command::new(env!("CARGO_BIN_EXE_sudriter"))
            .current_dir(&dir)
            .args(["generate", "mm", "2", "2", "2", "--field", name])
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("unsupported field"));
    }
    doc.as_object_mut().unwrap().remove("field");
    assert!(serde_json::from_value::<TensorF2>(doc).is_err());
}
