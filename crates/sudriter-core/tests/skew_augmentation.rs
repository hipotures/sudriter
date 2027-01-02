//! End-to-end tests for universal `SkewAugmentation` (SDT v2 opcode 40).
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2, encode,
    output_transfer::PERMS,
    simultaneous_lifts::{first_irreducible_poly, is_irreducible_poly},
    skew_augmentation::{Witness, check_contradiction, lower_bound_from_stats},
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, dispatch, generate,
    rules::{
        probe_root_lower,
        skew_augmentation::{SkewAugmentation, probe_lower},
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&SkewAugmentation, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, hi: usize) -> usize {
        (self.next_u64() as usize) % hi
    }

    fn shuffle(&mut self, xs: &mut [usize]) {
        for i in (1..xs.len()).rev() {
            let j = self.range(i + 1);
            xs.swap(i, j);
        }
    }
}

fn permute_coords(t: &TensorF2, rng: &mut Rng) -> TensorF2 {
    let mut maps: [Vec<u32>; 3] = Default::default();
    for (axis, &dim) in t.dims.iter().enumerate() {
        let mut perm: Vec<usize> = (0..dim).collect();
        rng.shuffle(&mut perm);
        maps[axis] = perm.into_iter().map(|i| 1u32 << i).collect();
    }
    t.map(0, &maps[0]).map(1, &maps[1]).map(2, &maps[2])
}

#[test]
fn mm236_exact_30_and_open_at_30() {
    let t = generate::mm(2, 3, 6).unwrap();
    let (out, elapsed) = run_rule(&t, 29, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x6 cap=29 must close via SkewAugmentation");
    };
    assert_eq!(step.name(), "SkewAugmentation");
    let (bytes, raw_len) = encode(&t, 29, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 29, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::SkewAugmentation(w) = &decoded else {
        panic!("expected Step::SkewAugmentation");
    };
    assert_eq!(w.k, 2);
    assert_eq!(w.y.len(), 6);
    eprintln!(
        "MM 2x3x6 cap=29: UNSAT via SkewAugmentation (k={}, m={}, deg={}, {raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        w.k,
        w.y.len(),
        w.degree,
        bytes.len()
    );

    assert!(verify_bytes(&t, 30, &bytes).is_err());
    let (open, open_dt) = run_rule(&t, 30, 5);
    assert!(matches!(open, RuleOutcome::Open));
    eprintln!("MM 2x3x6 cap=30: Open in {open_dt:?}");
}

#[test]
fn mm244_ge_25_and_open_at_25_26() {
    let t = generate::mm(2, 4, 4).unwrap();
    let (out, elapsed) = run_rule(&t, 24, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x4x4 cap=24 must close via SkewAugmentation");
    };
    assert_eq!(step.name(), "SkewAugmentation");
    let (bytes, raw_len) = encode(&t, 24, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 24, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::SkewAugmentation(w) = &decoded else {
        panic!("expected Step::SkewAugmentation");
    };
    assert_eq!(w.k, 3);
    assert_eq!(w.y.len(), 4);
    eprintln!(
        "MM 2x4x4 cap=24: UNSAT via SkewAugmentation (k={}, m={}, deg={}, {raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        w.k,
        w.y.len(),
        w.degree,
        bytes.len()
    );

    for open_cap in [25usize, 26] {
        assert!(verify_bytes(&t, open_cap, &bytes).is_err());
        let (open, open_dt) = run_rule(&t, open_cap, 5);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM 2x4x4 cap={open_cap} must stay Open"
        );
        eprintln!("MM 2x4x4 cap={open_cap}: Open in {open_dt:?}");
    }
}

#[test]
fn mm235_and_mm234_sanity_and_open_boundaries() {
    for (p, unsat_cap, open_cap) in [(4usize, 19usize, 20usize), (5, 24, 25)] {
        let t = generate::mm(2, 3, p).unwrap();
        let (out, elapsed) = run_rule(&t, unsat_cap, 10);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM 2x3x{p} cap={unsat_cap} must close via SkewAugmentation");
        };
        assert_eq!(step.name(), "SkewAugmentation");
        let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
        let vstart = Instant::now();
        let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        let velapsed = vstart.elapsed();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        eprintln!(
            "MM 2x3x{p} cap={unsat_cap}: UNSAT via SkewAugmentation ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
            bytes.len()
        );
        assert!(verify_bytes(&t, open_cap, &bytes).is_err());
        let (open, _) = run_rule(&t, open_cap, 5);
        assert!(matches!(open, RuleOutcome::Open));
    }

    // MM 3x3x3 achieves LB = 18 via SkewAugmentation (k=2, m=6, d=9, g=6).
    let m333 = generate::mm(3, 3, 3).unwrap();
    let (out, elapsed) = run_rule(&m333, 17, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 3x3x3 cap=17 must close via SkewAugmentation");
    };
    let (bytes, raw_len) = encode(&m333, 17, &step).unwrap();
    verify_bytes(&m333, 17, &bytes).unwrap();
    eprintln!(
        "MM 3x3x3 cap=17: UNSAT via SkewAugmentation ({raw_len} B raw, {} B zstd) in {elapsed:?}",
        bytes.len()
    );
    let (open18, _) = run_rule(&m333, 18, 5);
    assert!(matches!(open18, RuleOutcome::Open));
}

#[test]
fn basis_and_axis_permuted_mm236_and_mm244_close() {
    let mut rng = Rng(0x5CEB_A060_2027_0102);
    for (name, base, unsat_cap, open_cap) in [
        ("MM 2x3x6", generate::mm(2, 3, 6).unwrap(), 29usize, 30usize),
        ("MM 2x4x4", generate::mm(2, 4, 4).unwrap(), 24, 25),
    ] {
        for (idx, ap) in PERMS.into_iter().enumerate() {
            let t = permute_coords(&base.permute(ap.map(usize::from)), &mut rng);
            let (out, elapsed) = run_rule(&t, unsat_cap, 10);
            let RuleOutcome::Excluded(step) = out else {
                panic!("{name} perm#{idx} {ap:?} cap={unsat_cap} must close via SkewAugmentation");
            };
            assert_eq!(step.name(), "SkewAugmentation");
            let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
            verify_bytes(&t, unsat_cap, &bytes).unwrap();
            assert!(verify_bytes(&t, open_cap, &bytes).is_err());
            eprintln!(
                "{name} perm#{idx} {ap:?} cap={unsat_cap}: UNSAT ({raw_len} B raw, {} B zstd) in {elapsed:?}",
                bytes.len()
            );
        }
    }
}

#[test]
fn probe_root_lower_and_frontier_skip() {
    for (name, t, min_lb) in [
        ("MM 2x3x6", generate::mm(2, 3, 6).unwrap(), 30usize),
        ("MM 2x4x4", generate::mm(2, 4, 4).unwrap(), 25),
    ] {
        let low = *t.ranks().iter().max().unwrap();
        let b = Budget::new(500_000, Duration::from_secs(10));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, low, min_lb - 1, &b).expect("expected certified root lower bound");
        let dt = start.elapsed();
        assert_eq!(lb, min_lb, "{name} expected exact bound {min_lb}");
        assert_eq!(step.name(), "SkewAugmentation");
        let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
        eprintln!("{name} probe_root_lower: >= {lb} via {} in {dt:?}", step.name());

        // Non-ROOT/non-CAP events must skip SkewAugmentation (frontier skip is covered in unit test).
        let node = NodeState::new(t, min_lb - 1);
        let fb = Budget::new(500_000, Duration::from_secs(10));
        assert_eq!(
            SkewAugmentation.probe(&node, EventMask::GRID),
            Applicability::Skip
        );
        assert_eq!(
            SkewAugmentation.probe(&node, EventMask::MODEL),
            Applicability::Skip
        );
        assert_eq!(
            SkewAugmentation.probe(&node, EventMask::EXCLUSION_ADDED),
            Applicability::Skip
        );
        assert_eq!(
            SkewAugmentation.probe_with_budget(&node, EventMask::ROOT, &fb),
            Applicability::Run
        );
    }
}

#[test]
fn random_planted_rank_tensors_have_zero_false_unsat() {
    let mut rng = Rng(0xA57A_4040_5EED_0001);
    let b = Budget::new(500_000, Duration::from_secs(2));
    let mut tested = 0usize;
    let mut bounds = 0usize;

    for idx in 0..80usize {
        let dims = if idx < 64 {
            [
                2 + rng.range(5),
                2 + rng.range(5),
                2 + rng.range(5),
            ]
        } else {
            // Larger shapes covering 6x6x6..8x8x12 where grids may appear.
            [
                6 + rng.range(3),
                6 + rng.range(3),
                6 + rng.range(7),
            ]
        };
        let r_plant = if idx < 64 {
            1 + rng.range(11)
        } else {
            6 + rng.range(14)
        };
        let mut terms = Vec::with_capacity(r_plant);
        for _ in 0..r_plant {
            terms.push([
                (1 + rng.range((1usize << dims[0]) - 1)) as u32,
                (1 + rng.range((1usize << dims[1]) - 1)) as u32,
                (1 + rng.range((1usize << dims[2]) - 1)) as u32,
            ]);
        }
        if idx % 7 == 0 && r_plant >= 2 {
            terms[r_plant - 1] = terms[0];
        }
        if idx % 11 == 0 && r_plant >= 1 {
            terms[r_plant - 1][0] = 0;
        }
        let mut t = TensorF2::zero(dims);
        for term in terms {
            if term.iter().all(|&x| x != 0) {
                t.add(term);
            }
        }
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            bounds += 1;
            assert!(
                lb <= r_plant,
                "FALSE UNSAT on planted #{idx} {dims:?} r_plant={r_plant}: lb={lb}"
            );
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }
    assert!(tested >= 64);
    eprintln!("planted-rank check: {tested} tensors tested, {bounds} certified lower bounds, 0 false UNSAT");
}

#[test]
fn feasibility_edge_cases_and_overflow_safety() {
    // MM 2x3x6: d=18, m=6, k=2, g=12 -> LB 30.
    assert_eq!(lower_bound_from_stats(18, 6, 2, 12).unwrap(), 30);
    assert!(check_contradiction(18, 6, 2, 12, 29).is_ok());
    assert!(check_contradiction(18, 6, 2, 12, 30).is_err());

    // MM 2x4x4: d=16, m=4, k=3, g=12 -> LB 25.
    assert_eq!(lower_bound_from_stats(16, 4, 3, 12).unwrap(), 25);
    assert!(check_contradiction(16, 4, 3, 12, 24).is_ok());
    assert!(check_contradiction(16, 4, 3, 12, 25).is_err());

    // Case where h > k * m is required (d=12, m=2, k=2, g=12 -> h=5, q=4, p=2 => LB 19, while h <= 4 has none).
    assert_eq!(lower_bound_from_stats(12, 2, 2, 12).unwrap(), 19);
    assert!(check_contradiction(12, 2, 2, 12, 18).is_ok());
    assert!(check_contradiction(12, 2, 2, 12, 19).is_err());

    // Invalid k and m < k rejected.
    assert!(check_contradiction(10, 4, 1, 5, 10).is_err());
    assert!(check_contradiction(10, 4, 4, 5, 10).is_err());
    assert!(check_contradiction(10, 2, 3, 5, 10).is_err());

    // Degree 16 irreducible polynomial check.
    let p16 = first_irreducible_poly(16).unwrap();
    assert!(is_irreducible_poly(16, p16));
}

#[test]
fn adversarial_tampered_witnesses_are_rejected() {
    let t = generate::mm(2, 3, 6).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 29, 10).0 else {
        panic!("MM 2x3x6 cap=29 must close");
    };
    let (bytes, _) = encode(&t, 29, &step).unwrap();
    verify_bytes(&t, 29, &bytes).unwrap();

    // cap+1 replay (raw and validly re-bound).
    assert!(verify_bytes(&t, 30, &bytes).is_err());
    let (rebound, _) = encode(&t, 30, &step).unwrap();
    assert!(verify_bytes(&t, 30, &rebound).is_err());
    assert!(verify_bytes(&t, 29, &rebound).is_err());

    // Truncated and bit-flipped zstd frames.
    assert!(verify_bytes(&t, 29, &bytes[..bytes.len() - 1]).is_err());
    for pos in [0usize, 5, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[pos] ^= 0x40;
        assert!(verify_bytes(&t, 29, &flipped).is_err());
    }

    let Step::SkewAugmentation(w) = step else {
        panic!("expected Step::SkewAugmentation");
    };
    let raw_payload = w.pack().unwrap();
    assert_eq!(*Witness::unpack(w.perm, &raw_payload).unwrap(), *w);

    // Trailing payload byte rejected.
    let mut trailing = raw_payload.clone();
    trailing.push(0);
    assert!(Witness::unpack(w.perm, &trailing).is_err());

    // Truncated payload rejected.
    assert!(Witness::unpack(w.perm, &raw_payload[..raw_payload.len() - 1]).is_err());

    // Out-of-field element rejected.
    let mut bad_elem = raw_payload.clone();
    let off = 8; // start of masks[0][0] (u16 LE)
    let oob = 1u16 << w.degree;
    bad_elem[off..off + 2].copy_from_slice(&oob.to_le_bytes());
    assert!(Witness::unpack(w.perm, &bad_elem).is_err());

    // Bad permutation index / repeated axis.
    let mut bad_perm = w.clone();
    bad_perm.perm = [0, 0, 2];
    assert!(bad_perm.pack().is_err());
    assert!(verify(&t, 29, &Step::SkewAugmentation(bad_perm)).is_err());
    assert!(sudriter_cert::output_transfer::perm_from_index(6).is_err());

    // Reducible polynomial (x^6 + x^2 + 1 = (x^3 + x + 1)^2).
    let mut bad_poly = w.clone();
    bad_poly.poly = (1 << 6) | (1 << 2) | 1;
    assert!(!is_irreducible_poly(6, bad_poly.poly));
    assert!(bad_poly.pack().is_err());
    assert!(verify(&t, 29, &Step::SkewAugmentation(bad_poly)).is_err());

    // k = 1 and k = 4 rejected.
    let mut bad_k1 = w.clone();
    bad_k1.k = 1;
    bad_k1.masks.truncate(2);
    assert!(bad_k1.pack().is_err());
    assert!(verify(&t, 29, &Step::SkewAugmentation(bad_k1)).is_err());

    let mut bad_k4 = w.clone();
    bad_k4.k = 4;
    bad_k4.masks.push(vec![0; 6]);
    bad_k4.masks.push(vec![0; 6]);
    assert!(bad_k4.pack().is_err());
    assert!(verify(&t, 29, &Step::SkewAugmentation(bad_k4)).is_err());

    // m < k rejected (even with k=2, m=1).
    let mut bad_m = w.clone();
    bad_m.y.truncate(1);
    bad_m.x.truncate(1);
    assert!(bad_m.pack().is_err());
    assert!(verify(&t, 29, &Step::SkewAugmentation(bad_m)).is_err());

    // Dependent L (zeroed coordinate).
    let mut bad_l = w.clone();
    bad_l.masks[0][0] = 0;
    let (z, _) = encode(&t, 29, &Step::SkewAugmentation(bad_l)).unwrap();
    assert!(
        verify_bytes(&t, 29, &z)
            .unwrap_err()
            .to_string()
            .contains("not F2-independent")
    );

    // Dependent Y.
    let mut bad_y = w.clone();
    bad_y.y[0] = bad_y.y[1].clone();
    let (z, _) = encode(&t, 29, &Step::SkewAugmentation(bad_y)).unwrap();
    assert!(
        verify_bytes(&t, 29, &z)
            .unwrap_err()
            .to_string()
            .contains("not K-independent")
    );

    // Broken T_{P_1} Y = 0 (perturb P_1[0] so T_{P_1} no longer vanishes on Y).
    let mut bad_p = w.clone();
    bad_p.masks[1][0] ^= 1;
    let (z, _) = encode(&t, 29, &Step::SkewAugmentation(bad_p)).unwrap();
    assert!(
        verify_bytes(&t, 29, &z)
            .unwrap_err()
            .to_string()
            .contains("does not vanish on Y")
    );

    // Broken free_word directly (same Y kernel, P_2 = P_1 so rank drops below 3).
    let mut bad_fw = w.clone();
    bad_fw.masks[2] = bad_fw.masks[1].clone();
    let (z, _) = encode(&t, 29, &Step::SkewAugmentation(bad_fw)).unwrap();
    assert!(
        verify_bytes(&t, 29, &z)
            .unwrap_err()
            .to_string()
            .contains("free_word")
    );

    // Broken T_L X = T_Z Y.
    let mut bad_x = w;
    bad_x.x[0][0] ^= 1;
    let (z, _) = encode(&t, 29, &Step::SkewAugmentation(bad_x)).unwrap();
    assert!(
        verify_bytes(&t, 29, &z)
            .unwrap_err()
            .to_string()
            .contains("T_L X != T_Z Y")
    );

    // Also verify k=3 tampering on MM 2x4x4 (m=2 < k=3).
    let t244 = generate::mm(2, 4, 4).unwrap();
    let RuleOutcome::Excluded(Step::SkewAugmentation(w244)) = run_rule(&t244, 24, 10).0 else {
        panic!("MM 2x4x4 cap=24 must close");
    };
    let mut bad_m244 = w244;
    bad_m244.y.truncate(2);
    bad_m244.x.truncate(2);
    assert!(bad_m244.pack().is_err());
    assert!(verify(&t244, 24, &Step::SkewAugmentation(bad_m244)).is_err());
}
