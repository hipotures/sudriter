use std::time::{Duration, Instant};
use sudriter_cert::{Step, encode, simultaneous_lifts, verify_bytes};
use sudriter_core::{
    Budget, EventMask, NodeState, RuleOutcome, TensorF2, dispatch, generate,
    rules::{
        probe_root_lower,
        simultaneous_lifts::{SimultaneousLifts, probe_lower},
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&SimultaneousLifts, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

fn planted_tensor(dims: [usize; 3], r_plant: usize, idx: usize, seed: u64) -> TensorF2 {
    let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut terms = Vec::with_capacity(r_plant);
    for _ in 0..r_plant {
        let mut term = [0u32; 3];
        for (i, slot) in term.iter_mut().enumerate() {
            let max = (1u64 << dims[i]) - 1;
            *slot = ((next() % max) + 1) as u32;
        }
        terms.push(term);
    }
    // Include repeated, zero, and coordinate-restricted cases.
    if idx % 7 == 0 && r_plant >= 2 {
        terms[r_plant - 1] = terms[0];
    }
    if idx % 11 == 0 && r_plant >= 1 {
        terms[r_plant - 1][0] = 0;
    }
    if idx % 5 == 1 && dims[0] >= 2 {
        let mask = (1u32 << (dims[0] - 1)) - 1;
        for term in &mut terms {
            term[0] &= mask;
        }
    }
    let mut t = TensorF2::zero(dims);
    for term in terms {
        if term.iter().all(|&x| x != 0) {
            t.add(term);
        }
    }
    t
}

#[test]
fn benchmark_unsat_and_sat_boundaries() {
    let cases = [
        ("MM 2x3x4", generate::mm(2, 3, 4).unwrap(), 19usize, Some(20usize)),
        ("MM 2x3x5", generate::mm(2, 3, 5).unwrap(), 24, Some(25)),
        ("MM 2x3x5", generate::mm(2, 3, 5).unwrap(), 23, None),
        ("MM 3x3x3", generate::mm(3, 3, 3).unwrap(), 18, Some(19)),
    ];

    for (name, t, unsat_cap, sat_cap) in cases {
        let (out, dt) = run_rule(&t, unsat_cap, 10);
        let RuleOutcome::Excluded(step) = out else {
            panic!("{name} cap={unsat_cap} must close via SimultaneousLifts");
        };
        assert_eq!(step.name(), "SimultaneousLifts");
        let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
        let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        eprintln!(
            "{name} cap={unsat_cap}: UNSAT via SimultaneousLifts ({raw_len} B raw, {} B zstd) in {:?}",
            bytes.len(),
            dt
        );
        if let Some(open_cap) = sat_cap {
            assert!(verify_bytes(&t, open_cap, &bytes).is_err());
            let (open_out, open_dt) = run_rule(&t, open_cap, 5);
            assert!(
                matches!(open_out, RuleOutcome::Open),
                "{name} cap={open_cap} must stay Open"
            );
            eprintln!("{name} cap={open_cap}: Open in {:?}", open_dt);
        }
    }

    // Measure MM 2x3x6 (single-lift Rule A achieves 18 + 6 + 5 = 29: h=5, p=3, q=5).
    let m236 = generate::mm(2, 3, 6).unwrap();
    let (out, dt) = run_rule(&m236, 28, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x6 cap=28 must close via SimultaneousLifts");
    };
    assert_eq!(step.name(), "SimultaneousLifts");
    let (bytes, raw_len) = encode(&m236, 28, &step).unwrap();
    let (decoded, _) = verify_bytes(&m236, 28, &bytes).unwrap();
    assert_eq!(decoded, step);
    eprintln!(
        "MM 2x3x6 cap=28: UNSAT via SimultaneousLifts ({raw_len} B raw, {} B zstd) in {:?}",
        bytes.len(),
        dt
    );
    assert!(verify_bytes(&m236, 29, &bytes).is_err());
    let (out29, dt29) = run_rule(&m236, 29, 5);
    assert!(matches!(out29, RuleOutcome::Open));
    eprintln!("MM 2x3x6 cap=29: Open in {:?}", dt29);
}

#[test]
fn probe_root_lower_certifies_mm234_and_mm235_exact() {
    for (p, min_lb) in [(4usize, 20usize), (5, 25), (6, 29)] {
        let t = generate::mm(2, 3, p).unwrap();
        let low = *t.ranks().iter().max().unwrap();
        let b = Budget::new(500_000, Duration::from_secs(10));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, low, min_lb - 1, &b).expect("expected certified root lower bound");
        let dt = start.elapsed();
        assert!(
            lb >= min_lb,
            "MM 2x3x{p}: expected lower >= {min_lb}, got {lb} via {}",
            step.name()
        );
        let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
        eprintln!(
            "MM 2x3x{p} probe_root_lower: >= {lb} via {} in {:?}",
            step.name(),
            dt
        );
    }

    // Also verify MM 3x3x3 hits 19 via direct probe_lower.
    let m333 = generate::mm(3, 3, 3).unwrap();
    let b = Budget::new(500_000, Duration::from_secs(10));
    let start = Instant::now();
    let (lb, step) = probe_lower(&m333, 9, &b).expect("expected MM 3x3x3 lower bound");
    let dt = start.elapsed();
    assert_eq!(lb, 19);
    verify_bytes(&m333, 18, &encode(&m333, 18, &step).unwrap().0).unwrap();
    eprintln!("MM 3x3x3 probe_lower: >= {lb} via {} in {:?}", step.name(), dt);
}

#[test]
fn adversarial_tampered_witnesses_are_rejected() {
    // MM 2x3x5 cap=24 specifically requires separation = true to close.
    let t = generate::mm(2, 3, 5).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 24, 10).0 else {
        panic!("MM 2x3x5 cap=24 must close");
    };
    let (bytes, _) = encode(&t, 24, &step).unwrap();
    verify_bytes(&t, 24, &bytes).unwrap();

    // Validly rebound wrong cap.
    let (rebound, _) = encode(&t, 25, &step).unwrap();
    assert!(verify_bytes(&t, 25, &rebound).is_err());
    assert!(verify_bytes(&t, 24, &rebound).is_err());

    // Corrupted transport bytes & truncation.
    assert!(verify_bytes(&t, 24, &bytes[..bytes.len() - 1]).is_err());
    let mut bad_frame = bytes.clone();
    bad_frame[bytes.len() / 2] ^= 0x55;
    assert!(verify_bytes(&t, 24, &bad_frame).is_err());

    let Step::SimultaneousLifts(w) = step else {
        panic!("expected Step::SimultaneousLifts");
    };
    assert!(w.separate, "MM 2x3x5 cap=24 should require separation");

    // Flipping separate to false makes cap=24 feasible (p=2, q=4, h=4).
    let mut no_sep = w.clone();
    no_sep.separate = false;
    let (z, _) = encode(&t, 24, &Step::SimultaneousLifts(no_sep)).unwrap();
    assert!(verify_bytes(&t, 24, &z).is_err());

    // Repeated axis in perm.
    let mut bad_perm = w.clone();
    bad_perm.perm = [1, 1, 0];
    assert!(bad_perm.pack().is_err());
    assert!(sudriter_cert::verify(&t, 24, &Step::SimultaneousLifts(bad_perm)).is_err());

    // Zeroed normalization coordinate in L.
    let mut bad_l = w.clone();
    bad_l.masks[0][0] = 0;
    let (z, _) = encode(&t, 24, &Step::SimultaneousLifts(bad_l)).unwrap();
    assert!(verify_bytes(&t, 24, &z).is_err());

    // Dependent Y basis.
    let mut bad_y = w.clone();
    bad_y.y[0] = bad_y.y[1].clone();
    let (z, _) = encode(&t, 24, &Step::SimultaneousLifts(bad_y)).unwrap();
    assert!(verify_bytes(&t, 24, &z).is_err());

    // Broken lift map X_j.
    let mut bad_x = w.clone();
    bad_x.lifts[0].x[0][0] ^= 1;
    let (z, _) = encode(&t, 24, &Step::SimultaneousLifts(bad_x)).unwrap();
    assert!(verify_bytes(&t, 24, &z).is_err());

    // Dropped lift breaks the rank bound at cap=24.
    let mut no_lift = w.clone();
    no_lift.lifts.clear();
    let (z, _) = encode(&t, 24, &Step::SimultaneousLifts(no_lift)).unwrap();
    assert!(verify_bytes(&t, 24, &z).is_err());

    // Reducible modulus.
    let mut bad_poly = w;
    bad_poly.poly = (1 << 6) | (1 << 2) | 1;
    assert!(!simultaneous_lifts::is_irreducible_poly(6, bad_poly.poly));
    assert!(bad_poly.pack().is_err());
    assert!(sudriter_cert::verify(&t, 24, &Step::SimultaneousLifts(bad_poly)).is_err());
}

#[test]
fn planted_rank_random_tensors_have_zero_false_unsat() {
    let mut tested = 0usize;
    let mut positive_bounds = 0usize;
    let b = Budget::new(500_000, Duration::from_secs(2));
    for idx in 0..64usize {
        let mut s = 0xA57A_0101u64.wrapping_add((idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let dims = [
            2 + (next() % 5) as usize,
            2 + (next() % 5) as usize,
            2 + (next() % 5) as usize,
        ];
        let r_plant = 1 + (next() % 11) as usize;
        let t = planted_tensor(dims, r_plant, idx, 0x2776_2362_8900 ^ (idx as u64));
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            positive_bounds += 1;
            assert!(
                lb <= r_plant,
                "FALSE UNSAT on planted tensor #{idx} {dims:?} r_plant={r_plant}: certified lb={lb}"
            );
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }
    // Also check a batch of 4x7x2 tensors with 8..=15 planted terms (where A fires often).
    for idx in 0..24usize {
        let dims = [4, 7, 2];
        let r_plant = 8 + (idx % 8);
        let t = planted_tensor(dims, r_plant, idx + 100, 0x3109_5800 ^ (idx as u64));
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            positive_bounds += 1;
            assert!(
                lb <= r_plant,
                "FALSE UNSAT on planted 4x7x2 #{idx} r_plant={r_plant}: certified lb={lb}"
            );
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }
    eprintln!(
        "Planted-rank random tensors tested: {tested}, positive bounds: {positive_bounds}, false UNSAT: 0"
    );
}
