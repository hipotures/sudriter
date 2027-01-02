use std::time::{Duration, Instant};
use sudriter_cert::{Step, encode, verify_bytes};
use sudriter_core::{
    Budget, EventMask, NodeState, RuleOutcome, TensorF2, dispatch, generate,
    rules::{probe_root_lower, subspace_conflict::SubspaceConflict},
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&SubspaceConflict, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

fn planted_tensor(dims: [usize; 3], r_plant: usize, seed: u64) -> TensorF2 {
    let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut t = TensorF2::zero(dims);
    for _ in 0..r_plant {
        let mut term = [0u32; 3];
        for (i, slot) in term.iter_mut().enumerate() {
            let max = (1u64 << dims[i]) - 1;
            *slot = ((next() % max) + 1) as u32;
        }
        t.add(term);
    }
    t
}

#[test]
fn mm233_mm234_mm235_unsat_and_sat_sanity() {
    // 1. MM 2x3x3: exact rank 15 -> cap=14 UNSAT, cap=15 Open.
    let m233 = generate::mm(2, 3, 3).unwrap();
    let (out, dt) = run_rule(&m233, 14, 30);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x3 cap=14 must close via SubspaceConflict");
    };
    assert_eq!(step.name(), "SubspaceConflict");
    let (bytes, _) = encode(&m233, 14, &step).unwrap();
    let (decoded, _) = verify_bytes(&m233, 14, &bytes).unwrap();
    assert_eq!(decoded, step);
    eprintln!(
        "MM 2x3x3 cap=14: UNSAT via SubspaceConflict ({} cells, {} B zstd) in {:?}",
        step.cells(),
        bytes.len(),
        dt
    );
    assert!(verify_bytes(&m233, 15, &bytes).is_err());
    let (sat_out, sat_dt) = run_rule(&m233, 15, 5);
    assert!(
        matches!(sat_out, RuleOutcome::Open),
        "MM 2x3x3 cap=15 must stay Open"
    );
    eprintln!("MM 2x3x3 cap=15: Open in {:?}", sat_dt);

    // 2. MM 2x3x4: exact rank 20 -> cap=18 UNSAT, cap=20 Open.
    let m234 = generate::mm(2, 3, 4).unwrap();
    let (out, dt) = run_rule(&m234, 18, 30);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x4 cap=18 must close via SubspaceConflict");
    };
    assert_eq!(step.name(), "SubspaceConflict");
    let (bytes, _) = encode(&m234, 18, &step).unwrap();
    let (decoded, _) = verify_bytes(&m234, 18, &bytes).unwrap();
    assert_eq!(decoded, step);
    eprintln!(
        "MM 2x3x4 cap=18: UNSAT via SubspaceConflict ({} cells, {} B zstd) in {:?}",
        step.cells(),
        bytes.len(),
        dt
    );

    // Tampered Step::SubspaceConflict must be rejected by verify_bytes.
    let Step::SubspaceConflict(axis, mut w) = step else {
        panic!("expected Step::SubspaceConflict");
    };
    let mut dropped = w.clone();
    dropped.reps.pop();
    if let Ok((bad_bytes, _)) = encode(&m234, 18, &Step::SubspaceConflict(axis, dropped)) {
        assert!(verify_bytes(&m234, 18, &bad_bytes).is_err());
    }
    if !w.actions.is_empty() {
        w.actions[0].rows[0][0] ^= 1;
        let (bad_bytes, _) = encode(&m234, 18, &Step::SubspaceConflict(axis, w)).unwrap();
        assert!(verify_bytes(&m234, 18, &bad_bytes).is_err());
    }
    let mut raw_tampered = bytes;
    raw_tampered[8] ^= 1;
    assert!(verify_bytes(&m234, 18, &raw_tampered).is_err());

    let (sat_out, sat_dt) = run_rule(&m234, 20, 5);
    assert!(
        matches!(sat_out, RuleOutcome::Open),
        "MM 2x3x4 cap=20 must stay Open"
    );
    eprintln!("MM 2x3x4 cap=20: Open in {:?}", sat_dt);

    // 3. MM 2x3x5: exact rank 25 -> cap=22 UNSAT, cap=25 Open.
    let m235 = generate::mm(2, 3, 5).unwrap();
    let (out, dt) = run_rule(&m235, 22, 30);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x5 cap=22 must close via SubspaceConflict");
    };
    assert_eq!(step.name(), "SubspaceConflict");
    let (bytes, _) = encode(&m235, 22, &step).unwrap();
    let (decoded, _) = verify_bytes(&m235, 22, &bytes).unwrap();
    assert_eq!(decoded, step);
    eprintln!(
        "MM 2x3x5 cap=22: UNSAT via SubspaceConflict ({} cells, {} B zstd) in {:?}",
        step.cells(),
        bytes.len(),
        dt
    );
    let (sat_out, sat_dt) = run_rule(&m235, 25, 5);
    assert!(
        matches!(sat_out, RuleOutcome::Open),
        "MM 2x3x5 cap=25 must stay Open"
    );
    eprintln!("MM 2x3x5 cap=25: Open in {:?}", sat_dt);
}

#[test]
fn probe_root_lower_lifts_mm234_and_mm235() {
    for (p, min_lb) in [(4usize, 19usize), (5, 23)] {
        let t = generate::mm(2, 3, p).unwrap();
        let b = Budget::new(500_000, Duration::from_secs(20));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, 10, min_lb + 1, &b).expect("expected root lower bound");
        let dt = start.elapsed();
        assert!(
            lb >= min_lb,
            "MM 2x3x{p}: expected lower >= {min_lb}, got {lb} ({})",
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

    // Measure MM 2x4x4 timing (informational).
    let m244 = generate::mm(2, 4, 4).unwrap();
    let b = Budget::new(500_000, Duration::from_secs(20));
    let start = Instant::now();
    let res = probe_root_lower(&m244, 16, 30, &b);
    let dt = start.elapsed();
    if let Some((lb, step)) = res {
        verify_bytes(&m244, lb - 1, &encode(&m244, lb - 1, &step).unwrap().0).unwrap();
        eprintln!(
            "MM 2x4x4 probe_root_lower: >= {lb} via {} in {:?}",
            step.name(),
            dt
        );
    } else {
        eprintln!("MM 2x4x4 probe_root_lower: none in {:?}", dt);
    }
}

#[test]
fn planted_rank_random_tensors_have_zero_false_unsat() {
    let shapes = [
        ([4, 6, 6], 6usize),
        ([4, 6, 6], 8),
        ([4, 7, 7], 9),
        ([5, 6, 6], 8),
        ([5, 6, 7], 10),
        ([6, 6, 6], 9),
    ];
    let mut tested = 0usize;
    for (idx, &(dims, r_plant)) in shapes.iter().enumerate() {
        for trial in 0..3 {
            let t = planted_tensor(dims, r_plant, 0xCAFE_BABE + (idx as u64) * 100 + trial);
            let (out, _) = run_rule(&t, r_plant, 2);
            assert!(
                !matches!(out, RuleOutcome::Excluded(_)),
                "FALSE UNSAT on planted tensor {dims:?} r={r_plant} trial={trial}"
            );
            tested += 1;
        }
    }
    eprintln!("Planted-rank random tensors tested: {tested}, false UNSAT: 0");
}
