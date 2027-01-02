use std::time::{Duration, Instant};
use sudriter_cert::{Step, checkpoint_steps, encode, pencil_dual::Cut, verify_bytes};
use sudriter_core::{
    rules::{pencil_dual::PencilDual, probe_root_lower},
    *,
};

fn run_pencil_dual(t: &TensorF2, cap: usize) -> (RuleOutcome, Duration) {
    let b = Budget::new(500_000, Duration::from_secs(5));
    let mut node = NodeState::new(t.clone(), cap);
    let started = Instant::now();
    let outcome = dispatch(&PencilDual, &mut node, EventMask::ROOT, &b);
    (outcome, started.elapsed())
}

fn planted_rank_tensor(dims: [usize; 3], rank_r: usize, seed: u64) -> TensorF2 {
    let mut state = seed ^ 0x9e37_79b9_7f4a_7c15;
    let mut next_u32 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as u32
    };
    let mut t = TensorF2::zero(dims);
    for _ in 0..rank_r {
        let x = (next_u32() % ((1u32 << dims[0]) - 1)) + 1;
        let y = (next_u32() % ((1u32 << dims[1]) - 1)) + 1;
        let z = (next_u32() % ((1u32 << dims[2]) - 1)) + 1;
        t.add([x, y, z]);
    }
    t
}

#[test]
fn mm_2x2xn_closes_tight_and_verifies_zero_trust() {
    for (p, unsat_cap, sat_cap) in [(3, 10, 11), (4, 13, 14), (5, 17, 18), (6, 20, 21), (7, 24, 25)] {
        let t = generate::mm(2, 2, p).unwrap();
        let (out, elapsed) = run_pencil_dual(&t, unsat_cap);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM 2x2x{p} cap={unsat_cap} must close by PencilDual");
        };
        assert_eq!(step.name(), "PencilDual");
        let Step::PencilDual(axis, ref w) = step else {
            panic!("expected Step::PencilDual");
        };
        assert_eq!(axis, 0);
        let raw = checkpoint_steps(&step).unwrap();
        assert_eq!(raw[0], 35);
        let (bytes, _) = encode(&t, unsat_cap, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        assert_eq!(decoded, step);
        eprintln!(
            "MM 2x2x{p} cap={unsat_cap}: UNSAT via PencilDual ({} cuts, {} B zstd) in {:?}",
            w.cuts.len(),
            bytes.len(),
            elapsed
        );

        // Must reject certificate at exact rank.
        assert!(verify_bytes(&t, sat_cap, &bytes).is_err());
        assert!(sudriter_cert::verify(&t, sat_cap, &step).is_err());

        // Rule itself must leave exact rank Open.
        let (sat_out, _) = run_pencil_dual(&t, sat_cap);
        assert!(
            matches!(sat_out, RuleOutcome::Open),
            "FALSE UNSAT on MM 2x2x{p} at cap={sat_cap}"
        );
    }
}

#[test]
fn mm_2x2x5_tampered_certificate_rejected() {
    let t = generate::mm(2, 2, 5).unwrap();
    let (RuleOutcome::Excluded(step), _) = run_pencil_dual(&t, 17) else {
        panic!("expected PencilDual exclusion");
    };
    let Step::PencilDual(axis, w) = step else {
        panic!("expected Step::PencilDual");
    };

    // 1. Flip weight to 0 in wire payload (via re-encoded frame).
    let (bytes, _) = encode(&t, 17, &Step::PencilDual(axis, w.clone())).unwrap();
    let mut flipped = bytes.clone();
    flipped[10] ^= 1;
    assert!(verify_bytes(&t, 17, &flipped).is_err());

    // 2. Corrupt first pencil anchor matrix L so L M0 R != I_n.
    if let Some(pos) = w.cuts.iter().position(|c| matches!(c.cut, Cut::Pencil { .. })) {
        let mut bad = w.clone();
        if let Cut::Pencil { l, .. } = &mut bad.cuts[pos].cut {
            l[0] ^= l[1];
        }
        let (bad_bytes, _) = encode(&t, 17, &Step::PencilDual(axis, bad)).unwrap();
        assert!(verify_bytes(&t, 17, &bad_bytes).is_err());
    } else {
        panic!("expected at least one Pencil cut on MM 2x2x5");
    }

    // 3. Drop one cut to break the inequality sum w_j D_j > r * peak.
    let mut dropped = w.clone();
    dropped.cuts.pop();
    let (dropped_bytes, _) = encode(&t, 17, &Step::PencilDual(axis, dropped)).unwrap();
    assert!(verify_bytes(&t, 17, &dropped_bytes).is_err());

    // 4. Wrong axis.
    let bad_axis = Step::PencilDual((axis + 1) % 3, w);
    assert!(sudriter_cert::verify(&t, 17, &bad_axis).is_err());
}

#[test]
fn planted_rank_random_tensors_have_zero_false_unsat() {
    let shapes = [
        [4, 6, 6],
        [4, 8, 8],
        [4, 10, 10],
        [5, 8, 8],
        [4, 8, 6],
    ];
    let ranks = [8usize, 10, 12, 14, 16, 18];
    let b = Budget::new(500_000, Duration::from_secs(10));
    let mut certified = 0usize;
    let mut tight = 0usize;
    for idx in 0..100 {
        let dims = shapes[idx % shapes.len()];
        let r_plant = ranks[idx % ranks.len()];
        let t = planted_rank_tensor(dims, r_plant, 1000 + idx as u64);
        if let Some((lb, axis, w)) = rules::pencil_dual::lower_bound_until(&t, None, &b) {
            assert!(
                lb <= r_plant,
                "FALSE UNSAT on planted idx={idx} dims={dims:?} r={r_plant}: proved lb={lb}"
            );
            let step = Step::PencilDual(axis, w);
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
            certified += 1;
            if lb == r_plant {
                tight += 1;
            }
        }
    }
    eprintln!("100 planted-rank tensors: certified={certified}, tight={tight}, false_unsat=0");
    assert!(certified > 0);
}

#[test]
fn probe_root_lower_reports_mm225_exact_and_mm235_fast() {
    let b = Budget::new(500_000, Duration::from_secs(5));
    for (p, high, min_lb) in [(5, 19, 18)] {
        let t = generate::mm(2, 2, p).unwrap();
        let low = *t.ranks().iter().max().unwrap();
        let started = Instant::now();
        let (lb, step) = probe_root_lower(&t, low, high, &b).unwrap();
        eprintln!(
            "MM 2x2x{p} probe_root_lower: lb={lb} via {} in {:?}",
            step.name(),
            started.elapsed()
        );
        assert!(lb >= min_lb);
        let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
    }

    let t = generate::mm(2, 3, 5).unwrap();
    let low = *t.ranks().iter().max().unwrap();
    let started = Instant::now();
    let (lb, step) = probe_root_lower(&t, low, 29, &b).unwrap();
    eprintln!(
        "MM 2x3x5 probe_root_lower: lb={lb} via {} in {:?}",
        step.name(),
        started.elapsed()
    );
    assert!(lb >= 22);
    let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
    verify_bytes(&t, lb - 1, &bytes).unwrap();

    // Direct PencilDual timing on MM 2x3x5 axis 0 (dim 6).
    let started = Instant::now();
    let (pd_lb, pd_axis, pd_w) =
        rules::pencil_dual::lower_bound_until(&t, None, &b).expect("expected MM 2x3x5 PencilDual");
    eprintln!(
        "MM 2x3x5 direct PencilDual: lb={pd_lb} axis={pd_axis} ({} cuts) in {:?}",
        pd_w.cuts.len(),
        started.elapsed()
    );
    assert!(pd_lb >= 20 && pd_lb <= 25);
}
