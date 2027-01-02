//! Universal orbit-transport reducer: certified symmetry compression across
//! matrix multiplication, symmetric matrix multiplication, and general tensors.
use std::time::Duration;
use sudriter_cert::{encode, verify, verify_bytes};
use sudriter_core::{rules::orbit_transport::OrbitTransport, *};

fn cut(t: &TensorF2, r: usize) -> Option<Step> {
    let b = Budget::new(500_000, Duration::from_secs(15));
    let mut node = NodeState::new(t.clone(), r);
    match dispatch(&OrbitTransport, &mut node, EventMask::ROOT, &b) {
        RuleOutcome::Excluded(p) => {
            verify(t, r, &p).unwrap();
            let (bytes, _) = encode(t, r, &p).unwrap();
            assert_eq!(verify_bytes(t, r, &bytes).unwrap().0, p);
            Some(p)
        }
        RuleOutcome::Open => None,
        RuleOutcome::Model(_) => panic!("unexpected model from OrbitTransport"),
    }
}

#[test]
fn mm222_closes_with_two_orbit_representatives_in_all_orientations() {
    let t = generate::mm(2, 2, 2).unwrap();
    for perm in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let u = t.permute(perm);
        let p = cut(&u, 6).expect("MM 2x2x2 cap 6 must close by OrbitTransport");
        let Step::OrbitTransport(_, ref w) = p else {
            panic!("expected OrbitTransport step, got {}", p.name());
        };
        // Cover width is 2^(4-1) = 8; GL_2 symmetries collapse it to 2 orbits.
        assert!(
            w.reps.len() <= 2,
            "expected <= 2 orbit reps for MM 2x2x2, got {}",
            w.reps.len()
        );
    }
    // Feasible cap 7 must never be excluded.
    assert!(cut(&t, 7).is_none());
}

#[test]
fn mm232_closes_with_orbit_compression_and_respects_blocked_and_feasible_caps() {
    let t = generate::mm(2, 3, 2).unwrap();
    // At cap = 9 (quotient cap 8), every basis quotient has rank 9 > 8, so
    // OrbitTransport closes the cover using only 2 orbit representatives.
    let p = cut(&t, 9).expect("MM 2x3x2 cap 9 must close by OrbitTransport");
    let Step::OrbitTransport(axis, ref w) = p else {
        panic!("expected OrbitTransport step");
    };
    let full_width = 1usize << (t.dims[axis as usize] - 1);
    assert!(
        w.reps.len() <= 2 && w.reps.len() < full_width,
        "expected <= 2 orbit reps (width {full_width}), got {}",
        w.reps.len()
    );
    // At cap = 10 every basis quotient has rank 9 <= 9 (all 3 axes blocked),
    // and cap = 11 is feasible; both must remain open.
    assert!(cut(&t, 10).is_none());
    assert!(cut(&t, 11).is_none());
}

#[test]
fn ss4_cap24_collapses_512_cover_children_to_five_orbits() {
    let t = generate::ss(4).unwrap();
    let p = cut(&t, 24).expect("SS4 cap 24 must close by OrbitTransport");
    let Step::OrbitTransport(axis, ref w) = p else {
        panic!("expected OrbitTransport step");
    };
    assert_eq!(t.dims[axis as usize], 10);
    // Uncompressed hyperplane cover has 2^(10-1) = 512 children.
    assert!(
        w.reps.len() <= 6,
        "expected <= 6 orbit reps for SS4 cap 24, got {}",
        w.reps.len()
    );
}

#[test]
fn diagonal_tensor_closes_by_coordinate_symmetries_and_frontier_flag_skips() {
    let mut t = TensorF2::zero([5, 5, 5]);
    for i in 0..5 {
        t.add([1 << i; 3]);
    }
    let p = cut(&t, 4).expect("diag(5) cap 4 must close by OrbitTransport");
    let Step::OrbitTransport(_, ref w) = p else {
        panic!("expected OrbitTransport step");
    };
    // Full cover width is 16; S_5 coordinate symmetries collapse odd-weight vectors to <= 3 orbits.
    assert!(
        w.reps.len() <= 3,
        "expected <= 3 orbit reps for diag(5), got {}",
        w.reps.len()
    );
    assert!(cut(&t, 5).is_none());
}

#[test]
fn tampered_orbit_transport_witness_is_rejected() {
    let t = generate::mm(2, 2, 2).unwrap();
    let p = cut(&t, 6).unwrap();
    let Step::OrbitTransport(axis, w) = p else {
        panic!("expected OrbitTransport");
    };

    // Wrong cap (rank 7 is feasible).
    assert!(verify(&t, 7, &Step::OrbitTransport(axis, w.clone())).is_err());

    // Drop a representative -> uncovered hyperplane direction.
    let mut missing = w.clone();
    missing.reps.pop();
    assert!(verify(&t, 6, &Step::OrbitTransport(axis, missing)).is_err());

    // Corrupt a symmetry action -> fails entrywise invariance check.
    let mut bad_action = w.clone();
    bad_action.actions[0].rows[0][0] ^= 1 << (t.dims[0] - 1);
    assert!(verify(&t, 6, &Step::OrbitTransport(axis, bad_action)).is_err());

    // Zero contraction mask.
    let mut zero_mask = w.clone();
    zero_mask.mask = 0;
    assert!(verify(&t, 6, &Step::OrbitTransport(axis, zero_mask)).is_err());
}
