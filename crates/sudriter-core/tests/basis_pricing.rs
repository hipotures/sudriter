use std::{sync::atomic::Ordering::Relaxed, time::Duration};
use sudriter_cert::{checkpoint_steps, encode, verify_bytes};
use sudriter_core::{rules::basis_pricing::BasisPricing, *};

fn check(t: &TensorF2, r: usize) -> Option<Step> {
    let budget = Budget::new(500_000, Duration::from_secs(30));
    let mut node = NodeState::new(t.clone(), r);
    match dispatch(&BasisPricing, &mut node, EventMask::ROOT, &budget) {
        RuleOutcome::Excluded(p) => {
            assert_eq!(
                budget.stats.wins[RuleId::BasisPricing as usize].load(Relaxed),
                1
            );
            let (mut bytes, _) = encode(t, r, &p).unwrap();
            assert_eq!(verify_bytes(t, r, &bytes).unwrap().0, p);
            assert_eq!(checkpoint_steps(&p).unwrap()[0], 21);
            bytes[8] ^= 1;
            assert!(verify_bytes(t, r, &bytes).is_err());
            Some(p)
        }
        RuleOutcome::Open => None,
        _ => panic!("pricing cannot construct a model"),
    }
}

#[test]
fn eight_residual_orbits() {
    let root = generate::ss(4).unwrap();
    let mut cuts = 0;
    for (x, axis, y) in [
        (2, 0, 1),
        (2, 0, 2),
        (2, 0, 82),
        (2, 1, 4),
        (2, 1, 128),
        (2, 1, 256),
        (1, 0, 1),
        (1, 1, 32),
    ] {
        let t = root.quotient(0, x).quotient(axis, y);
        let baseline = sudriter_cert::verify(&t, 22, &Step::MixedDistancePacking(2)).is_ok();
        let p = check(&t, 22);
        assert!(!baseline);
        if matches!(p, Some(Step::BasisPricing(_, n)) if n > 1) {
            assert!(sudriter_cert::verify(&t, 22, &Step::BasisPricing(2, 1)).is_err());
        }
        let high = check(&t, 24);
        println!("A{x} axis={axis} mask={y} mixed={baseline} cap22={p:?} cap24={high:?}");
        cuts += usize::from(p.is_some());
    }
    assert!(cuts >= 6);
}

#[test]
fn exact_rank_eight_from_flattening_and_eight_terms() {
    let mut pencil = TensorF2::zero([4, 8, 2]);
    for i in 0..4 {
        pencil.add([1 << i, 1 << i, 1]);
        pencil.add([1 << i, 1 << (4 + i), 2]);
    }
    assert_eq!(pencil.support(1).len(), 8);
    assert_eq!(pencil.terms().len(), 8);
    for order in [[0, 1, 2], [0, 2, 1], [2, 0, 1]] {
        let t = pencil.permute(order);
        let axis = order.iter().position(|&a| a == 2).unwrap() as u8;
        assert_eq!(check(&t, 5), Some(Step::BasisPricing(axis, 1)));
        for cap in 0..=9 {
            if check(&t, cap).is_some() {
                assert!(cap < 8);
            }
        }
        for (a, n) in [(axis, 0), (axis, 255), (3, 1), ((axis + 1) % 3, 1)] {
            let frame = encode(&t, 5, &Step::BasisPricing(a, n)).unwrap().0;
            assert!(verify_bytes(&t, 5, &frame).is_err());
        }
    }
    for i in 0..4 {
        pencil.add([1 << i, 1 << (4 + i), 2]);
        if i >= 2 {
            assert!(sudriter_cert::verify(&pencil, 5, &Step::BasisPricing(2, 1)).is_err());
        }
    }
}
