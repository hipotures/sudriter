use std::{sync::atomic::Ordering::Relaxed, time::Duration};
use sudriter_cert::{checkpoint_steps, encode, verify_bytes};
use sudriter_core::{rules::subcode_spectrum::SubcodeSpectrum, *};

fn check(t: &TensorF2, r: usize) -> Option<Step> {
    let b = Budget::new(500_000, Duration::from_secs(30));
    let mut node = NodeState::new(t.clone(), r);
    let RuleOutcome::Excluded(p) = dispatch(&SubcodeSpectrum, &mut node, EventMask::ROOT, &b)
    else {
        return None;
    };
    assert_eq!(
        b.stats.wins[RuleId::SubcodeSpectrum as usize].load(Relaxed),
        1
    );
    let (mut bytes, _) = encode(t, r, &p).unwrap();
    assert_eq!(verify_bytes(t, r, &bytes).unwrap().0, p);
    assert_eq!(checkpoint_steps(&p).unwrap()[0], 22);
    bytes[8] ^= 1;
    assert!(verify_bytes(t, r, &bytes).is_err());
    Some(p)
}

#[test]
fn all_eight_residual_representatives() {
    let root = generate::ss(4).unwrap();
    let mut count = 0;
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
        let p = check(&t, 22);
        let mid = check(&t, 23);
        let high = check(&t, 24);
        println!("A{x} axis={axis} mask={y} cap22={p:?} cap23={mid:?} cap24={high:?}");
        if let Some(Step::SubcodeSpectrum(2, n)) = p {
            count += 1;
            if n > 0 {
                assert!(sudriter_cert::verify(&t, 22, &Step::SubcodeSpectrum(2, 0)).is_err());
            }
            if n > 1 {
                assert!(sudriter_cert::verify(&t, 22, &Step::SubcodeSpectrum(2, 1)).is_err());
            }
        }
    }
    assert_eq!(count, 8);
}

#[test]
fn independent_two_and_four_blocks() {
    let mut t = TensorF2::zero([6, 12, 5]);
    for i in 0..4 {
        t.add([1, 1 << i, 1 << i]);
        t.add([2, 1 << (4 + i), 1 << i]);
        t.add([1 << (2 + i), 1 << (8 + i), 16]);
    }
    // The flattening and the displayed twelve terms give the exact rank.
    assert_eq!(t.support(1).len(), 12);
    assert_eq!(t.terms().len(), 12);
    for order in [[0, 1, 2], [0, 2, 1], [2, 0, 1]] {
        let other = t.permute(order);
        let axis = order.iter().position(|&a| a == 2).unwrap() as u8;
        assert_eq!(check(&other, 7), Some(Step::SubcodeSpectrum(axis, 0)));
        for cap in 0..=13 {
            if check(&other, cap).is_some() {
                assert!(cap < 12);
            }
        }
        for (a, n) in [(axis, 255), (3, 0), (axis, 1), ((axis + 1) % 3, 0)] {
            let frame = encode(&other, 7, &Step::SubcodeSpectrum(a, n)).unwrap().0;
            assert!(verify_bytes(&other, 7, &frame).is_err());
        }
    }
    t.add([1, 1, 1]);
    assert!(sudriter_cert::verify(&t, 7, &Step::SubcodeSpectrum(2, 0)).is_err());
    t.add([2, 16, 1]);
    assert!(sudriter_cert::verify(&t, 7, &Step::SubcodeSpectrum(2, 0)).is_err());
}

#[test]
fn pricing_checkpoint_frames_require_axis_and_round() {
    use sudriter_cert::read_checkpoint_steps;
    for (op, leaf) in [
        (21, Step::BasisPricing(2, 10)),
        (22, Step::SubcodeSpectrum(2, 10)),
    ] {
        assert_eq!(read_checkpoint_steps(&[op, 2, 10]).unwrap(), leaf);
        for bad in [&[op][..], &[op, 2], &[op, 2, 10, 0]] {
            assert!(read_checkpoint_steps(bad).is_err());
        }
    }
}

#[test]
fn exact_binary_cube_and_feasible_caps() {
    use rules::basis_pricing::BasisPricing;
    use std::collections::VecDeque;
    let mut unit = Vec::new();
    for a in 1..4 {
        for b in 1..4 {
            for c in 1..4 {
                let mut t = TensorF2::zero([2; 3]);
                t.add([a, b, c]);
                unit.push(t.bits.iter().rev().fold(0usize, |x, &v| 4 * x + v as usize));
            }
        }
    }
    let mut rank = [usize::MAX; 256];
    rank[0] = 0;
    let mut queue = VecDeque::from([0]);
    while let Some(x) = queue.pop_front() {
        for &u in &unit {
            if rank[x ^ u] == usize::MAX {
                rank[x ^ u] = rank[x] + 1;
                queue.push_back(x ^ u);
            }
        }
    }
    let budget = Budget::new(500_000, Duration::from_secs(30));
    for (x, r) in rank.into_iter().enumerate() {
        assert!(r <= 3);
        let t = TensorF2 {
            dims: [2; 3],
            bits: (0..4).map(|i| ((x >> (2 * i)) & 3) as u32).collect(),
        };
        for cap in 0..=4 {
            for rule in [&BasisPricing as &dyn Rule, &SubcodeSpectrum] {
                let mut node = NodeState::new(t.clone(), cap);
                if let RuleOutcome::Excluded(p) =
                    dispatch(rule, &mut node, EventMask::ROOT, &budget)
                {
                    assert!(cap < r);
                    let frame = encode(&t, cap, &p).unwrap().0;
                    assert_eq!(verify_bytes(&t, cap, &frame).unwrap().0, p);
                }
            }
        }
    }
    assert!(!budget.expired());
}
