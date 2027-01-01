use std::{sync::atomic::Ordering::Relaxed, time::Duration};
use sudriter_cert::{Step, checkpoint_steps, encode, verify_bytes};
use sudriter_core::{
    rules::{mixed_distance_packing::MixedDistancePacking, punctured_code::PuncturedCode},
    *,
};

fn pencil() -> TensorF2 {
    let mut t = TensorF2::zero([4, 8, 2]);
    for i in 0..4 {
        t.add([1 << i, 1 << i, 1]);
        t.add([1 << i, 1 << (4 + i), 2]);
    }
    t
}

#[test]
fn frozen_frames_from_6c22ca7_replay_without_reencoding() {
    let t = pencil();
    for (op, cap, frame) in [
        (1, 3, include_bytes!("fixtures/leaf1.sdt").as_slice()),
        (17, 5, include_bytes!("fixtures/leaf17.sdt").as_slice()),
        (18, 6, include_bytes!("fixtures/leaf18.sdt").as_slice()),
        (19, 5, include_bytes!("fixtures/leaf19.sdt").as_slice()),
        (20, 5, include_bytes!("fixtures/leaf20.sdt").as_slice()),
    ] {
        let (step, _) = verify_bytes(&t, cap, frame).unwrap();
        assert_eq!(checkpoint_steps(&step).unwrap()[0], op);
        assert!(verify_bytes(&t, cap + 1, frame).is_err());
        let mut bad = frame.to_vec();
        bad[8] ^= 1;
        assert!(verify_bytes(&t, cap, &bad).is_err());
    }
}

fn replay(t: &TensorF2, r: usize, rule: &dyn Rule, expected: Step) {
    let b = Budget::new(500_000, Duration::from_secs(8));
    let mut s = NodeState::new(t.clone(), r);
    let RuleOutcome::Excluded(p) = dispatch(rule, &mut s, EventMask::ROOT, &b) else {
        panic!("missing exclusion at {r}")
    };
    assert_eq!(p, expected);
    assert_eq!(b.stats.calls[rule.id() as usize].load(Relaxed), 1);
    assert_eq!(b.stats.wins[rule.id() as usize].load(Relaxed), 1);
    assert_eq!(b.stats.calls[RuleId::Packing as usize].load(Relaxed), 0);
    let (bytes, _) = encode(t, r, &p).unwrap();
    assert_eq!(verify_bytes(t, r, &bytes).unwrap().0, p);
    let (bad, _) = encode(
        t,
        r,
        &match p {
            Step::PuncturedCode(_) => Step::PuncturedCode(3),
            _ => Step::MixedDistancePacking(3),
        },
    )
    .unwrap();
    assert!(verify_bytes(t, r, &bad).is_err());
}

#[test]
fn new_rule_ids_and_axis_permutations() {
    assert_eq!(RuleId::Packing as usize, 17);
    assert_eq!(&NAMES[18..20], &["PuncturedCode", "MixedDistancePacking"]);
    for order in [[0, 1, 2], [0, 2, 1], [2, 1, 0]] {
        let a = order.iter().position(|&i| i == 2).unwrap() as u8;
        let t = pencil().permute(order);
        replay(&t, 5, &PuncturedCode, Step::PuncturedCode(a));
        replay(&t, 5, &MixedDistancePacking, Step::MixedDistancePacking(a));
    }
}

#[test]
fn production_root_and_shallow_quotients() {
    let t = generate::ss(4).unwrap();
    for cap in [24, 25] {
        replay(&t, cap, &PuncturedCode, Step::PuncturedCode(2));
        let b = Budget::new(500_000, Duration::from_secs(8));
        let mut s = NodeState::new(t.clone(), cap);
        assert!(matches!(
            rules::solve(&mut s, &b),
            RuleOutcome::Excluded(Step::PuncturedCode(2))
        ));
        assert_eq!(b.stats.wins[RuleId::Packing as usize].load(Relaxed), 0);
    }
    let a = t.quotient(0, 2);
    replay(&a, 23, &MixedDistancePacking, Step::MixedDistancePacking(2));
    for x in [1, 2] {
        replay(
            &a.quotient(1, x),
            22,
            &MixedDistancePacking,
            Step::MixedDistancePacking(2),
        );
    }
}

#[test]
fn valid_decompositions_cannot_be_cut() {
    for t in [
        pencil(),
        TensorF2 {
            dims: [2, 2, 2],
            bits: vec![1, 2, 2, 3],
        },
        generate::ss(2).unwrap(),
    ] {
        let r = t.terms().len();
        for rule in [&PuncturedCode as &dyn Rule, &MixedDistancePacking] {
            let b = Budget::new(1000, Duration::from_secs(1));
            assert!(matches!(
                dispatch(rule, &mut NodeState::new(t.clone(), r), EventMask::ROOT, &b),
                RuleOutcome::Open
            ));
        }
    }
}

#[test]
fn exact_small_ranks_and_full_rank_pencil() {
    fn check(t: &TensorF2, exact: usize) -> [usize; 2] {
        let mut cuts = [0; 2];
        for cap in 0..=exact + 1 {
            for (i, rule) in [&PuncturedCode as &dyn Rule, &MixedDistancePacking]
                .into_iter()
                .enumerate()
            {
                let b = Budget::new(500_000, Duration::from_secs(2));
                let mut s = NodeState::new(t.clone(), cap);
                if let RuleOutcome::Excluded(p) = dispatch(rule, &mut s, EventMask::ROOT, &b) {
                    assert!(cap < exact);
                    let (frame, _) = encode(t, cap, &p).unwrap();
                    assert_eq!(verify_bytes(t, cap, &frame).unwrap().0, p);
                    cuts[i] += 1;
                }
            }
        }
        cuts
    }

    let mut generators = Vec::new();
    for a in 1..4 {
        for b in 1..4 {
            for c in 1..4 {
                let mut t = TensorF2::zero([2; 3]);
                t.add([a, b, c]);
                generators.push(t.bits.iter().rev().fold(0usize, |x, &y| x * 4 + y as usize));
            }
        }
    }
    let mut ranks = [usize::MAX; 256];
    ranks[0] = 0;
    let mut queue = std::collections::VecDeque::from([0]);
    while let Some(x) = queue.pop_front() {
        for &g in &generators {
            let y = x ^ g;
            if ranks[y] == usize::MAX {
                ranks[y] = ranks[x] + 1;
                queue.push_back(y);
            }
        }
    }
    for (x, exact) in ranks.into_iter().enumerate() {
        assert!(exact <= 3);
        let t = TensorF2 {
            dims: [2; 3],
            bits: (0..4).map(|i| (x as u32 >> (2 * i)) & 3).collect(),
        };
        check(&t, exact);
    }
    // Eight explicit products attain the flattening lower bound.
    let t = pencil();
    assert_eq!(t.support(1).len(), 8);
    assert_eq!(t.terms().len(), 8);
    assert!(check(&t, 8).into_iter().all(|n| n > 0));
}
