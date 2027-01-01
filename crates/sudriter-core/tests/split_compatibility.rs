use std::time::Duration;
use sudriter_cert::{checkpoint_steps, encode, verify, verify_bytes};
use sudriter_core::{rules::split_compatibility::SplitCompatibility, *};

#[test]
fn shared_position_in_a_restricted_input() {
    let q = generate::ss(4).unwrap().map(0, &[1, 2, 4, 8, 32, 64, 256]);
    let b = Budget::new(500_000, Duration::from_secs(30));
    let mut node = NodeState::new(q.clone(), 22);
    let RuleOutcome::Excluded(p) = dispatch(&SplitCompatibility, &mut node, EventMask::ROOT, &b)
    else {
        panic!("expected a price schedule")
    };
    assert_eq!(checkpoint_steps(&p).unwrap(), [26, 0]);
    let (mut frame, _) = encode(&q, 22, &p).unwrap();
    assert_eq!(verify_bytes(&q, 22, &frame).unwrap().0, p);
    frame[8] ^= 1;
    assert!(verify_bytes(&q, 22, &frame).is_err());
    assert!(verify(&q, 22, &Step::SplitCompatibility(3)).is_err());
    assert!(verify(&q, 23, &p).is_err());
    assert!(verify(&q, 22, &Step::SplitCompatibility(1)).is_err());
}

#[test]
fn exact_distances_and_independent_replay() {
    // Enumerate the Cayley graph without using elimination or solver ranks.
    let mut moves = vec![];
    for a in 1..4 {
        for b in 1..4 {
            for c in 1..4 {
                let mut v = 0;
                for i in 0..2 {
                    for j in 0..2 {
                        if (a >> i) & (b >> j) & 1 != 0 {
                            v |= c << (4 * i + 2 * j);
                        }
                    }
                }
                moves.push(v);
            }
        }
    }
    let mut d = [usize::MAX; 256];
    d[0] = 0;
    let mut queue = std::collections::VecDeque::from([0usize]);
    while let Some(t) = queue.pop_front() {
        for &m in &moves {
            let u = t ^ m;
            if d[u] == usize::MAX {
                d[u] = d[t] + 1;
                queue.push_back(u);
            }
        }
    }
    let mut cuts = 0;
    for (x, r) in d.into_iter().enumerate() {
        assert!(r <= 4);
        let t = TensorF2 {
            dims: [2; 3],
            bits: (0..4).map(|i| (x as u32 >> (2 * i)) & 3).collect(),
        };
        for cap in 0..=4 {
            for axis in 0..3 {
                let p = Step::SplitCompatibility(axis);
                if verify(&t, cap, &p).is_ok() {
                    assert!(cap < r);
                    let (frame, _) = encode(&t, cap, &p).unwrap();
                    assert_eq!(verify_bytes(&t, cap, &frame).unwrap().0, p);
                    cuts += 1;
                }
            }
        }
    }
    println!("256 tensors, 3840 checks, {cuts} verified exclusions");
    assert!(cuts > 0);
}

#[test]
fn rank_four_contractions_and_eight_independent_factors() {
    let mut t = TensorF2::zero([4, 8, 2]);
    for i in 0..8 {
        t.add([1 << (i % 4), 1 << i, 1 << (i / 4)]);
    }
    assert_eq!(t.support(1).len(), 8);
    for (axis, order) in [[2, 0, 1], [0, 2, 1], [0, 1, 2]].into_iter().enumerate() {
        let q = t.permute(order);
        let p = Step::SplitCompatibility(axis as u8);
        for r in 2..=10 {
            assert_eq!(verify(&q, r, &p).is_ok(), r < 8);
            if r < 8 {
                let (frame, _) = encode(&q, r, &p).unwrap();
                assert_eq!(verify_bytes(&q, r, &frame).unwrap().0, p);
            }
        }
    }
}

#[test]
fn rectangular_matrix_multiplication_lower_bounds() {
    // At 6 by 2 by 2, three copies of a seven-product decomposition
    // also give the matching upper bound of 21.
    for (m, cap) in [(6, 20), (7, 23), (8, 26)] {
        let t = generate::mm(m, 2, 2).unwrap();
        let p = Step::SplitCompatibility(1);
        let (frame, _) = encode(&t, cap, &p).unwrap();
        assert_eq!(verify_bytes(&t, cap, &frame).unwrap().0, p);
        assert!(verify(&t, cap + 1, &p).is_err());
    }
}
