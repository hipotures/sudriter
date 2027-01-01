use std::time::Duration;
use sudriter_cert::{checkpoint_steps, encode, verify, verify_bytes};
use sudriter_core::{rules::triple_packing::TriplePacking, *};

#[test]
fn projected_tensors() {
    let t = generate::ss(4).unwrap();
    for (a, x) in [(2, 1), (2, 2), (2, 0x8421), (0, 19), (0, 20), (0, 184)] {
        let q = t.quotient(a, x);
        let b = Budget::new(500_000, Duration::from_secs(30));
        let mut node = NodeState::new(q.clone(), 24);
        let proof = dispatch(&TriplePacking, &mut node, EventMask::ROOT, &b);
        let RuleOutcome::Excluded(p) = proof else {
            panic!("expected quotient {a}/{x} cut")
        };
        assert_eq!(checkpoint_steps(&p).unwrap(), [24, 2]);
        let (mut frame, _) = encode(&q, 24, &p).unwrap();
        assert_eq!(verify_bytes(&q, 24, &frame).unwrap().0, p);
        frame[9] ^= 1;
        assert!(verify_bytes(&q, 24, &frame).is_err());
    }
    assert!(verify(&t, 25, &Step::TriplePacking(3)).is_err());
    assert!(verify(&t.quotient(0, 2), 24, &Step::TriplePacking(2)).is_err());
    assert!(verify(&t, 26, &Step::TriplePacking(2)).is_err());
}

#[test]
fn exact_rank_nine_pencil_in_each_orientation() {
    let mut t = TensorF2::zero([6, 6, 2]);
    for offset in [0, 2, 4] {
        for v in 1..4 {
            t.add([v << offset, v << offset, v]);
        }
    }
    let mut cuts = 0;
    for (axis, order) in [[2, 0, 1], [0, 2, 1], [0, 1, 2]].into_iter().enumerate() {
        let q = t.permute(order);
        let p = Step::TriplePacking(axis as u8);
        for r in 6..=11 {
            if verify(&q, r, &p).is_ok() {
                assert!(r < 9);
                let (frame, _) = encode(&q, r, &p).unwrap();
                assert_eq!(verify_bytes(&q, r, &frame).unwrap().0, p);
                cuts += 1
            }
        }
    }
    assert!(cuts >= 3);
}
