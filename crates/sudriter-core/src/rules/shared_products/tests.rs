use super::*;
use std::time::Duration;

#[test]
fn parent_proof_from_the_registered_rule() {
    let t = generate::mm(3, 3, 3).unwrap();
    let b = Budget::new(500_000, Duration::from_secs(60));
    let mut node = NodeState::new(t.clone(), 19);
    // Dispatch directly because Tier-0 MovingProducts closes MM 3x3x3 cap=19 in ~2ms
    // earlier in rules::solve.
    let RuleOutcome::Excluded(p) = dispatch(&SharedProducts, &mut node, EventMask::ROOT, &b) else {
        panic!("no parent proof");
    };
    assert!(matches!(p, Step::SharedProducts(..)));
    assert_eq!(p.name(), "SharedProducts");
    let id = RuleId::SharedProducts as usize;
    assert_eq!(NAMES[id], p.name());
    assert_eq!(b.stats.calls[id].load(Relaxed), 1);
    assert_eq!(b.stats.wins[id].load(Relaxed), 1);
    let (wire, raw) = sudriter_cert::encode(&t, 19, &p).unwrap();
    assert_eq!(
        sudriter_cert::verify_bytes(&t, 19, &wire).unwrap(),
        (p, raw)
    );
    assert!(sudriter_cert::verify_bytes(&t, 20, &wire).is_err());
    println!("Production parent proof {} bytes, {} raw", wire.len(), raw);
}

#[test]
fn small_non_product_input_and_work_guards() {
    let t = TensorF2 {
        dims: [2, 2, 2],
        bits: vec![1, 2, 2, 3],
    };
    let mut node = NodeState::new(t.clone(), 2);
    let mut b = Budget::new(1000, Duration::from_secs(2));
    b.frontier = true;
    assert!(matches!(
        dispatch(&SharedProducts, &mut node, EventMask::ROOT, &b),
        Open
    ));
    assert_eq!(
        b.stats.calls[RuleId::SharedProducts as usize].load(Relaxed),
        0
    );
    b.frontier = false;
    let Excluded(p) = dispatch(&SharedProducts, &mut node, EventMask::ROOT, &b) else {
        panic!()
    };
    let (wire, raw) = sudriter_cert::encode(&t, 2, &p).unwrap();
    assert_eq!(sudriter_cert::verify_bytes(&t, 2, &wire).unwrap(), (p, raw));
    let mut feasible = NodeState::new(t, 3);
    assert!(matches!(
        dispatch(&SharedProducts, &mut feasible, EventMask::ROOT, &b),
        Open
    ));
    let t = generate::mm(3, 3, 3).unwrap();
    for cap in 20..=22 {
        assert_eq!(
            SharedProducts.probe(&NodeState::new(t.clone(), cap), EventMask::ROOT),
            Applicability::Skip
        );
    }
    let off = Budget::new(1000, Duration::ZERO);
    let mut node = NodeState::new(t, 19);
    assert!(matches!(
        dispatch(&SharedProducts, &mut node, EventMask::ROOT, &off),
        Open
    ));
}

#[test]
fn rectangular_partial_bound_is_independent_of_the_live_target() {
    let t = generate::mm(4, 3, 3).unwrap();
    let b = Budget::new(500_000, Duration::from_secs(30));
    let (lower, axis, proof) = partial(&t, 28, 18, &b).expect("missing partial proof");
    assert_eq!((lower, axis), (25, 1));
    let p = Step::SharedProducts(axis, proof);
    let (wire, raw) = sudriter_cert::encode(&t, 24, &p).unwrap();
    assert_eq!(
        sudriter_cert::verify_bytes(&t, 24, &wire).unwrap(),
        (p, raw)
    );
    assert!(sudriter_cert::verify_bytes(&t, 28, &wire).is_err());
    assert!(partial(&t, 28, 25, &b).is_none());
    assert!(partial(&t, 24, 18, &b).is_none());
    let id = RuleId::SharedProducts as usize;
    assert_eq!(b.stats.calls[id].load(Relaxed), 1);
    assert_eq!(b.stats.wins[id].load(Relaxed), 0);
}
