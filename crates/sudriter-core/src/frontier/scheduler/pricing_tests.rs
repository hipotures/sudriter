use super::*;

#[test]
fn fresh_children_and_resumed_roots_dispatch_pricing_once() {
    let a2 = generate::ss(4).unwrap().quotient(0, 2);
    for (axis, y, op) in [(1, 128, 21), (0, 2, 22)] {
        let t = a2.quotient(axis, y);
        let b = Budget::new(500_000, Duration::from_secs(30));
        let mut s = NodeState::new(t.clone(), 22);
        let RuleOutcome::Excluded(leaf) = scan(&mut s, &b) else {
            panic!("missing scan cut")
        };
        assert_eq!(sudriter_cert::checkpoint_steps(&leaf).unwrap()[0], op);
        assert_eq!(
            b.stats.calls[RuleId::BasisPricing as usize].load(Relaxed),
            1
        );
        assert_eq!(
            b.stats.calls[RuleId::SubcodeSpectrum as usize].load(Relaxed),
            u64::from(op == 22)
        );
        let (recovered, _) = refresh(&Node::new(t.clone(), 22), &b).unwrap();
        assert_eq!(recovered, leaf);
        let (bytes, _) = sudriter_cert::encode(&t, 22, &leaf).unwrap();
        assert_eq!(sudriter_cert::verify_bytes(&t, 22, &bytes).unwrap().0, leaf);
    }
}

#[test]
fn prior_scan_prevents_repricing_open_children() {
    let t = generate::ss(4).unwrap().quotient(0, 2).quotient(1, 256);
    let b = Budget::new(500_000, Duration::from_secs(30));
    let mut s = NodeState::new(t, 24);
    assert!(matches!(scan(&mut s, &b), RuleOutcome::Open));
    let ids = [RuleId::BasisPricing, RuleId::SubcodeSpectrum];
    let calls = || ids.map(|id| b.stats.calls[id as usize].load(Relaxed));
    assert_eq!(calls(), [1, 1]);
    rules::solve_after_scan(&mut s, &b, true);
    assert_eq!(calls(), [1, 1]);
}
