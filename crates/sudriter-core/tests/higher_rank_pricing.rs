use std::{sync::atomic::Ordering::Relaxed, time::Duration};
use sudriter_cert::{checkpoint_steps, encode, verify, verify_bytes};
use sudriter_core::{rules::higher_rank_pricing::HigherRankPricing, *};

#[test]
fn ss4_target_26_is_a_single_verified_leaf() {
    let t = generate::ss(4).unwrap();
    let b = Budget::new(500_000, Duration::from_secs(60));
    let mut node = NodeState::new(t.clone(), 26);
    let RuleOutcome::Excluded(p) = dispatch(&HigherRankPricing, &mut node, EventMask::ROOT, &b)
    else {
        panic!("missing root cut")
    };
    assert_eq!(
        b.stats.wins[RuleId::HigherRankPricing as usize].load(Relaxed),
        1
    );
    assert_eq!(p, Step::HigherRankPricing(2));
    assert_eq!(checkpoint_steps(&p).unwrap(), [23, 2]);
    let (mut bytes, _) = encode(&t, 26, &p).unwrap();
    assert_eq!(verify_bytes(&t, 26, &bytes).unwrap().0, p);
    assert!(verify_bytes(&t, 27, &bytes).is_err());
    bytes[8] ^= 1;
    assert!(verify_bytes(&t, 26, &bytes).is_err());
    assert!(verify(&t, 26, &Step::HigherRankPricing(3)).is_err());
    assert!(verify(&t, 26, &Step::HigherRankPricing(0)).is_err());
    assert!(verify(&t, 27, &p).is_err());
    assert!(verify(&t.quotient(0, 1), 26, &p).is_err());
}

#[test]
fn restored_twenty_two_rule_root_rechecks_without_expanding_children() {
    use sudriter_core::{
        frontier::{Exchange, FrontierState, Incoming, Snapshot},
        *,
    };
    use std::{
        sync::Mutex,
        time::{Duration, Instant},
    };
    struct Capture(Mutex<Option<Step>>);
    impl Exchange for Capture {
        fn decide(&self, answer: RuleOutcome) -> anyhow::Result<()> {
            let RuleOutcome::Excluded(p) = answer else {
                panic!("expected a proof")
            };
            *self.0.lock().unwrap() = Some(p);
            Ok(())
        }
        fn enabled(&self) -> bool {
            false
        }
        fn improved_seed(&self, _: usize) -> Option<Vec<Term>> {
            None
        }
        fn observe(&self, _: Instant, _: Instant, _: u64, _: u64) {}
        fn send(&self, _: usize, _: &TensorF2, _: usize, _: Vec<Term>) -> bool {
            false
        }
        fn receive(&self) -> Option<Incoming> {
            None
        }
        fn exclude(&self, _: [Vec<u32>; 3]) {}
        fn lift(&self, _: usize) {}
    }
    let t = generate::ss(4).unwrap();

    // Build an isolated old-format manifest. No user checkpoint is opened.
    let mut manifest: serde_json::Value =
        serde_json::from_slice(include_bytes!("fixtures/legacy18.json")).unwrap();
    // The open root has a reserved slot for each prospective term.
    let bytes = manifest["metrics"]["bytes"].as_u64().unwrap();
    let delta = 26 - manifest["nodes"][0]["cap"].as_u64().unwrap();
    manifest["metrics"]["bytes"] = (bytes + delta * size_of::<Term>() as u64).into();
    manifest["nodes"][0]["cap"] = 26.into();
    for field in ["calls", "cuts", "ns"] {
        manifest["totals"][field]
            .as_array_mut()
            .unwrap()
            .resize(22, 0.into());
    }
    manifest["root_pass"][1]
        .as_array_mut()
        .unwrap()
        .resize(22, serde_json::Value::Null);
    let saved: Snapshot = serde_json::from_value(manifest).unwrap();
    let state = FrontierState::default();
    state.restore(saved, &t, 26).unwrap();
    let capture = Capture(Mutex::new(None));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    let b = Budget::new(500_000, Duration::from_secs(60));
    state.run(&t, 26, &b, &pool, &capture, None).unwrap();
    let p = capture.0.into_inner().unwrap().unwrap();
    assert_eq!(p, Step::HigherRankPricing(2));
    let (frame, _) = encode(&t, 26, &p).unwrap();
    assert_eq!(verify_bytes(&t, 26, &frame).unwrap().0, p);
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
        let p = Step::HigherRankPricing(axis as u8);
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
