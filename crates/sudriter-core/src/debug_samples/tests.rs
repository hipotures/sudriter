use super::*;
use crate::{Applicability, EventMask, dispatch, rules};
use std::sync::atomic::Ordering::Relaxed;
use std::time::Duration;

fn pool(n: usize) -> ThreadPool {
    rayon::ThreadPoolBuilder::new()
        .num_threads(n)
        .build()
        .unwrap()
}

fn budget() -> Budget {
    Budget::new(12345, Duration::from_secs(30))
}

struct Nested;
impl Rule for Nested {
    fn id(&self) -> RuleId {
        RuleId::Q4
    }
    fn probe(&self, _: &NodeState, _: EventMask) -> Applicability {
        Applicability::Run
    }
    fn apply(&self, state: &mut NodeState, b: Budget) -> RuleOutcome {
        let mut inner = NodeState::new(TensorF2::zero([2, 1, 2]), 1);
        assert!(matches!(
            dispatch(
                &rules::concision::Concision,
                &mut inner,
                EventMask::ROOT,
                &b
            ),
            RuleOutcome::Model(_)
        ));
        *state = inner;
        RuleOutcome::Open
    }
}

#[test]
fn nested_calls_preserve_the_exact_input_before_mutation() {
    let p = pool(1);
    install(&p, Instant::now(), 73);
    set_target(&p, 13);
    let mut b = budget();
    b.axes = [2, 1, 0];
    b.frontier = true;
    let mut t = TensorF2::zero([4, 5, 6]);
    t.add([7, 9, 44]);
    let mut s = NodeState::new(t.clone(), 10);
    p.install(|| {
        assert!(matches!(
            dispatch(&Nested, &mut s, EventMask::ROOT, &b),
            RuleOutcome::Open
        ));
    });
    let rows = drain(&p);
    assert_eq!(rows.len(), 2);
    let outer = &rows.iter().find(|row| row.rule == "Q4").unwrap().samples[0];
    assert_eq!(outer.tensor, t);
    assert_eq!(outer.outcome, "Open");
    assert_eq!(outer.target, 13);
    assert_eq!(outer.cap, 10);
    assert_eq!(outer.axes, b.axes);
    assert!(outer.frontier_budget);
    assert_eq!(outer.node_budget, 12345);
    let inner = &rows
        .iter()
        .find(|row| row.rule == "Concision")
        .unwrap()
        .samples[0];
    assert_eq!(inner.tensor, *s.tensor());
    assert_eq!(inner.outcome, "Model");
    assert!(inner.wall_ns >= outer.wall_ns);
    assert!(inner.wall_ns + inner.elapsed_ns <= outer.wall_ns + outer.elapsed_ns);
}

#[test]
fn disabled_and_filtered_dispatches_never_sample() {
    let p = pool(2);
    let run = || {
        p.broadcast(|_| {
            let mut s = NodeState::new(TensorF2::zero([1; 3]), 1);
            dispatch(
                &rules::concision::Concision,
                &mut s,
                EventMask::ROOT,
                &budget(),
            );
        })
    };
    run();
    assert!(drain(&p).is_empty());
    install(&p, Instant::now(), 1);
    p.broadcast(|_| {
        let mut s = NodeState::new(TensorF2::zero([1; 3]), 1);
        dispatch(&rules::q4::Q4, &mut s, EventMask::ROOT, &budget());
    });
    assert!(drain(&p).is_empty());
    run();
    assert!(drain(&p).is_empty());
}

#[test]
fn frequent_rules_cannot_displace_rare_rules_or_exceed_the_global_limit() {
    let p = pool(3);
    install(&p, Instant::now(), 42);
    set_target(&p, 7);
    p.broadcast(|_| {
        let b = budget();
        let mut state = NodeState::new(TensorF2::zero([2, 2, 2]), 1);
        for _ in 0..10_000 {
            dispatch(
                &rules::concision::Concision,
                &mut state,
                EventMask::ROOT,
                &b,
            );
        }
        dispatch(
            &rules::contraction::Contraction,
            &mut state,
            EventMask::ROOT,
            &b,
        );
    });
    let streams = drain(&p);
    let mut total = 0;
    for row in &streams {
        match row.rule {
            "Concision" => {
                assert_eq!(row.calls, 10_000);
                total += row.samples.len();
                assert!(row.samples.iter().any(|s| s.ordinal > 5_000));
                assert!(row.samples.iter().all(|s| s.outcome == "Model"));
            }
            "Contraction" => {
                assert_eq!(row.calls, 1);
                assert_eq!(row.samples.len(), 1);
                assert_eq!(row.samples[0].outcome, "Open");
            }
            _ => panic!("unexpected rule"),
        }
    }
    assert_eq!(streams.len(), 6);
    assert_eq!(total, PER_RULE);
}

#[test]
fn replacing_a_slot_during_recursion_cannot_mix_the_answers() {
    let p = pool(1);
    install(&p, Instant::now(), 3);
    p.install(|| {
        WORKER.with_borrow_mut(|w| w.as_mut().unwrap().limit = 1);
        let b = budget();
        let state = NodeState::new(TensorF2::zero([1; 3]), 0);
        let first = begin(RuleId::Q4, &state, &b, "dispatch").unwrap();
        for _ in 0..10_000 {
            if let Some(t) = begin(RuleId::Q4, &state, &b, "dispatch") {
                t.finish(&b, "Model");
                break;
            }
        }
        first.finish(&b, "Open");
    });
    let rows = drain(&p);
    assert_eq!(rows[0].samples[0].outcome, "Model");
    assert!(rows[0].samples[0].ordinal > 1);
}

#[test]
fn a_sampled_cut_keeps_the_same_verified_certificate_and_stats() {
    let p = pool(1);
    let mut tensor = TensorF2::zero([2; 3]);
    tensor.add([1; 3]);
    tensor.add([2; 3]);
    let run = || {
        let b = budget();
        let mut s = NodeState::new(tensor.clone(), 1);
        let RuleOutcome::Excluded(proof) =
            p.install(|| dispatch(&rules::concision::Concision, &mut s, EventMask::ROOT, &b))
        else {
            panic!("expected cut")
        };
        let idx = RuleId::Concision as usize;
        assert_eq!(b.stats.calls[idx].load(Relaxed), 1);
        assert_eq!(b.stats.wins[idx].load(Relaxed), 1);
        sudriter_cert::encode(&tensor, 1, &proof).unwrap().0
    };
    let before = run();
    install(&p, Instant::now(), 47);
    assert_eq!(run(), before);
    let rows = drain(&p);
    let sample = &rows[0].samples[0];
    assert_eq!(sample.outcome, "Excluded");
    sudriter_cert::verify_bytes(&sample.tensor, sample.cap, &before).unwrap();
}
