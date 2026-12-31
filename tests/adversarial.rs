use std::time::Duration;
use sudriter_cert::{encode, verify, verify_bytes};
use sudriter_core::{bitops::*, rules::*, *};
use sudriter_search::{Activity, ConstructiveBackend, Request, check_entries};

fn b() -> Budget {
    Budget::new(20000, Duration::from_secs(3))
}
fn diagonal(n: usize) -> TensorF2 {
    let mut t = TensorF2::zero([n; 3]);
    for i in 0..n {
        t.add([1 << i; 3])
    }
    t
}
fn evaluate(rule: &dyn Rule, t: &TensorF2, r: usize) -> RuleOutcome {
    let mut s = NodeState::new(t.clone(), r);
    let p = dispatch(rule, &mut s, EventMask::ROOT, &b());
    if let RuleOutcome::Excluded(proof) = &p {
        verify(t, r, proof).unwrap();
    }
    if let RuleOutcome::Model(w) = &p {
        assert!(w.len() <= r && t.verified(w))
    }
    p
}
#[test]
fn wide_and_simd() {
    let t = diagonal(9);
    assert_eq!(output_rank(&t), 9);
    assert_eq!(pack::<u128>(&t)[8], 1 << 80);
    assert!(matches!(
        evaluate(&concision::Concision, &t, 8),
        RuleOutcome::Excluded(_)
    ));
    assert!(matches!(
        evaluate(&capacity::Capacity, &t, 8),
        RuleOutcome::Excluded(_)
    ));
    assert_eq!(t.quotient(0, 1).ranks(), [8, 8, 8]);
    assert_eq!(output_rank(&t.quotient(0, 1)), 8);
    assert!(matches!(
        evaluate(&quotient::Quotient, &t, 8),
        RuleOutcome::Excluded(_)
    ));
    assert!(matches!(
        evaluate(&contraction::Contraction, &t, 8),
        RuleOutcome::Open
    ));
    assert!(verify(&t, 8, &Step::Contract(0, 511)).is_ok());
    assert!(verify(&t, 8, &Step::Contract(0, 510)).is_err());
    let mut wide = t.clone();
    wide.add([511, 79, 63]);
    assert_eq!(span(&wide, 11), sudriter_cert::low_span(&wide, 11));
    let mut a = [3u64; 13];
    xor_row(&mut a, &[5; 13]);
    assert_eq!(a, [6; 13]);
    let mut c = [AlignedBlock512([7; 8]); 3];
    xor_rows(&mut c, &[AlignedBlock512([6; 8]); 3]);
    assert_eq!(c, [AlignedBlock512([1; 8]); 3]);
    assert_eq!(extract(0b1010101, 0b11011), 0b1001);
    let act = Activity::default();
    let v = sudriter_search::Cpu
        .search(Request {
            input: &wide,
            target: 0,
            seed: None,
            workers: 2,
            budget: Budget::new(8192, Duration::from_millis(12)),
            plateau: Duration::ZERO,
            activity: &act,
        })
        .unwrap()
        .unwrap();
    assert!(check_entries(&wide, &v));
}
#[test]
fn small_bits_and_planted() {
    let mut seed = 734551u64;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as u32
    };
    for case in 0..1024 {
        let dims = match case % 5 {
            0 => [3, 3, 4],
            1 => [2, 3, 6],
            2 => [4, 4, 5],
            3 => [5, 5, 7],
            _ => [4, 5, 6],
        };
        let mut t = TensorF2::zero(dims);
        let len = 1 + draw() as usize % 9;
        let mut terms = vec![];
        for _ in 0..len {
            let w = dims.map(|n| 1 + draw() % ((1 << n) - 1));
            t.add(w);
            terms.push(w)
        }
        for (a, n) in dims.into_iter().enumerate() {
            let mut rows: Vec<_> = (0..n).map(|i| 1 << i).collect();
            for _ in 0..n * 6 {
                let i = draw() as usize % n;
                let j = (i + 1 + draw() as usize % (n - 1)) % n;
                rows[i] ^= rows[j]
            }
            t = t.map(a, &rows);
            for w in &mut terms {
                w[a] = sudriter_cert::image(&rows, w[a]);
            }
        }
        assert!(check_entries(&t, &terms));
        let cap = len + case % 3;
        assert_eq!(
            pack::<u64>(&t)
                .into_iter()
                .map(u128::from)
                .collect::<Vec<_>>(),
            pack::<u128>(&t)
        );
        assert_eq!(slice_rank::<u64>(&t), slice_rank::<u128>(&t));
        assert_eq!(span(&t, cap), sudriter_cert::low_span(&t, cap));
        for rule in [
            &concision::Concision as &dyn Rule,
            &capacity::Capacity,
            &packing::Packing,
            &flag::Flag,
            &multiplicity::Multiplicity,
            &tight_cover::TightCover,
            &span_cut::SpanCut,
            &weights_1c::Weights1C,
            &labels_2a::Labels2A,
            &q4::Q4,
        ] {
            assert!(
                !matches!(evaluate(rule, &t, cap), RuleOutcome::Excluded(_)),
                "{:?} case {case}",
                rule.id()
            )
        }
        if case % 16 == 0 {
            let mut s = NodeState::new(t.clone(), cap);
            let budget = b().limited(32);
            assert!(!matches!(
                dispatch(
                    &restricted_rq::RestrictedRQ,
                    &mut s,
                    EventMask::ROOT,
                    &budget
                ),
                RuleOutcome::Excluded(_)
            ));
            assert!(!matches!(
                dispatch(&mixed_grid::MixedGrid, &mut s, EventMask::ROOT, &budget),
                RuleOutcome::Excluded(_)
            ));
        }
    }
}
#[test]
fn guards_and_lift() {
    let t = diagonal(4);
    let w = t.quotient(0, 1).terms();
    let mut s = NodeState::new(t.clone(), 4);
    let ev = s.set_lift(1, w);
    assert!(matches!(
        dispatch(&lift::Lift, &mut s, ev, &b()),
        RuleOutcome::Model(_)
    ));
    assert_eq!(s.ranks(), [4; 3]);
    s.reset(diagonal(5), 6);
    assert_eq!(s.ranks(), [5; 3]);
    assert_eq!(sudriter_search::Cpu.device(), None);
    assert!(!matches!(
        evaluate(&weights_1c::Weights1C, &diagonal(2), 5),
        RuleOutcome::Excluded(_)
    ));
    assert!(matches!(
        evaluate(&q4::Q4, &t, 8),
        RuleOutcome::Model(_) | RuleOutcome::Open
    ));
    assert!(matches!(
        evaluate(&restricted_rq::RestrictedRQ, &t, 3),
        RuleOutcome::Excluded(_)
    ));
    assert!(verify(&t, 3, &Step::Cover(0, 8, vec![])).is_err());
}
#[test]
fn partial_capacity_bound_is_checked_on_the_original_axes() {
    let t = generate::mm(4, 3, 3).unwrap();
    for order in [[0, 1, 2], [1, 2, 0], [0, 2, 1]] {
        let input = t.permute(order);
        let mut node = NodeState::new(input.clone(), 28);
        assert!(matches!(solve(&mut node, &b()), RuleOutcome::Open));
        assert_eq!(node.checked_capacity_lower(), Some(18));
        node.reset(input.clone(), 17);
        let RuleOutcome::Excluded(p) = solve(&mut node, &b()) else {
            panic!("expected an explicit capacity certificate")
        };
        verify(&input, 17, &p).unwrap();
        assert!(verify(&input, 18, &p).is_err());
        node.reset(diagonal(3), 28);
        assert_eq!(node.checked_capacity_lower(), None);
    }
}

#[test]
fn open_decision_keeps_the_partial_bound_without_starting_cpu_walks() {
    struct NoCandidate;
    impl ConstructiveBackend for NoCandidate {
        fn device(&self) -> Option<&str> {
            Some("mock accelerator")
        }
        fn search(&self, _: Request<'_>) -> anyhow::Result<Option<Vec<Term>>> {
            Ok(None)
        }
    }
    let t = generate::mm(4, 3, 3).unwrap();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let race = sudriter_search::Race {
        pool: &pool,
        backend: &NoCandidate,
        workers: 1,
        budget: b(),
        activity: &Activity::default(),
    };
    assert!(matches!(race.run(&t, 28, None).unwrap(), RuleOutcome::Open));
    let order = std::sync::atomic::Ordering::Relaxed;
    assert_eq!(race.budget.stats.root_lower.load(order), 18);
    assert_eq!(race.activity.cpu_flips.load(order), 0);
    assert_eq!(race.activity.full.load(order), 0);
    assert!(!race.budget.stop.load(order));
}

#[test]
fn dual_mutation() {
    let t = diagonal(3);
    let RuleOutcome::Excluded(mut p) = evaluate(&capacity::Capacity, &t, 2) else {
        panic!()
    };
    if let Step::Dual(_, terms) = &mut p {
        terms[0].1 = 1000
    } else {
        panic!()
    }
    let (z, _) = encode(&t, 2, &p).unwrap();
    assert!(verify_bytes(&t, 2, &z).is_err())
}
#[test]
fn hardcoding_check() {
    fn scan(dir: &std::path::Path) {
        for file in std::fs::read_dir(dir).unwrap() {
            let path = file.unwrap().path();
            if path.file_name().unwrap().to_str().unwrap().starts_with('.')
                || matches!(path.file_name().unwrap().to_str(), Some("target" | "runs"))
            {
                continue;
            }
            if path.is_dir() {
                scan(&path)
            } else if let Ok(code) = std::fs::read_to_string(&path) {
                for needle in [["C", "32"], ["4+4", "+1+0"], ["SS", "4_FORMAT"]] {
                    assert!(!code.contains(&needle.concat()), "{}", path.display())
                }
            }
        }
    }
    scan(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .as_path(),
    )
}

#[test]
fn explicit_rule_evidence_and_limits() {
    let matrix = TensorF2 {
        dims: [2, 2, 1],
        bits: vec![1, 0, 0, 1],
    };
    for rule in [
        &contraction::Contraction as &dyn Rule,
        &weights_1c::Weights1C,
        &labels_2a::Labels2A,
    ] {
        let RuleOutcome::Excluded(p) = evaluate(rule, &matrix, 1) else {
            panic!("missing {:?}", rule.id())
        };
        let (bytes, _) = encode(&matrix, 1, &p).unwrap();
        verify_bytes(&matrix, 1, &bytes).unwrap();
    }
    let solid = TensorF2 {
        dims: [3, 3, 1],
        bits: vec![1, 0, 0, 0, 1, 0, 0, 0, 1],
    };
    assert!(matches!(
        evaluate(&span_cut::SpanCut, &solid, 1),
        RuleOutcome::Excluded(Step::Span(_))
    ));
    // At gap four a single matrix of rank six cannot have a five-term cover.
    let mut pencil = TensorF2::zero([6, 6, 1]);
    for i in 0..6 {
        pencil.add([1 << i, 1 << i, 1]);
    }
    let mut root = NodeState::new(pencil.clone(), 5);
    let expired = Budget::new(0, Duration::ZERO);
    assert!(matches!(
        dispatch(&q4::Q4, &mut root, EventMask::ROOT, &expired),
        RuleOutcome::Open
    ));
    assert!(matches!(
        dispatch(&q4::Q4, &mut root, EventMask::ROOT, &b().limited(0)),
        RuleOutcome::Open
    ));
    assert!(verify(&pencil, 5, &Step::Four(vec![])).is_err());
    // At twelve independent slices the entire 15-point quotient can
    // be rejected by the joint difference bound.
    let mut random = TensorF2::zero([7, 7, 12]);
    let mut x = 912457u32;
    for word in &mut random.bits {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        *word = x & 4095;
    }
    let RuleOutcome::Excluded(q @ Step::Four(_)) = evaluate(&q4::Q4, &random, 16) else {
        panic!()
    };
    let (z, _) = encode(&random, 16, &q).unwrap();
    verify_bytes(&random, 16, &z).unwrap();
    assert!(verify(&random, 16, &Step::Four(vec![7])).is_err());
    // The full four-dimensional quotient is attained by this short cover.
    let mut short = TensorF2::zero([3, 3, 1]);
    short.add([1, 1, 1]);
    root.reset(short.clone(), 5);
    assert!(
        matches!(dispatch(&q4::Q4,&mut root,EventMask::ROOT,&b()),RuleOutcome::Model(w) if short.verified(&w) && w.len()<=5)
    );
    let _ = dispatch(&weights_1c::Weights1C, &mut root, EventMask::CAP, &b());
    root.reset(matrix, 1);
    assert!(matches!(
        dispatch(&weights_1c::Weights1C, &mut root, EventMask::ROOT, &b()),
        RuleOutcome::Excluded(_)
    ));
    root.reset(short, 5);
    assert!(matches!(
        dispatch(&weights_1c::Weights1C, &mut root, EventMask::GRID, &b()),
        RuleOutcome::Open
    ));
}

#[test]
fn backend_models_are_untrusted() {
    use sudriter_search::Race;
    struct Mock;
    impl ConstructiveBackend for Mock {
        fn search(&self, _: Request<'_>) -> anyhow::Result<Option<Vec<Term>>> {
            Ok(Some(vec![[1, 1, 1]]))
        }
    }
    let input = diagonal(3);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let activity = Activity::default();
    let race = Race {
        pool: &pool,
        backend: &Mock,
        workers: 1,
        budget: b(),
        activity: &activity,
    };
    assert_eq!(
        race.warmup(&input, None, Duration::ZERO).unwrap(),
        input.terms()
    );
    let RuleOutcome::Excluded(p) = race.run(&input, 2, None).unwrap() else {
        panic!()
    };
    verify(&input, 2, &p).unwrap();
    assert!(race.budget.stop.load(std::sync::atomic::Ordering::Relaxed));
    let race = Race {
        budget: b(),
        workers: 0,
        backend: &sudriter_search::Cpu,
        ..race
    };
    assert!(
        matches!(race.run(&input,3,None).unwrap(),RuleOutcome::Model(v) if check_entries(&input,&v))
    );
    assert!(race.budget.stop.load(std::sync::atomic::Ordering::Relaxed));
    use sudriter_sat::{Disabled, LeafBackend};
    assert!(Disabled.candidate(&input, 3).is_none());
}

#[test]
fn backend_failure_cancels_the_race() {
    struct Fault;
    impl ConstructiveBackend for Fault {
        fn search(&self, _: Request<'_>) -> anyhow::Result<Option<Vec<Term>>> {
            anyhow::bail!("device error")
        }
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let race = sudriter_search::Race {
        pool: &pool,
        backend: &Fault,
        workers: 1,
        budget: b(),
        activity: &Activity::default(),
    };
    assert!(race.run(&diagonal(3), 2, None).is_err());
    assert!(race.budget.stop.load(std::sync::atomic::Ordering::Relaxed));
}
