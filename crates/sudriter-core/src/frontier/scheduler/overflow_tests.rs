use super::*;

// Every nonzero contraction has matrix rank two, so each slice basis
// costs six terms. Projecting away 111 leaves three terms with independent
// factors on both untouched modes, which suffice for an exact lift.
fn four_cubes() -> TensorF2 {
    let mut t = TensorF2::zero([3; 3]);
    for v in [1, 2, 4, 7] {
        t.add([v; 3]);
    }
    t
}

#[test]
fn projected_model_lifts_the_last_cover_direction_in_each_mode() {
    let t = four_cubes();
    let b = Budget::new(4096, Duration::from_secs(5));
    assert!(slice_model(&t, 4, &b).is_none());
    for axis in 0..3 {
        for h in 1..8 {
            assert_eq!(rank(t.contraction(axis, h)), 2);
        }
        // Only x = 111 remains untried in the cover h = 001.
        let w = projected_model(&t, 4, axis, &[7], &b).expect("missing lifted model");
        assert_eq!(w.len(), 4);
        assert!(t.verified(&w));
        assert!(projected_model(&t, 4, axis, &[], &b).is_none());
    }
}

#[test]
fn projected_model_never_returns_the_quotient_as_a_parent_witness() {
    let t = four_cubes();
    let b = Budget::new(4096, Duration::from_secs(5));
    for axis in 0..3 {
        let q = t.quotient(axis, 7);
        let w = slice_model(&q, 3, &b).expect("three-term quotient");
        assert!(q.verified(&w));
        assert!(!t.verified(&w));
        // A rank-three parent with full flattenings would have a
        // rank-one contraction dual to a single term.
        let xs = directions(t.dims[axis], 1);
        assert!(projected_model(&t, 3, axis, &xs, &b).is_none());
    }

    // Removing the second slice leaves I4, which fits the child cap.
    // Lifting its diagonal terms only changes diagonal entries. Rows
    // 0,2 and columns 1,3 still contain I2, exceeding the one spare term.
    let mut t = TensorF2::zero([2, 4, 4]);
    t.bits = vec![1, 2, 4, 8, 2, 3, 8, 12];
    let q = t.quotient(0, 2);
    let w = slice_model(&q, 4, &b).expect("diagonal quotient");
    assert!(q.verified(&w));
    assert!(projected_model(&t, 5, 0, &[2], &b).is_none());
}

#[test]
fn projected_model_obeys_deadline_and_branch_cancellation() {
    let t = four_cubes();
    let expired = Budget::new(4096, Duration::ZERO);
    let mut cancelled = Budget::new(4096, Duration::from_secs(5));
    cancelled.branch_stop = Some(Arc::new(AtomicBool::new(true)));
    for b in [&expired, &cancelled] {
        assert!(projected_model(&t, 4, 0, &[7], b).is_none());
    }
}

#[test]
fn trial_does_not_skip_or_charge_a_deferred_edge() {
    let t = four_cubes();
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 4), 1 << 20, None);
    let known = s.connect(0, 0, 1).unwrap();
    s.graph.nodes[0].phase = Phase::Generate {
        axis: 0,
        h: 1,
        next: 1,
    };
    s.limit = s.graph.metrics.bytes as usize;
    assert!(s.connect(0, 0, 3).is_none());
    let bytes = s.graph.metrics.bytes;
    let (id, work) = s.trial().unwrap();
    assert_eq!(id, 0);
    let Work::Trial { axis, xs } = work else {
        panic!("expected temporary projections")
    };
    assert_eq!(axis, 0);
    assert_eq!(xs, [3, 5, 7]);
    let b = Budget::new(4096, Duration::from_secs(5));
    let model = projected_model(&t, 4, axis, &xs, &b).unwrap();
    assert!(t.verified(&model));
    assert!(s.trial().is_none());
    assert_eq!(s.graph.nodes[0].edges, [known]);
    assert!(matches!(
        s.graph.nodes[0].phase,
        Phase::Generate { next: 1, .. }
    ));
    assert_eq!(s.graph.metrics.bytes, bytes);
    assert_eq!(s.graph.metrics.memory_pending, 1);
    s.candidate(0, model, Origin::Local).unwrap();
    assert!(s.graph.nodes[0].closed());
    assert_eq!(s.graph.metrics.memory_pending, 0);
}

#[test]
fn cache_hit_preserves_proof_space_and_resumes_at_the_same_direction() {
    let mut t = TensorF2::zero([3; 3]);
    for v in [1, 2, 4] {
        t.add([v; 3]);
    }
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 2), 1 << 20, None);
    let first = s.connect(0, 0, 1).unwrap();
    s.graph.nodes[0].phase = Phase::Generate {
        axis: 0,
        h: 3,
        next: 2,
    };
    let bytes = s.graph.metrics.bytes;
    let edge = Node::edge_bytes(1);
    s.limit = bytes as usize + edge;
    assert!(s.connect(0, 0, 2).is_none());
    assert!(s.deferred.contains(&(edge + s.proof_reserve(), 0)));
    assert_eq!(s.graph.metrics.bytes, bytes);
    assert_eq!(s.graph.metrics.cache_hits, 0);
    assert_eq!(s.graph.nodes[0].edges, [first]);
    s.graph.validate(&t, 2, s.limit).unwrap();

    let mut s = Scheduler::new(s.graph, 1 << 20, None);
    let Phase::Generate { axis, h, next } = s.graph.nodes[0].phase else {
        panic!("lost deferred generator")
    };
    let x = geometry::next_direction(t.dims[axis], h, next).unwrap();
    assert_eq!(x, 2);
    let second = s.connect(0, axis, x).unwrap();
    assert_eq!(second.to, first.to);
    assert_eq!(s.graph.metrics.cache_hits, 1);
    assert_eq!(s.graph.metrics.bytes, bytes + edge as u64);
    s.graph.validate(&t, 2, s.limit).unwrap();
}

#[test]
fn paid_alternate_uses_its_reserved_slot_before_spending_proof_space() {
    let mut t = TensorF2::zero([2; 3]);
    t.bits = vec![0, 0, 1, 2];
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 3), 1 << 20, None);
    let e = s.connect(0, 0, 1).unwrap();
    let primary = vec![[1, 1, 1], [1, 2, 2]];
    let alternate = vec![[1, 1, 3], [1, 3, 2]];
    s.candidate(e.to, primary, Origin::Local).unwrap();
    let bytes = s.graph.metrics.bytes;
    s.limit = bytes as usize + LiftJob::charge(alternate.len());
    s.candidate(e.to, alternate.clone(), Origin::Device)
        .unwrap();
    assert_eq!(s.graph.metrics.bytes, bytes);
    assert_eq!(s.graph.lifts.len(), 2);
    assert_eq!(s.graph.lifts[1].slot, Some(LiftSlot::Alternate));
    assert_eq!(s.graph.lifts[1].terms, alternate);
    assert_eq!(s.overflow, 1);
    s.graph.validate(&t, 3, s.limit).unwrap();
}
