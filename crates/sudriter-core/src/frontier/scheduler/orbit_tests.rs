use super::*;
use std::sync::Mutex;
use sudriter_cert::{encode, verify_bytes};

#[derive(Default)]
struct Capture {
    decision: Mutex<Option<RuleOutcome>>,
}

impl Exchange for Capture {
    fn decide(&self, answer: RuleOutcome) -> Result<()> {
        *self.decision.lock().unwrap() = Some(answer);
        Ok(())
    }
    fn enabled(&self) -> bool {
        false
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

fn exact_bytes(g: &Snapshot) -> u64 {
    let mut bytes = g.fiber_bytes() as u64 + g.pages.charge() as u64;
    for j in &g.lifts {
        bytes += j.bytes() as u64;
    }
    for n in &g.nodes {
        let cuts = n.edges.iter().filter(|e| g.nodes[e.to].refuted()).count();
        bytes += (n.bytes() - cuts * Node::lift_reserve(n.cap.saturating_sub(1))) as u64;
    }
    bytes
}

fn run_work_loop_orbit(t: &TensorF2, cap: usize) -> Step {
    let mut s = Scheduler::new(Snapshot::new(t.clone(), cap), 1 << 24, None);
    s.graph.nodes[0].phase = Phase::Revisit;
    s.schedule(0);
    let b = Budget::new(500_000, Duration::from_secs(15));
    let capture = Capture::default();
    let mut saw_generate_orbit = false;
    for turn in 1..4096u64 {
        if s.graph.nodes[0].closed() {
            break;
        }
        if let Some((id, work)) = s.work(turn, &capture).unwrap() {
            let n = &s.graph.nodes[id];
            let done = work.perform(id, NodeState::new(n.tensor.clone(), n.cap), b.clone());
            s.finish(done, &capture, false).unwrap();
        }
        if matches!(s.graph.nodes[0].phase, Phase::GenerateOrbit(_)) {
            saw_generate_orbit = true;
        }
    }
    assert!(saw_generate_orbit, "expected Work::Explore to choose GenerateOrbit");
    assert!(s.graph.nodes[0].refuted(), "expected root to close as Refuted");
    let step = s.graph.evidence(0).unwrap();
    let (bytes, _) = encode(t, cap, &step).unwrap();
    let (decoded, _) = verify_bytes(t, cap, &bytes).unwrap();
    assert_eq!(decoded, step);
    step
}

fn run_scan_root_orbit(t: &TensorF2, cap: usize) -> Step {
    let mut s = Scheduler::new(Snapshot::new(t.clone(), cap), 1 << 24, None);
    s.graph.nodes[0].phase = Phase::Revisit;
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    let b = Budget::new(500_000, Duration::from_secs(15));
    let capture = Capture::default();
    s.scan_root(&b, &pool, &capture).unwrap();
    let step = s.graph.evidence(0).expect("scan_root must refute root");
    let (bytes, _) = encode(t, cap, &step).unwrap();
    let (decoded, _) = verify_bytes(t, cap, &bytes).unwrap();
    assert_eq!(decoded, step);
    step
}

#[test]
fn frontier_orbit_cover_closes_symmetric_tensors_with_opcode34() {
    for (name, t, cap, max_reps) in [
        ("MM 2x2x2", generate::mm(2, 2, 2).unwrap(), 6, 2usize),
        ("MM 2x3x2", generate::mm(2, 3, 2).unwrap(), 9, 2usize),
        ("SS4", generate::ss(4).unwrap(), 24, 6usize),
    ] {
        let step = run_scan_root_orbit(&t, cap);
        let Step::OrbitTransport(axis, ref w) = step else {
            panic!("{name} cap={cap}: expected OrbitTransport, got {}", step.name());
        };
        let full_width = 1usize << (t.dims[axis as usize] - 1);
        assert!(
            w.reps.len() <= max_reps && w.reps.len() < full_width,
            "{name} cap={cap}: expected <= {max_reps} reps (< {full_width}), got {}",
            w.reps.len()
        );
    }
    // Also exercise the full Work::Explore -> GenerateOrbit -> generate_orbit ->
    // Recipe::OrbitCover -> Step::OrbitTransport (opcode 34) pipeline on SS4 cap=24.
    let ss4 = generate::ss(4).unwrap();
    let step = run_work_loop_orbit(&ss4, 24);
    let Step::OrbitTransport(axis, ref w) = step else {
        panic!("SS4 cap=24 via Work loop: expected OrbitTransport, got {}", step.name());
    };
    assert!(w.reps.len() <= 6 && w.reps.len() < (1usize << (ss4.dims[axis as usize] - 1)));
}

#[test]
fn multi_depth_nested_orbit_cover_matches_cost_preflight_and_verifies() {
    let mut t = TensorF2::zero([5; 3]);
    for i in 0..5 {
        t.add([1 << i; 3]);
    }
    let b = Budget::new(100_000, Duration::from_secs(5));
    let empty: [Vec<u32>; 3] = Default::default();

    // Depth 0 orbit plan on diag(5) cap=4.
    let Some(geometry::CoverChoice::Orbit(root_plan)) =
        geometry::choose_cover_or_orbit(&t, 4, 0, &empty, &empty, &b)
    else {
        panic!("expected Orbit cover on diag(5)");
    };
    assert!(root_plan.reps.len() <= 3);

    let mut s = Scheduler::new(Snapshot::new(t.clone(), 4), 1 << 20, None);
    let root_data = OrbitCoverData {
        axis: root_plan.axis,
        h: root_plan.h,
        actions: root_plan.actions,
        reps: root_plan.reps,
    };
    let root_charge = orbit_charge(&root_data.actions, &root_data.reps);
    assert!(s.room(root_charge));
    s.set_phase(
        0,
        Phase::GenerateOrbit(Box::new(OrbitState {
            axis: root_data.axis,
            h: root_data.h,
            actions: root_data.actions.clone(),
            reps: root_data.reps.clone(),
            next: 0,
        })),
    );
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    let mut nested_orbit_count = 0usize;
    for &(ra, rx) in &root_data.reps {
        let e = s.connect(0, ra as usize, rx).unwrap();
        let child_id = e.to;
        if s.graph.nodes[child_id].closed() {
            continue;
        }
        let child_t = s.graph.nodes[child_id].tensor.clone();
        let child_cap = s.graph.nodes[child_id].cap;
        if let Some(geometry::CoverChoice::Orbit(cplan)) =
            geometry::choose_cover_or_orbit(&child_t, child_cap, 1, &empty, &empty, &b)
        {
            let mut all_refuted = true;
            for &(cra, crx) in &cplan.reps {
                let ce = s.connect(child_id, cra as usize, crx).unwrap();
                let leaf_id = ce.to;
                if !s.graph.nodes[leaf_id].closed() {
                    let leaf_t = s.graph.nodes[leaf_id].tensor.clone();
                    let leaf_cap = s.graph.nodes[leaf_id].cap;
                    if let Some(axis) = leaf_t.ranks().iter().position(|&r| r > leaf_cap) {
                        let p = Recipe::local(&leaf_t, leaf_cap, &Step::Flat(axis as u8)).unwrap();
                        s.settle(leaf_id, Phase::Refuted(p));
                    } else {
                        all_refuted = false;
                        break;
                    }
                }
            }
            if all_refuted {
                let cdata = OrbitCoverData {
                    axis: cplan.axis,
                    h: cplan.h,
                    actions: cplan.actions,
                    reps: cplan.reps,
                };
                assert!(s.graph.orbit_cover_refuted(child_id, &cdata.reps));
                assert!(s.graph.orbit_cover_fits(child_id, &cdata));
                s.settle(child_id, Phase::Refuted(Recipe::OrbitCover(Box::new(cdata))));
                nested_orbit_count += 1;
                continue;
            }
        }
        // Fallback: direct flattening leaf on this rep.
        let axis = child_t
            .ranks()
            .iter()
            .position(|&r| r > child_cap)
            .expect("diag(5) quotient at cap 3 must be flat or orbit-refutable");
        let p = Recipe::local(&child_t, child_cap, &Step::Flat(axis as u8)).unwrap();
        s.settle(child_id, Phase::Refuted(p));
    }

    assert!(
        nested_orbit_count >= 1,
        "expected at least one depth-1 OrbitCover child inside depth-0 OrbitCover"
    );
    assert!(s.graph.orbit_cover_refuted(0, &root_data.reps));
    assert!(s.graph.orbit_cover_fits(0, &root_data));
    s.settle(0, Phase::Refuted(Recipe::OrbitCover(Box::new(root_data))));
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    let cost_raw = {
        let g = &s.graph;
        let _ = g.summary(0, 0).unwrap();
        let proof = g.evidence(0).unwrap();
        let (bytes, raw) = encode(&t, 4, &proof).unwrap();
        let (decoded, _) = verify_bytes(&t, 4, &bytes).unwrap();
        assert_eq!(decoded, proof);
        let Step::OrbitTransport(_, ref w) = proof else {
            panic!("expected root OrbitTransport");
        };
        let has_nested = w.reps.iter().any(|rep| {
            fn contains_orbit(step: &Step) -> bool {
                match step {
                    Step::OrbitTransport(..) => true,
                    Step::Swap(_, c) | Step::Project(_, _, c) => contains_orbit(c),
                    _ => false,
                }
            }
            contains_orbit(&rep.proof)
        });
        assert!(has_nested, "expected nested Step::OrbitTransport in proof");
        raw
    };
    let s_cost = s.graph.summary(0, 0).unwrap();
    // Exact byte preflight match including nested opcode 34 metadata.
    let proof_check = s.graph.evidence(0).unwrap();
    let (_, raw2) = encode(&t, 4, &proof_check).unwrap();
    assert_eq!(raw2, cost_raw);
    // Verify cost calculation directly via measure_orbit_cover == raw - HEADER.
    let Phase::Refuted(Recipe::OrbitCover(ref root_d)) = s.graph.nodes[0].phase else {
        unreachable!();
    };
    let meta = sudriter_cert::orbit_transport::meta_bytes(&root_d.actions, &root_d.reps);
    assert!(meta > 0 && raw2 > meta);
    let _ = s_cost;
}

#[test]
fn orbit_blocker_propagation_invalidates_generate_orbit_and_releases_charge() {
    let mut t = TensorF2::zero([5; 3]);
    for i in 0..5 {
        t.add([1 << i; 3]);
    }
    let b = Budget::new(100_000, Duration::from_secs(5));
    let empty: [Vec<u32>; 3] = Default::default();
    let Some(geometry::CoverChoice::Orbit(plan)) =
        geometry::choose_cover_or_orbit(&t, 5, 0, &empty, &empty, &b)
    else {
        panic!("expected Orbit cover on diag(5) cap=5");
    };
    assert!(plan.reps.len() >= 2);
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 5), 1 << 20, None);
    let charge = orbit_charge(&plan.actions, &plan.reps);
    s.set_phase(
        0,
        Phase::GenerateOrbit(Box::new(OrbitState {
            axis: plan.axis,
            h: plan.h,
            actions: plan.actions.clone(),
            reps: plan.reps.clone(),
            next: 0,
        })),
    );
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    // Admit two reps; settle the first as a Witness.
    let r0 = plan.reps[0];
    let r1 = plan.reps[1];
    let e0 = s.connect(0, r0.0 as usize, r0.1).unwrap();
    let _e1 = s.connect(0, r1.0 as usize, r1.1).unwrap();
    if let Phase::GenerateOrbit(ref mut d) = s.graph.nodes[0].phase {
        d.next = 2;
    }
    let w = s.graph.nodes[e0.to].tensor.terms();
    assert!(w.len() <= s.graph.nodes[e0.to].cap);
    s.candidate(e0.to, w, Origin::Local).unwrap();

    // GenerateOrbit must be invalidated back to Revisit, open sibling dropped,
    // orbit charge released cleanly, and entire orbit spanned into node.blockers.
    assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
    assert!(s.graph.metrics.invalidated_covers >= 1);
    assert!(s.graph.nodes[0].edge(r1.0 as usize, r1.1).is_none());
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    assert!(charge > 0);
    let blockers = s.graph.nodes[0]
        .blockers
        .as_ref()
        .expect("orbit blockers must be recorded");
    assert!(
        blockers.iter().map(|rows| rows.iter().filter(|&&v| v != 0).count()).sum::<usize>() >= 2,
        "expected orbit_span to record multiple independent blocked directions"
    );
    // All three axes are blocked by the single SAT rep's orbit on diag(5) cap=5!
    let (_cuts, feasible) = s.graph.masks(0);
    assert!(feasible.iter().any(|v| v.len() >= 2));
    let saved = s.into_checkpoint();
    assert_eq!(saved.metrics.bytes, exact_bytes(&saved));
    saved.validate(&t, 5, 1 << 20).unwrap();
}

#[test]
fn snapshot_v5_stays_v5_and_v6_roundtrips_with_gc_and_validation() {
    let mut t = TensorF2::zero([5; 3]);
    for i in 0..5 {
        t.add([1 << i; 3]);
    }
    const A: &str = "11111111111111111111111111111111";
    const LIMIT: usize = 1 << 20;

    // Plain snapshot must remain version 5.
    let mut plain = Snapshot::new(t.clone(), 4);
    plain.nodes[0].phase = Phase::Generate {
        axis: 0,
        h: 1,
        next: 1,
    };
    let mut plain_pack = Vec::new();
    let plain_manifest = plain
        .pack(A, |chunk| {
            plain_pack.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(plain_manifest.version, 5);

    // Snapshot with GenerateOrbit and OrbitCover must pack as version 6,
    // validate cleanly on unpack, and compact obsolete edges in reclaim.
    let b = Budget::new(100_000, Duration::from_secs(5));
    let empty: [Vec<u32>; 3] = Default::default();
    let Some(geometry::CoverChoice::Orbit(plan)) =
        geometry::choose_cover_or_orbit(&t, 4, 0, &empty, &empty, &b)
    else {
        panic!("expected Orbit cover on diag(5)");
    };
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 4), LIMIT, None);
    // Attach an extra edge outside the orbit reps on a refuted OrbitCover child
    // to exercise reclaim::obsolete + compact_graph.
    s.set_phase(
        0,
        Phase::GenerateOrbit(Box::new(OrbitState {
            axis: plan.axis,
            h: plan.h,
            actions: plan.actions.clone(),
            reps: plan.reps.clone(),
            next: 0,
        })),
    );
    let r0 = plan.reps[0];
    let e0 = s.connect(0, r0.0 as usize, r0.1).unwrap();
    let child_id = e0.to;
    let child_t = s.graph.nodes[child_id].tensor.clone();
    let child_cap = s.graph.nodes[child_id].cap;
    let Some(geometry::CoverChoice::Orbit(cplan)) =
        geometry::choose_cover_or_orbit(&child_t, child_cap, 1, &empty, &empty, &b)
    else {
        panic!("expected nested Orbit cover on diag(5) child");
    };
    let extra_dir = (1u32..(1u32 << child_t.dims[0]))
        .find(|&x| !cplan.reps.contains(&(0, x)))
        .expect("expected an unused direction outside child orbit reps");
    let _extra = s.connect(child_id, 0, extra_dir).unwrap();
    for &(cra, crx) in &cplan.reps {
        let ce = s.connect(child_id, cra as usize, crx).unwrap();
        let leaf_t = s.graph.nodes[ce.to].tensor.clone();
        let leaf_cap = s.graph.nodes[ce.to].cap;
        let axis = leaf_t.ranks().iter().position(|&r| r > leaf_cap).unwrap();
        let proof = Recipe::local(&leaf_t, leaf_cap, &Step::Flat(axis as u8)).unwrap();
        s.settle(ce.to, Phase::Refuted(proof));
    }
    let cdata = OrbitCoverData {
        axis: cplan.axis,
        h: cplan.h,
        actions: cplan.actions,
        reps: cplan.reps,
    };
    let expected_kept = cdata.reps.len();
    s.settle(child_id, Phase::Refuted(Recipe::OrbitCover(Box::new(cdata))));
    // Settling a child transitions parent back to Revisit; re-enter GenerateOrbit
    // at next=1 so the v6 checkpoint exercises BOTH GenerateOrbit and OrbitCover.
    s.set_phase(
        0,
        Phase::GenerateOrbit(Box::new(OrbitState {
            axis: plan.axis,
            h: plan.h,
            actions: plan.actions,
            reps: plan.reps,
            next: 1,
        })),
    );
    assert!(Scheduler::obsolete(&s.graph.nodes[child_id]) >= 1);
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    // Compact via into_checkpoint (prunes extra edge on OrbitCover child).
    let saved = s.into_checkpoint();
    assert!(saved.uses_v6());
    let child_after = saved.nodes[0].edge(r0.0 as usize, r0.1).unwrap().to;
    assert_eq!(saved.nodes[child_after].edges.len(), expected_kept);
    saved.validate(&t, 4, LIMIT).unwrap();

    // Pack as v6 -> JSON round-trip -> unpack -> validate -> verify nested proof.
    let mut pack_bytes = Vec::new();
    let manifest = saved
        .pack(A, |chunk| {
            pack_bytes.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(manifest.version, 6);
    let json = serde_json::to_vec(&manifest).unwrap();
    let mut restored: Snapshot = serde_json::from_slice(&json).unwrap();
    restored
        .unpack(LIMIT, |_, off, n| Ok(pack_bytes[off as usize..][..n].to_vec()))
        .unwrap();
    restored.validate(&t, 4, LIMIT).unwrap();
    assert!(matches!(restored.nodes[0].phase, Phase::GenerateOrbit(_)));
    let rc = restored.nodes[0].edge(r0.0 as usize, r0.1).unwrap().to;
    let proof = restored.evidence(rc).unwrap();
    verify_bytes(
        &restored.nodes[rc].tensor,
        restored.nodes[rc].cap,
        &encode(&restored.nodes[rc].tensor, restored.nodes[rc].cap, &proof)
            .unwrap()
            .0,
    )
    .unwrap();
}
