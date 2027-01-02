use super::*;
use std::sync::Mutex;
use sudriter_cert::{
    encode,
    orbit_transport::Action,
    subspace_conflict::{BlockMap, Conclusion, TreeNode, pack_conclusion, rref_basis},
    verify_bytes,
};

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
        let edge_cuts = n.edges.iter().filter(|e| g.nodes[e.to].refuted()).count();
        bytes += (n.bytes() - edge_cuts * Node::lift_reserve(n.cap.saturating_sub(1))) as u64;
    }
    bytes
}

fn exact_exclusions(g: &Snapshot) -> u64 {
    let mut cuts = 0u64;
    for n in &g.nodes {
        cuts += n.edges.iter().filter(|e| g.nodes[e.to].refuted()).count() as u64;
        cuts += n
            .branch_edges()
            .iter()
            .filter(|b| g.nodes[b.to].refuted())
            .count() as u64;
    }
    cuts
}

fn diag3() -> TensorF2 {
    let mut t = TensorF2::zero([3; 3]);
    for i in 0..3 {
        t.add([1 << i; 3]);
    }
    t
}

#[test]
fn mode_a_split_closes_when_1d_axes_are_blocked_and_emits_opcode36() {
    let t = diag3();
    let cap = 2;
    let b = Budget::new(100_000, Duration::from_secs(5));
    // All 1D axes blocked in blockers => choose_cover returns None.
    let blocked: [Vec<u32>; 3] = std::array::from_fn(|_| vec![1, 2, 4]);
    let empty: [Vec<u32>; 3] = Default::default();
    assert!(geometry::choose_cover(&t, cap, &empty, &blocked).is_none());

    let plan = geometry::choose_subspace_split(&t, cap, 0, true, &blocked, &[], &[], &b)
        .expect("expected Mode A subspace split when 1D axes are blocked");
    assert!(plan.phi.is_none(), "diag(3) has no Mode B block map > cap");
    assert!(!plan.candidates.is_empty());

    let mut s = Scheduler::new(Snapshot::new(t.clone(), cap), 1 << 20, None);
    s.set_phase(0, Phase::GenerateSplit(Box::new(plan)));
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    s.schedule(0);

    let capture = Capture::default();
    for turn in 1..256u64 {
        if s.graph.nodes[0].closed() {
            break;
        }
        if let Some((id, work)) = s.work(turn, &capture).unwrap() {
            let n = &s.graph.nodes[id];
            let done = work.perform(id, NodeState::new(n.tensor.clone(), n.cap), b.clone());
            s.finish(done, &capture, false).unwrap();
        }
    }

    assert!(s.graph.nodes[0].refuted(), "expected root refuted via Split");
    assert!(matches!(s.graph.nodes[0].phase, Phase::Refuted(Recipe::Split(_))));
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    assert_eq!(s.graph.metrics.exclusions, exact_exclusions(&s.graph));

    let step = s.graph.evidence(0).unwrap();
    assert_eq!(step.name(), "SubspaceConflict");
    let raw = sudriter_cert::checkpoint_steps(&step).unwrap();
    assert_eq!(raw[0], 36);
    let (bytes, _) = encode(&t, cap, &step).unwrap();
    let (decoded, _) = verify_bytes(&t, cap, &bytes).unwrap();
    assert_eq!(decoded, step);
}

#[test]
fn mode_b_split_settles_early_cancels_extra_open_branch_and_verifies_opcode36() {
    // Wrap canonical MM 2x2x2 as a non-root child (row 0 = zero slice) so settling it early
    // exercises cancel() on the 4th open branch and into_checkpoint() GC (4 -> 3).
    let t = geometry::normalize(generate::mm(2, 2, 2).unwrap()).0;
    let cap = 4;
    let phi = BlockMapWire {
        p: 2,
        q: 2,
        phi: vec![1, 2, 4, 8],
    };
    let mk_key = |x: u32, y: u32| BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[x, y]),
        delta: 2,
    };
    // First 3 reps suffice for HighCostTree on MM 2x2x2 cap=4; 4th rep stays open and must cancel.
    let cands = vec![mk_key(6, 9), mk_key(7, 14), mk_key(11, 13), mk_key(1, 2)];
    let mut root_t = TensorF2::zero([5, 4, 4]);
    for (i, &bits) in t.bits.iter().enumerate() {
        root_t.bits[4 + i] = bits;
    }
    let mut s = Scheduler::new(Snapshot::new(root_t.clone(), 5), 1 << 20, None);
    s.set_phase(0, Phase::Revisit);
    let root_key = BranchKey::Subspace {
        axis: 0,
        basis: vec![1],
        delta: 1,
    };
    let cid = s.connect_branch(0, root_key).unwrap();
    assert_eq!(s.graph.nodes[cid].tensor, t);
    s.set_phase(
        cid,
        Phase::GenerateSplit(Box::new(SubspaceSplitState {
            axis: 0,
            actions: vec![],
            phi: Some(phi),
            candidates: cands.clone(),
            next: 0,
        })),
    );
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    // Admit all 4 branches (including the 4th open dummy branch).
    let mut ids = Vec::new();
    for k in &cands {
        ids.push(s.connect_branch(cid, k.clone()).unwrap());
    }
    if let Phase::GenerateSplit(ref mut d) = s.graph.nodes[cid].phase {
        d.next = cands.len();
    }
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    assert_eq!(s.graph.metrics.exclusions, exact_exclusions(&s.graph));
    s.graph.validate(&root_t, 5, 1 << 20).unwrap();

    // Refute only the first 3 branches; leave the 4th open.
    for &id in &ids[..3] {
        let n = &s.graph.nodes[id];
        let p = Recipe::local(&n.tensor, n.cap, &Step::Flat(1)).unwrap();
        s.settle(id, Phase::Refuted(p));
    }
    assert!(!s.graph.nodes[ids[3]].closed());
    assert_eq!(s.links[ids[3]].live, 1);
    assert!(s.try_close_split(cid));
    assert!(matches!(s.graph.nodes[cid].phase, Phase::Refuted(Recipe::Split(_))));
    assert_eq!(s.links[ids[3]].live, 0, "4th open branch must be cancelled on early settlement");
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    assert_eq!(s.graph.metrics.exclusions, exact_exclusions(&s.graph));

    let Phase::Refuted(Recipe::Split(ref r)) = s.graph.nodes[cid].phase else {
        unreachable!()
    };
    assert_eq!(r.reps.len(), 3);
    assert!(!r.reps.contains(&cands[3]));

    let step = s.graph.evidence(cid).unwrap();
    let raw = sudriter_cert::checkpoint_steps(&step).unwrap();
    assert_eq!(raw[0], 36);
    let (bytes, _) = encode(&t, cap, &step).unwrap();
    let (decoded, _) = verify_bytes(&t, cap, &bytes).unwrap();
    assert_eq!(decoded, step);

    // Compacting removes the unused 4th open branch and keeps the verified Recipe::Split.
    let saved = s.into_checkpoint();
    let saved_cid = saved.nodes[0].branch_edges()[0].to;
    assert_eq!(saved.nodes[saved_cid].branch_edges().len(), 3);
    assert_eq!(saved.metrics.bytes, exact_bytes(&saved));
    assert_eq!(saved.metrics.exclusions, exact_exclusions(&saved));
    saved.validate(&root_t, 5, 1 << 20).unwrap();
    verify_bytes(
        &t,
        cap,
        &encode(&t, cap, &saved.evidence(saved_cid).unwrap()).unwrap().0,
    )
    .unwrap();
}

#[test]
fn subspace_branch_shares_index_with_1d_edge_and_charges_zero_lift_reserve() {
    let t = diag3();
    let key_1d = BranchKey::Subspace {
        axis: 0,
        basis: vec![1],
        delta: 1,
    };

    // Order 1: 1D edge first, then subspace branch.
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 2), 1 << 20, None);
    s.set_phase(0, Phase::Revisit);
    let e = s.connect(0, 0, 1).unwrap();
    let bytes_before = s.graph.metrics.bytes;
    let b_id = s.connect_branch(0, key_1d.clone()).unwrap();
    assert_eq!(b_id, e.to);
    assert_eq!(s.graph.metrics.cache_hits, 1);
    let delta = s.graph.metrics.bytes - bytes_before;
    assert_eq!(delta, (24 + Node::branch_edge_bytes(&key_1d)) as u64);
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    s.graph.validate(&t, 2, 1 << 20).unwrap();

    // Order 2: subspace branch first, then 1D edge.
    let mut s2 = Scheduler::new(Snapshot::new(t.clone(), 2), 1 << 20, None);
    s2.set_phase(0, Phase::Revisit);
    let b_id2 = s2.connect_branch(0, key_1d.clone()).unwrap();
    let bytes_before2 = s2.graph.metrics.bytes;
    let e2 = s2.connect(0, 0, 1).unwrap();
    assert_eq!(e2.to, b_id2);
    assert_eq!(s2.graph.metrics.cache_hits, 1);
    assert_eq!(s2.graph.metrics.bytes - bytes_before2, Node::edge_bytes(1) as u64);
    assert_eq!(s2.graph.metrics.bytes, exact_bytes(&s2.graph));
    s2.graph.validate(&t, 2, 1 << 20).unwrap();

    // Refuting the shared node credits lift_reserve exactly once (for the 1D edge only).
    let n = &s2.graph.nodes[b_id2];
    let p = Recipe::local(&n.tensor, n.cap, &Step::Flat(0)).unwrap();
    s2.settle(b_id2, Phase::Refuted(p));
    assert_eq!(s2.graph.metrics.bytes, exact_bytes(&s2.graph));
    assert_eq!(s2.graph.metrics.exclusions, 2);
    s2.graph.validate(&t, 2, 1 << 20).unwrap();
}

#[test]
fn snapshot_v5_v6_preserved_legacy_v6_decodes_and_v7_roundtrips_with_gc() {
    const A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const LIMIT: usize = 1 << 20;

    // 1. Plain snapshot stays version 5 with format == 0.
    let t = diag3();
    let mut plain = Snapshot::new(t.clone(), 2);
    plain.nodes[0].phase = Phase::Generate {
        axis: 0,
        h: 1,
        next: 1,
    };
    let mut p_bytes = Vec::new();
    let p_manifest = plain
        .pack(A, |chunk| {
            p_bytes.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(p_manifest.version, 5);
    assert!(!serde_json::to_string(&p_manifest).unwrap().contains("\"format\""));
    let mut p_back: Snapshot = serde_json::from_slice(&serde_json::to_vec(&p_manifest).unwrap()).unwrap();
    p_back.unpack(LIMIT, |_, off, n| Ok(p_bytes[off as usize..][..n].to_vec())).unwrap();
    assert!(p_back.nodes[0].branches.is_none());
    p_back.validate(&t, 2, LIMIT).unwrap();

    // 2. Orbit snapshot stays version 6 with format == 0.
    let mut d5 = TensorF2::zero([5; 3]);
    for i in 0..5 {
        d5.add([1 << i; 3]);
    }
    let b = Budget::new(100_000, Duration::from_secs(5));
    let empty: [Vec<u32>; 3] = Default::default();
    let Some(geometry::CoverChoice::Orbit(oplan)) =
        geometry::choose_cover_or_orbit(&d5, 4, 0, &empty, &empty, &b)
    else {
        panic!("expected Orbit cover on diag(5)");
    };
    let mut v6 = Snapshot::new(d5.clone(), 4);
    v6.nodes[0].phase = Phase::GenerateOrbit(Box::new(OrbitState {
        axis: oplan.axis,
        h: oplan.h,
        actions: oplan.actions,
        reps: oplan.reps,
        next: 0,
    }));
    v6.metrics.bytes = v6.nodes[0].bytes() as u64;
    let mut v6_bytes = Vec::new();
    let v6_manifest = v6
        .pack(A, |chunk| {
            v6_bytes.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(v6_manifest.version, 6);
    let mut v6_back: Snapshot = serde_json::from_slice(&serde_json::to_vec(&v6_manifest).unwrap()).unwrap();
    v6_back.unpack(LIMIT, |_, off, n| Ok(v6_bytes[off as usize..][..n].to_vec())).unwrap();
    v6_back.validate(&d5, 4, LIMIT).unwrap();

    // 3. Build a v7 snapshot with BOTH GenerateSplit (root) and Recipe::Split (child),
    //    plus an extra obsolete BranchEdge and 1D Edge on the closed child.
    let m222 = geometry::normalize(generate::mm(2, 2, 2).unwrap()).0;
    let mut root_t = TensorF2::zero([5, 4, 4]);
    for (i, &bits) in m222.bits.iter().enumerate() {
        root_t.bits[4 + i] = bits;
    }
    let mut s = Scheduler::new(Snapshot::new(root_t.clone(), 5), LIMIT, None);
    let root_key = BranchKey::Subspace {
        axis: 0,
        basis: vec![1],
        delta: 1,
    };
    let child_id = s.connect_branch(0, root_key.clone()).unwrap();
    assert_eq!(s.graph.nodes[child_id].tensor, m222);
    assert_eq!(s.graph.nodes[child_id].cap, 4);

    let phi = BlockMap {
        p: 2,
        q: 2,
        phi: vec![1, 2, 4, 8],
    };
    let mk_key = |x: u32, y: u32| BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[x, y]),
        delta: 2,
    };
    let reps = vec![mk_key(6, 9), mk_key(7, 14), mk_key(11, 13)];
    let extra_branch = mk_key(1, 2);
    let mut leaf_ids = Vec::new();
    for k in &reps {
        let lid = s.connect_branch(child_id, k.clone()).unwrap();
        let ln = &s.graph.nodes[lid];
        let p = Recipe::local(&ln.tensor, ln.cap, &Step::Flat(1)).unwrap();
        s.settle(lid, Phase::Refuted(p));
        leaf_ids.push(lid);
    }
    // Add obsolete branch + obsolete 1D edge on closed child_id.
    let _extra_b = s.connect_branch(child_id, extra_branch).unwrap();
    let _extra_e = s.connect(child_id, 0, 1).unwrap();
    let conclusion_bytes = pack_conclusion(&Conclusion::HighCostTree {
        phi,
        nodes: vec![
            TreeNode::Branch { v: 6 },
            TreeNode::CliqueCover {
                cliques: vec![vec![7, 14], vec![11, 13]],
            },
            TreeNode::CliqueCover {
                cliques: vec![vec![9], vec![7, 14], vec![11, 13]],
            },
        ],
    })
    .unwrap();
    s.settle(
        child_id,
        Phase::Refuted(Recipe::Split(Box::new(SubspaceConflictRecipe {
            axis: 0,
            actions: vec![],
            reps: reps.clone(),
            conclusion_bytes: conclusion_bytes.clone(),
        }))),
    );
    s.set_phase(
        0,
        Phase::GenerateSplit(Box::new(SubspaceSplitState {
            axis: 0,
            actions: vec![],
            phi: None,
            candidates: vec![root_key.clone()],
            next: 1,
        })),
    );
    assert!(Scheduler::obsolete(&s.graph.nodes[child_id]) >= 2);
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));

    let saved = s.into_checkpoint();
    assert!(saved.uses_v7());
    let cid = saved.nodes[0].branch(&root_key).unwrap().to;
    assert_eq!(saved.nodes[cid].branch_edges().len(), 3);
    assert!(saved.nodes[cid].edges.is_empty());
    saved.validate(&root_t, 5, LIMIT).unwrap();

    // Pack as v7 -> JSON -> unpack -> validate -> verify opcode 36 child proof.
    let mut v7_pack = Vec::new();
    let v7_manifest = saved
        .pack(A, |chunk| {
            v7_pack.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(v7_manifest.version, 7);
    let json = serde_json::to_vec(&v7_manifest).unwrap();
    let mut v7_restored: Snapshot = serde_json::from_slice(&json).unwrap();
    v7_restored
        .unpack(LIMIT, |_, off, n| Ok(v7_pack[off as usize..][..n].to_vec()))
        .unwrap();
    v7_restored.validate(&root_t, 5, LIMIT).unwrap();
    let rcid = v7_restored.nodes[0].branch(&root_key).unwrap().to;
    let proof = v7_restored.evidence(rcid).unwrap();
    assert_eq!(proof.name(), "SubspaceConflict");
    verify_bytes(&m222, 4, &encode(&m222, 4, &proof).unwrap().0).unwrap();

    // 4. Negative Snapshot::validate checks.
    let mut bad = v7_restored.clone();
    if let Phase::Refuted(Recipe::Split(ref mut r)) = bad.nodes[rcid].phase {
        r.conclusion_bytes[0] ^= 0xFF;
    }
    assert!(bad.validate(&root_t, 5, LIMIT).is_err());

    let mut bad_action = v7_restored.clone();
    if let Phase::GenerateSplit(ref mut d) = bad_action.nodes[0].phase {
        d.actions.push(Action {
            perm: [0, 1, 2],
            rows: [vec![1, 1, 1, 1, 1], vec![1, 2, 4, 8], vec![1, 2, 4, 8]],
        });
    }
    assert!(bad_action.validate(&root_t, 5, LIMIT).is_err());

    let mut bad_delta = v7_restored.clone();
    if let Some(ref mut br) = bad_delta.nodes[0].branches
        && let BranchKey::Subspace { ref mut delta, .. } = br[0].key
    {
        *delta = 0;
    }
    assert!(bad_delta.validate(&root_t, 5, LIMIT).is_err());

    // 5. Mixed v6 -> v7 fork reuse: unpack v6 closed block, add GenerateSplit, re-pack as v7!
    let mut v6_fork = v6_manifest;
    v6_fork.unpack(LIMIT, |id, off, n| {
        assert_eq!(id, A);
        Ok(v6_bytes[off as usize..][..n].to_vec())
    }).unwrap();
    let old_b = v6_fork.nodes[0].bytes();
    v6_fork.nodes[0].phase = Phase::GenerateSplit(Box::new(SubspaceSplitState {
        axis: 0,
        actions: vec![],
        phi: None,
        candidates: vec![BranchKey::Subspace {
            axis: 0,
            basis: vec![1],
            delta: 1,
        }],
        next: 0,
    }));
    let new_b = v6_fork.nodes[0].bytes();
    v6_fork.metrics.bytes = v6_fork.metrics.bytes + new_b as u64 - old_b as u64;
    let mut b_pack = Vec::new();
    let mixed = v6_fork
        .pack(B, |chunk| {
            b_pack.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(mixed.version, 7);
    let mut mixed_back: Snapshot = serde_json::from_slice(&serde_json::to_vec(&mixed).unwrap()).unwrap();
    mixed_back
        .unpack(LIMIT, |id, off, n| {
            let src = if id == A { &v6_bytes } else { &b_pack };
            Ok(src[off as usize..][..n].to_vec())
        })
        .unwrap();
    mixed_back.validate(&d5, 4, LIMIT).unwrap();
}

#[test]
fn v7_dropping_v7_nodes_keeps_version_7_for_sealed_format1_closed_blocks() {
    const A: &str = "cccccccccccccccccccccccccccccccc";
    const B: &str = "dddddddddddddddddddddddddddddddd";
    const LIMIT: usize = 1 << 20;

    let t = diag3();
    let mut s = Scheduler::new(Snapshot::new(t.clone(), 2), LIMIT, None);
    s.set_phase(0, Phase::Revisit);
    let e = s.connect(0, 0, 1).unwrap();
    let leaf_t = s.graph.nodes[e.to].tensor.clone();
    let leaf_cap = s.graph.nodes[e.to].cap;
    let proof = Recipe::local(&leaf_t, leaf_cap, &Step::Flat(0)).unwrap();
    s.settle(e.to, Phase::Refuted(proof));
    s.set_phase(
        0,
        Phase::GenerateSplit(Box::new(SubspaceSplitState {
            axis: 0,
            actions: vec![],
            phi: None,
            candidates: vec![BranchKey::Subspace {
                axis: 0,
                basis: vec![2],
                delta: 1,
            }],
            next: 0,
        })),
    );
    let g = s.into_checkpoint();
    assert!(g.uses_v7());
    g.validate(&t, 2, LIMIT).unwrap();

    // First pack writes both Open and sealed Closed blocks with format = 1 (version = 7).
    let mut pack_a = Vec::new();
    let manifest_a = g
        .pack(A, |chunk| {
            pack_a.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(manifest_a.version, 7);

    // Resume and clear the only v7 node (GenerateSplit -> Waiting), keeping sealed format = 1 leaf.
    let mut resumed: Snapshot =
        serde_json::from_slice(&serde_json::to_vec(&manifest_a).unwrap()).unwrap();
    resumed
        .unpack(LIMIT, |id, off, n| {
            assert_eq!(id, A);
            Ok(pack_a[off as usize..][..n].to_vec())
        })
        .unwrap();
    let old_b = resumed.nodes[0].bytes();
    resumed.nodes[0].phase = Phase::Waiting;
    let new_b = resumed.nodes[0].bytes();
    resumed.metrics.bytes = resumed.metrics.bytes + new_b as u64 - old_b as u64;
    assert!(!resumed.uses_v7());
    resumed.validate(&t, 2, LIMIT).unwrap();

    // Second pack carries forward the sealed format = 1 block, so manifest MUST stay version 7.
    let mut pack_b = Vec::new();
    let manifest_b = resumed
        .pack(B, |chunk| {
            pack_b.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(manifest_b.version, 7);

    let mut back: Snapshot =
        serde_json::from_slice(&serde_json::to_vec(&manifest_b).unwrap()).unwrap();
    back.unpack(LIMIT, |id, off, n| {
        let src = if id == A { &pack_a } else { &pack_b };
        Ok(src[off as usize..][..n].to_vec())
    })
    .unwrap();
    back.validate(&t, 2, LIMIT).unwrap();
}

#[test]
fn feasible_branch_invalidates_dead_mode_b_and_mode_a_plans_preserving_bytes() {
    // Mode B invalidation: on MM 2x2x2 cap=4 with phi=2x2 (F=8, deficit=4):
    //   c0 = span(2,4,8), delta=2 (annihilator E_11 => [1,4,4], rank 2 <= 2 Witness! Covers 6 with u=1)
    //   c1 = span(7,9),   delta=1 (u=0 on {7,9,14})
    //   c2 = span(11,1),  delta=1 (u=0 on {11})
    //   c3 = span(13,1),  delta=1 (u=0 on {13})
    // Together: H_phi = {6} with u[6]=1 => ub = 1 < 4 (optimistically closes!).
    // Once c0 turns Witness, u[6] = 4 >= deficit => dead plan, invalidated to Revisit!
    let m222 = generate::mm(2, 2, 2).unwrap();
    let cap = 4;
    let c0_key = BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[2, 4, 8]),
        delta: 2,
    };
    let c1_key = BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[7, 9]),
        delta: 1,
    };
    let c2_key = BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[11, 1]),
        delta: 1,
    };
    let c3_key = BranchKey::Subspace {
        axis: 0,
        basis: rref_basis(4, &[13, 1]),
        delta: 1,
    };
    let cands = vec![c0_key.clone(), c1_key.clone(), c2_key.clone(), c3_key.clone()];
    let phi = BlockMapWire {
        p: 2,
        q: 2,
        phi: vec![1, 2, 4, 8],
    };
    let metas: Vec<_> = cands.iter().map(|k| k.rep_meta(cap).unwrap()).collect();
    assert!(rules::subspace_conflict::can_close_mode_b_optimistic(
        &m222,
        cap,
        0,
        &[],
        &phi.to_cert(),
        &metas
    ));
    let mut s = Scheduler::new(Snapshot::new(m222.clone(), cap), 1 << 20, None);
    s.set_phase(
        0,
        Phase::GenerateSplit(Box::new(SubspaceSplitState {
            axis: 0,
            actions: vec![],
            phi: Some(phi),
            candidates: cands,
            next: 4,
        })),
    );
    let b0 = s.connect_branch(0, c0_key.clone()).unwrap();
    let _b1 = s.connect_branch(0, c1_key.clone()).unwrap();
    let _b2 = s.connect_branch(0, c2_key.clone()).unwrap();
    let _b3 = s.connect_branch(0, c3_key.clone()).unwrap();
    let wb = s.graph.nodes[b0].tensor.terms();
    assert_eq!(wb.len(), 2);
    s.candidate(b0, wb, Origin::Local).unwrap();
    assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
    assert!(s.graph.nodes[0].branch(&c0_key).is_some(), "keep Witness branch");
    assert!(s.graph.nodes[0].branch(&c1_key).is_none(), "drop open sibling 1");
    assert!(s.graph.nodes[0].branch(&c2_key).is_none(), "drop open sibling 2");
    assert!(s.graph.nodes[0].branch(&c3_key).is_none(), "drop open sibling 3");
    assert_eq!(s.graph.metrics.bytes, exact_bytes(&s.graph));
    s.into_checkpoint().validate(&m222, cap, 1 << 20).unwrap();

    // Mode A invalidation on diag(3) cap=3: quotient by vec![1] has 2 terms (Witness),
    // while quotient by vec![3] produces a distinct tensor (3 terms, stays Open and gets dropped).
    let d3 = diag3();
    let mut sm = Scheduler::new(Snapshot::new(d3.clone(), 3), 1 << 20, None);
    let k0 = BranchKey::Subspace {
        axis: 0,
        basis: vec![1],
        delta: 1,
    };
    let k1 = BranchKey::Subspace {
        axis: 0,
        basis: vec![3],
        delta: 1,
    };
    sm.set_phase(
        0,
        Phase::GenerateSplit(Box::new(SubspaceSplitState {
            axis: 0,
            actions: vec![],
            phi: None,
            candidates: vec![k0.clone(), k1.clone()],
            next: 2,
        })),
    );
    let c0 = sm.connect_branch(0, k0.clone()).unwrap();
    let _c1 = sm.connect_branch(0, k1.clone()).unwrap();
    let w = sm.graph.nodes[c0].tensor.terms();
    assert!(w.len() <= sm.graph.nodes[c0].cap);
    sm.candidate(c0, w, Origin::Local).unwrap();
    assert!(matches!(sm.graph.nodes[0].phase, Phase::Revisit));
    assert!(sm.graph.nodes[0].branch(&k0).is_some(), "keep Witness branch");
    assert!(sm.graph.nodes[0].branch(&k1).is_none(), "drop open sibling");
    assert_eq!(sm.graph.metrics.bytes, exact_bytes(&sm.graph));
    sm.into_checkpoint().validate(&d3, 3, 1 << 20).unwrap();
}

#[test]
fn choose_subspace_split_selects_compact_mode_b_on_mm234_and_mm333() {
    let b = Budget::new(500_000, Duration::from_secs(5));

    // MM 2x3x4 cap=19 with axes A & C blocked in blockers (1D rk-2 infeasible? No: all units blocked).
    let m234 = generate::mm(2, 3, 4).unwrap();
    let blocked_ac: [Vec<u32>; 3] = [
        (0..6).map(|i| 1u32 << i).collect(),
        vec![],
        (0..8).map(|i| 1u32 << i).collect(),
    ];
    let split_234 =
        geometry::choose_subspace_split(&m234, 19, 0, false, &blocked_ac, &[], &[], &b)
            .expect("expected compact Mode B split on MM 2x3x4 cap=19");
    assert_eq!(split_234.axis, 0);
    assert!(split_234.phi.is_some());
    assert!(
        split_234.candidates.len() <= 8,
        "expected <= 8 orbit reps on MM 2x3x4 cap=19, got {}",
        split_234.candidates.len()
    );
    eprintln!(
        "MM 2x3x4 cap=19 split: axis={} phi={:?} reps={}",
        split_234.axis,
        split_234.phi.as_ref().map(|p| (p.p, p.q)),
        split_234.candidates.len()
    );

    // Also when 1D rk-2 is verified feasible on axis 0, it jumps straight to k=2, delta=2 (5 orbits!).
    let mut blocked_all_1d = blocked_ac;
    blocked_all_1d[0].push(0b010001); // rk-2 vector in 2x3 matrix (E_00 + E_11)
    let split_234_k2 =
        geometry::choose_subspace_split(&m234, 19, 0, false, &blocked_all_1d, &[], &[], &b)
            .expect("expected k=2 Mode B split on MM 2x3x4 cap=19 once 1D rk-2 is blocked");
    assert_eq!(split_234_k2.axis, 0);
    assert!(split_234_k2.phi.is_some());
    assert!(
        split_234_k2.candidates.len() <= 5
            && split_234_k2
                .candidates
                .iter()
                .all(|k| matches!(k, BranchKey::Subspace { basis, delta: 2, .. } if basis.len() == 2)),
        "expected <= 5 k=2 delta=2 orbit reps on MM 2x3x4 cap=19, got {:?}",
        split_234_k2.candidates
    );
    eprintln!(
        "MM 2x3x4 cap=19 (1D blocked) split: axis={} phi={:?} k=2 reps={}",
        split_234_k2.axis,
        split_234_k2.phi.as_ref().map(|p| (p.p, p.q)),
        split_234_k2.candidates.len()
    );

    // MM 3x3x3 cap=20 (all 3 axes dim=9, plain width=256 >= 128).
    let m333 = generate::mm(3, 3, 3).unwrap();
    let empty: [Vec<u32>; 3] = Default::default();
    let split_333 = geometry::choose_subspace_split(&m333, 20, 0, false, &empty, &[], &[], &b)
        .expect("expected compact Mode B split on MM 3x3x3 cap=20");
    assert!(split_333.phi.is_some());
    assert!(
        split_333.candidates.len() <= 8,
        "expected <= 8 orbit reps on MM 3x3x3 cap=20, got {}",
        split_333.candidates.len()
    );
    eprintln!(
        "MM 3x3x3 cap=20 split: axis={} phi={:?} reps={}",
        split_333.axis,
        split_333.phi.as_ref().map(|p| (p.p, p.q)),
        split_333.candidates.len()
    );
}
