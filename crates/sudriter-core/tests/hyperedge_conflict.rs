use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, checkpoint_steps, encode,
    hyperedge_conflict::{BaseCut, CgProof, CgStep, CoverItem, Root, TreeNode, Witness},
    pencil_dual::{Cut, WeightedCut},
    subspace_conflict::BlockMap,
    verify_bytes,
};
use sudriter_core::{
    Budget, EventMask, NodeState, RuleOutcome, TensorF2, dispatch, generate,
    rules::hyperedge_conflict::HyperedgeConflict,
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&HyperedgeConflict, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

fn planted_tensor(dims: [usize; 3], r_plant: usize, seed: u64) -> TensorF2 {
    let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut t = TensorF2::zero(dims);
    for _ in 0..r_plant {
        let mut term = [0u32; 3];
        for (i, slot) in term.iter_mut().enumerate() {
            let max = (1u64 << dims[i]) - 1;
            *slot = ((next() % max) + 1) as u32;
        }
        t.add(term);
    }
    t
}

fn tree_node_count(root: &Root) -> usize {
    match root {
        Root::Plain(nodes) => nodes.len(),
        Root::OrbitSymmetry { subtrees, .. } => subtrees.iter().map(Vec::len).sum(),
    }
}

#[test]
fn mm234_cap19_exact_and_mm235_cap22_orbit_symmetry() {
    // 1. MM 2x3x4: exact rank 20 -> cap=19 UNSAT (Opcode 38), cap=20 Open.
    let m234 = generate::mm(2, 3, 4).unwrap();
    let (out, dt) = run_rule(&m234, 19, 30);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x4 cap=19 must close via HyperedgeConflict");
    };
    assert_eq!(step.name(), "HyperedgeConflict");
    let raw = checkpoint_steps(&step).unwrap();
    assert_eq!(raw[0], 38);
    let (bytes, raw_len) = encode(&m234, 19, &step).unwrap();
    let (decoded, _) = verify_bytes(&m234, 19, &bytes).unwrap();
    assert_eq!(decoded, step);
    let (nodes, reps, is_orb) = match &step {
        Step::HyperedgeConflict(_, w) => (
            tree_node_count(&w.root),
            w.reps.len(),
            matches!(w.root, Root::OrbitSymmetry { .. }),
        ),
        _ => unreachable!(),
    };
    eprintln!(
        "MM 2x3x4 cap=19: UNSAT via HyperedgeConflict (orbit_sym={is_orb}, reps={reps}, nodes={nodes}, {raw_len} B raw, {} B zstd) in {:?}",
        bytes.len(),
        dt
    );
    assert!(verify_bytes(&m234, 20, &bytes).is_err());

    let (sat_out, sat_dt) = run_rule(&m234, 20, 5);
    assert!(
        matches!(sat_out, RuleOutcome::Open),
        "MM 2x3x4 cap=20 must stay Open"
    );
    eprintln!("MM 2x3x4 cap=20: Open in {:?}", sat_dt);

    // 2. MM 2x3x5: exact rank 25 -> cap=22 UNSAT with OrbitSymmetry (1 tree node!), cap=25 Open.
    let m235 = generate::mm(2, 3, 5).unwrap();
    let (out, dt) = run_rule(&m235, 22, 30);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x5 cap=22 must close via HyperedgeConflict");
    };
    assert_eq!(step.name(), "HyperedgeConflict");
    let raw = checkpoint_steps(&step).unwrap();
    assert_eq!(raw[0], 38);
    let (bytes, raw_len) = encode(&m235, 22, &step).unwrap();
    let (decoded, _) = verify_bytes(&m235, 22, &bytes).unwrap();
    assert_eq!(decoded, step);
    let (nodes, reps, v_reps) = match &step {
        Step::HyperedgeConflict(_, w) => match &w.root {
            Root::OrbitSymmetry { v_reps, subtrees } => {
                (subtrees.iter().map(Vec::len).sum::<usize>(), w.reps.len(), v_reps.len())
            }
            Root::Plain(n) => panic!("expected OrbitSymmetry on MM 2x3x5 cap=22, got Plain({} nodes)", n.len()),
        },
        _ => unreachable!(),
    };
    assert_eq!(nodes, 1, "MM 2x3x5 cap=22 should collapse to 1 tree node under OrbitSymmetry");
    eprintln!(
        "MM 2x3x5 cap=22: UNSAT via HyperedgeConflict (OrbitSymmetry v_reps={v_reps}, reps={reps}, nodes={nodes}, {raw_len} B raw, {} B zstd) in {:?}",
        bytes.len(),
        dt
    );
    assert!(verify_bytes(&m235, 25, &bytes).is_err());

    let (sat_out, sat_dt) = run_rule(&m235, 25, 5);
    assert!(
        matches!(sat_out, RuleOutcome::Open),
        "MM 2x3x5 cap=25 must stay Open"
    );
    eprintln!("MM 2x3x5 cap=25: Open in {:?}", sat_dt);
}

#[test]
fn adversarial_tampering_rejected() {
    let m234 = generate::mm(2, 3, 4).unwrap();
    let (RuleOutcome::Excluded(step), _) = run_rule(&m234, 19, 30) else {
        panic!("MM 2x3x4 cap=19 must close");
    };
    let Step::HyperedgeConflict(axis, w) = step else {
        panic!("expected Step::HyperedgeConflict");
    };

    // 1. Replay certificate at cap + 1 (20) rejected.
    let (ok_bytes, _) = encode(&m234, 19, &Step::HyperedgeConflict(axis, w.clone())).unwrap();
    verify_bytes(&m234, 19, &ok_bytes).unwrap();
    assert!(verify_bytes(&m234, 20, &ok_bytes).is_err());

    // 2. Weakened HyperedgeCover / subspace capacity (drop cap on a rep by 1) rejected.
    let mut weak_cap = w.clone();
    weak_cap.reps[0].meta.cap = weak_cap.reps[0].meta.cap.saturating_sub(1);
    let (b, _) = encode(&m234, 19, &Step::HyperedgeConflict(axis, weak_cap)).unwrap();
    assert!(verify_bytes(&m234, 19, &b).is_err());

    // 3. Dropped OrbitSymmetry rep / broken symmetry action rejected.
    if let Root::OrbitSymmetry { .. } = &w.root {
        let mut bad_act = w.clone();
        bad_act.actions[0].rows[0][0] ^= 1;
        let (b, _) = encode(&m234, 19, &Step::HyperedgeConflict(axis, bad_act)).unwrap();
        assert!(verify_bytes(&m234, 19, &b).is_err());

        let mut empty_vrep = w.clone();
        if let Root::OrbitSymmetry { v_reps, subtrees } = &mut empty_vrep.root {
            v_reps.pop();
            subtrees.pop();
        }
        assert!(encode(&m234, 19, &Step::HyperedgeConflict(axis, empty_vrep)).is_err());
    }

    // 4. Dropped rep rejected (either fail encode/verify).
    let mut dropped_rep = w.clone();
    dropped_rep.reps.pop();
    if let Ok((b, _)) = encode(&m234, 19, &Step::HyperedgeConflict(axis, dropped_rep)) {
        assert!(verify_bytes(&m234, 19, &b).is_err());
    }

    // 5. Tampered CgProof divisor = 0 rejected.
    let m222 = generate::mm(2, 2, 2).unwrap();
    let bad_cg = Witness {
        actions: vec![],
        reps: vec![w.reps[0].clone()],
        phi: BlockMap {
            p: 2,
            q: 2,
            phi: vec![1, 2, 4, 8],
        },
        root: Root::Plain(vec![TreeNode::CgProof(CgProof {
            base_cuts: vec![
                BaseCut::Total,
                BaseCut::PencilDual(WeightedCut {
                    weight: 1,
                    cut: Cut::Block {
                        p: 2,
                        q: 2,
                        phi: vec![1, 2, 4, 8],
                    },
                }),
            ],
            steps: vec![CgStep {
                deps: vec![(0, 1), (1, 1)],
                divisor: 0,
            }],
        })]),
    };
    assert!(encode(&m222, 4, &Step::HyperedgeConflict(0, Box::new(bad_cg))).is_err());

    // 6. Invalid HyperedgeCover (empty cover on active H_phi) rejected.
    let bad_cov = Witness {
        actions: w.actions.clone(),
        reps: w.reps.clone(),
        phi: w.phi.clone(),
        root: Root::Plain(vec![TreeNode::HyperedgeCover { items: vec![] }]),
    };
    let (b, _) = encode(&m234, 19, &Step::HyperedgeConflict(axis, Box::new(bad_cov))).unwrap();
    assert!(verify_bytes(&m234, 19, &b).is_err());

    // 7. Invalid HyperedgeCover (out-of-range sub_idx) rejected.
    let bad_sub = Witness {
        actions: w.actions.clone(),
        reps: w.reps.clone(),
        phi: w.phi.clone(),
        root: Root::Plain(vec![TreeNode::HyperedgeCover {
            items: vec![CoverItem::Hyperedge { sub_idx: 9999 }],
        }]),
    };
    let (b, _) = encode(&m234, 19, &Step::HyperedgeConflict(axis, Box::new(bad_sub))).unwrap();
    assert!(verify_bytes(&m234, 19, &b).is_err());

    // 8. Bit-flipped compressed certificate rejected.
    let mut flipped = ok_bytes;
    flipped[10] ^= 1;
    assert!(verify_bytes(&m234, 19, &flipped).is_err());
}

#[test]
fn planted_rank_random_tensors_zero_false_unsat_and_tight_closes() {
    let shapes = [
        ([4, 6, 6], 6usize),
        ([4, 6, 6], 7),
        ([4, 7, 7], 8),
        ([4, 8, 8], 9),
        ([5, 6, 6], 8),
        ([5, 7, 7], 9),
    ];
    let mut tested = 0usize;
    let mut closed_minus_1 = 0usize;
    for (idx, &(dims, r_plant)) in shapes.iter().enumerate() {
        for trial in 0..8 {
            let t = planted_tensor(dims, r_plant, 0xD1B5_4A32_D192_ED03 + (idx as u64) * 100 + trial);
            let (out_sat, _) = run_rule(&t, r_plant, 2);
            assert!(
                !matches!(out_sat, RuleOutcome::Excluded(_)),
                "FALSE UNSAT on planted tensor {dims:?} r={r_plant} trial={trial}"
            );
            tested += 1;

            if r_plant >= 3 {
                let (out_m1, _) = run_rule(&t, r_plant - 1, 2);
                if let RuleOutcome::Excluded(step) = out_m1 {
                    let (bytes, _) = encode(&t, r_plant - 1, &step).unwrap();
                    verify_bytes(&t, r_plant - 1, &bytes).unwrap();
                    closed_minus_1 += 1;
                }
            }
        }
    }
    assert!(tested >= 40);
    eprintln!(
        "Planted-rank random tensors tested: {tested}, false UNSAT: 0, closed r-1: {closed_minus_1}/{tested}"
    );
}
