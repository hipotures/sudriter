//! End-to-end tests for universal `CoupledConductors` (SDT v2 opcode 44).
use std::collections::BTreeMap;
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2,
    coupled_conductors::{
        ChildGroup, ChildProofSpec, Witness, decide, inspect, restrictions_for_group,
    },
    encode,
    moving_products::subspace_count,
    output_transfer::{PERMS, perm_from_index},
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, dispatch, generate,
    rules::{
        coupled_conductors::{CoupledConductors, probe_lower},
        probe_root_lower,
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&CoupledConductors, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, hi: usize) -> usize {
        (self.next_u64() as usize) % hi
    }

    fn shuffle(&mut self, xs: &mut [usize]) {
        for i in (1..xs.len()).rev() {
            let j = self.range(i + 1);
            xs.swap(i, j);
        }
    }
}

fn permute_coords(t: &TensorF2, rng: &mut Rng) -> TensorF2 {
    let mut maps: [Vec<u32>; 3] = Default::default();
    for (axis, &dim) in t.dims.iter().enumerate() {
        let mut perm: Vec<usize> = (0..dim).collect();
        rng.shuffle(&mut perm);
        maps[axis] = perm.into_iter().map(|i| 1u32 << i).collect();
    }
    t.map(0, &maps[0]).map(1, &maps[1]).map(2, &maps[2])
}

fn random_invertible_matrix(n: usize, rng: &mut Rng) -> Vec<u32> {
    let mut rows: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
    for _ in 0..8 * n {
        let i = rng.range(n);
        let j = rng.range(n);
        if i != j {
            rows[i] ^= rows[j];
        }
    }
    assert!(generate::inverse(&rows).is_some());
    rows
}

fn apply_random_gl(t: &TensorF2, rng: &mut Rng) -> TensorF2 {
    let m0 = random_invertible_matrix(t.dims[0], rng);
    let m1 = random_invertible_matrix(t.dims[1], rng);
    let m2 = random_invertible_matrix(t.dims[2], rng);
    t.map(0, &m0).map(1, &m1).map(2, &m2)
}

#[test]
fn all_six_new_mm_bounds_unsat_and_open() {
    let cases = [
        (3usize, 4usize, 4usize, 31usize, 32usize),
        (3, 4, 5, 38, 39),
        (3, 4, 6, 45, 46),
        (3, 5, 5, 44, 45),
        (4, 4, 4, 36, 37),
        (5, 5, 5, 55, 56),
    ];
    for (a, b, c, unsat_cap, open_cap) in cases {
        let t = generate::mm(a, b, c).unwrap();
        let (out, elapsed) = run_rule(&t, unsat_cap, 20);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM {a}x{b}x{c} cap={unsat_cap} must close via CoupledConductors");
        };
        assert_eq!(step.name(), "CoupledConductors");
        let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
        let vstart = Instant::now();
        let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        let velapsed = vstart.elapsed();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);

        let Step::CoupledConductors(w) = &decoded else {
            panic!("expected Step::CoupledConductors");
        };
        assert!(!w.groups.is_empty());
        eprintln!(
            "MM {a}x{b}x{c} cap={unsat_cap}: UNSAT (groups={}, proofs={}, {raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
            w.groups.len(),
            w.children.len(),
            bytes.len()
        );

        // Adjacent cap must fail verification and stay OPEN under CoupledConductors.
        assert!(verify_bytes(&t, open_cap, &bytes).is_err());
        let (open, open_dt) = run_rule(&t, open_cap, 10);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM {a}x{b}x{c} cap={open_cap} must remain Open (got in {open_dt:?})"
        );
    }
}

#[test]
fn probe_root_lower_hits_all_six_new_bounds_and_frontier_gate() {
    for (a, b_dim, c, expected_lb) in [
        (3usize, 4usize, 4usize, 32usize),
        (3, 4, 5, 39),
        (3, 4, 6, 46),
        (3, 5, 5, 45),
        (4, 4, 4, 37),
        (5, 5, 5, 56),
    ] {
        let t = generate::mm(a, b_dim, c).unwrap();
        let low = *t.ranks().iter().max().unwrap();
        let budget = Budget::new(500_000, Duration::from_secs(20));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, low, expected_lb - 1, &budget).expect("expected root lower bound");
        let dt = start.elapsed();
        assert_eq!(
            lb, expected_lb,
            "MM {a}x{b_dim}x{c} expected >= {expected_lb}, got {lb}"
        );
        let (bytes, raw_len) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
        eprintln!(
            "MM {a}x{b_dim}x{c} probe_root_lower: >= {lb} via {} ({raw_len} B raw, {} B zstd) in {dt:?}",
            step.name(),
            bytes.len()
        );

        let node = NodeState::new(t.clone(), expected_lb - 1);
        let fb = Budget::new(500_000, Duration::from_secs(5));
        assert_eq!(
            CoupledConductors.probe(&node, EventMask::GRID),
            Applicability::Skip
        );
        assert_eq!(
            CoupledConductors.probe(&node, EventMask::MODEL),
            Applicability::Skip
        );
        assert_eq!(
            CoupledConductors.probe(&node, EventMask::EXCLUSION_ADDED),
            Applicability::Skip
        );
        assert_eq!(
            CoupledConductors.probe_with_budget(&node, EventMask::ROOT, &fb),
            Applicability::Run
        );
    }
}

#[test]
fn dense_gl_and_axis_permuted_mm_close() {
    let mut rng = Rng(0xC00D_4444_3444_2027);
    let specs = [
        (3usize, 4usize, 4usize, 31usize, 32usize),
        (3, 4, 5, 38, 39),
        (4, 4, 4, 36, 37),
    ];
    for (a, b, c, unsat_cap, open_cap) in specs {
        let base = generate::mm(a, b, c).unwrap();
        for trial in 0..3usize {
            let ap = PERMS[(trial * 2 + a + c) % PERMS.len()];
            let oriented = base.permute(ap.map(usize::from));
            let (kind, t) = if trial == 0 {
                ("coord-perm", permute_coords(&oriented, &mut rng))
            } else {
                ("dense-GL", apply_random_gl(&oriented, &mut rng))
            };
            let (out, elapsed) = run_rule(&t, unsat_cap, 20);
            let RuleOutcome::Excluded(step) = out else {
                panic!("MM {a}x{b}x{c} {kind} #{trial} perm={ap:?} cap={unsat_cap} must close");
            };
            assert_eq!(step.name(), "CoupledConductors");
            let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
            let vstart = Instant::now();
            verify_bytes(&t, unsat_cap, &bytes).unwrap();
            let velapsed = vstart.elapsed();
            assert!(verify_bytes(&t, open_cap, &bytes).is_err());
            eprintln!(
                "MM {a}x{b}x{c} {kind} #{trial} perm={ap:?}: UNSAT@{unsat_cap} ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
                bytes.len()
            );
        }
    }
}

#[test]
fn noisy_rectangle_and_bonus_output_slices_are_exact() {
    // Take MM 3x4x4 (dims 12x16x12, oriented [0,2,1] -> 12x12x16, P=3, n=4, t=4).
    // Embed it into dims 12x12x20 (4 extra output coordinates!):
    // - 2 coords form nonzero defect space X on the tested rectangle (defect = 2),
    // - 2 coords lie strictly outside the rectangle? Wait: put 2 noise terms inside
    //   the rectangle (defect = 2) and add 1 extra slice row & col supporting 2 extra
    //   output coords (bonus = 2).
    let mut rng = Rng(0xB041_55EC_105E_0001);
    let base = generate::mm(3, 4, 4).unwrap().permute([0, 2, 1]);
    assert_eq!(base.dims, [12, 12, 16]);
    let mut t = TensorF2::zero([13, 13, 20]);
    for i in 0..12 {
        for j in 0..12 {
            t.bits[i * 13 + j] = base.bits[i * 12 + j];
        }
    }
    // Inject defect space X of dim 2 inside the 12x12 rectangle (bits 16, 17).
    t.bits[0 * 13 + 4] ^= 1u32 << 16; // off-diagonal block (0,1)
    t.bits[5 * 13 + 1] ^= 1u32 << 17; // diagonal mismatch in block (1,0)
    t.bits[9 * 13 + 9] ^= (1u32 << 16) ^ (1u32 << 17); // combination in X
    // Inject 2 bonus output directions strictly outside the 12x12 rectangle (bits 18, 19).
    t.bits[12 * 13 + 12] = (1u32 << 18) | (1u32 << 19);
    t.bits[12 * 13 + 1] = 1u32 << 18;
    // Also add 1 extra copy of bit 19 on row 12 to ensure full rank 20.
    t.bits[3 * 13 + 12] = 1u32 << 19;

    // Scramble both input and output bases with dense invertible GL matrices!
    let m0 = random_invertible_matrix(13, &mut rng);
    let m1 = random_invertible_matrix(13, &mut rng);
    let m2 = random_invertible_matrix(20, &mut rng);
    let scrambled = t.map(0, &m0).map(1, &m1).map(2, &m2);

    // Recover the exact masks in the scrambled basis: t.map(axis, M) satisfies
    // T_new(e_i, .) = T_old(M[i], .), so T_new(inv[i], .) = T_old(e_i, .).
    let inv0 = generate::inverse(&m0).unwrap();
    let inv1 = generate::inverse(&m1).unwrap();
    let a_masks: Vec<u32> = (0..12).map(|i| inv0[i]).collect();
    let b_masks: Vec<u32> = (0..12).map(|j| inv1[j]).collect();
    let info = inspect(&scrambled, [0, 1, 2], 3, 4, 4, &a_masks, &b_masks).unwrap();
    assert_eq!(info.defect, 2);
    assert_eq!(info.d0, 20);
    assert_eq!(info.bonus, 2);

    // Extract canonical child proofs for (0,1): 26 and (0,2): 20 from the base MM 3x4x4 proof.
    let mm344 = generate::mm(3, 4, 4).unwrap();
    let RuleOutcome::Excluded(Step::CoupledConductors(mm_w)) = run_rule(&mm344, 31, 10).0 else {
        panic!("MM 3x4x4 cap=31 must close");
    };
    let w = Witness {
        perm: [0, 1, 2],
        p_blocks: 3,
        n: 4,
        t: 4,
        a_masks,
        b_masks,
        groups: mm_w.groups.clone(),
        children: mm_w.children.clone(),
    };
    // With bonus = 2, cap = 31 + 2 = 33 -> r_eff = 31 -> UNSAT!
    let step = Step::CoupledConductors(Box::new(w));
    let (bytes, _) = encode(&scrambled, 33, &step).unwrap();
    verify_bytes(&scrambled, 33, &bytes).unwrap();
    // cap = 34 -> r_eff = 32 -> OPEN (must reject)!
    assert!(verify(&scrambled, 34, &step).is_err());
    // cap < bonus (cap = 1 < 2 -> r_eff = -1) -> immediate UNSAT!
    verify(&scrambled, 1, &step).unwrap();
    // Verify restriction dims stay exact for quotiented cut.
    let r1 = restrictions_for_group(&info.cut, 4, 4, 3, 0, 1).unwrap();
    assert_eq!(r1.len(), 15);
    assert_eq!(r1[0].dims, [9, 12, 12]);
}

#[test]
fn sat_controls_and_random_planted_rank_have_zero_false_unsat() {
    // Named SAT controls from brief #182.
    let sat_cases = [
        (2usize, 3usize, 4usize, 20usize),
        (2, 3, 5, 25),
        (2, 4, 4, 26),
        (3, 3, 3, 23),
        (3, 3, 4, 29),
        (3, 4, 4, 38),
        (4, 4, 4, 47),
    ];
    for (a, b, c, sat_cap) in sat_cases {
        let t = generate::mm(a, b, c).unwrap();
        let (out, dt) = run_rule(&t, sat_cap, 10);
        assert!(
            matches!(out, RuleOutcome::Open),
            "FALSE UNSAT on SAT control MM {a}x{b}x{c} cap={sat_cap} (in {dt:?})"
        );
    }

    // Check MM 3x3x4 cap=26 remains Open (awaiting SDT v2 MM 3x3x3 >= 22 child proof).
    let mm334 = generate::mm(3, 3, 4).unwrap();
    let (out334, _) = run_rule(&mm334, 26, 5);
    assert!(matches!(out334, RuleOutcome::Open));

    // >= 64 random planted-rank tensors (48 structured noisy/extra-slice + 48 unrestricted).
    let mut rng = Rng(0xA57A_4444_5EED_7777);
    let b = Budget::new(500_000, Duration::from_secs(2));
    let mut tested = 0usize;
    let mut checked = 0usize;

    for idx in 0..48usize {
        let p_blocks = 2 + rng.range(2); // 2..=3
        let n = 3 + rng.range(2); // 3..=4
        let t_dim = 3 + rng.range(2); // 3..=4
        let extra = rng.range(3); // 0..=2
        let a = p_blocks * n + extra;
        let b_dim = p_blocks * t_dim;
        let c = n * t_dim + rng.range(4);
        let mut t = TensorF2::zero([a, b_dim, c]);
        let mut planted = 0usize;
        for i in 0..n {
            for j in 0..t_dim {
                let z = 1u32 << (i * t_dim + j);
                for blk in 0..p_blocks {
                    t.add([1u32 << (blk * n + i), 1u32 << (blk * t_dim + j), z]);
                    planted += 1;
                }
            }
        }
        // Optional extra slices with random outputs in the extra coords.
        for i in (p_blocks * n)..a {
            for j in 0..b_dim {
                if rng.range(3) == 0 {
                    let z = (1 + rng.range((1usize << c) - 1)) as u32;
                    t.add([1u32 << i, 1u32 << j, z]);
                    planted += 1;
                }
            }
        }
        let a_masks: Vec<u32> = (0..(p_blocks * n)).map(|i| 1u32 << i).collect();
        let b_masks: Vec<u32> = (0..(p_blocks * t_dim)).map(|j| 1u32 << j).collect();
        if let Ok(info) = inspect(&t, [0, 1, 2], p_blocks, n, t_dim, &a_masks, &b_masks) {
            let r_eff = (planted as i64) - info.bonus;
            assert!(
                !decide(n, t_dim, p_blocks - 1, r_eff, &BTreeMap::new()).unwrap(),
                "FALSE UNSAT on planted structured #{idx}"
            );
            checked += 1;
        }
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            checked += 1;
            assert!(
                lb <= planted,
                "FALSE UNSAT on producer structured #{idx}: lb={lb} > planted={planted}"
            );
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }

    for idx in 0..48usize {
        let dims = [4 + rng.range(5), 6 + rng.range(5), 6 + rng.range(5)];
        let r_plant = 1 + rng.range(24);
        let mut t = TensorF2::zero(dims);
        let mut count = 0usize;
        for _ in 0..r_plant {
            let x = (1 + rng.range((1usize << dims[0]) - 1)) as u32;
            let y = (1 + rng.range((1usize << dims[1]) - 1)) as u32;
            let z = (1 + rng.range((1usize << dims[2]) - 1)) as u32;
            t.add([x, y, z]);
            count += 1;
        }
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            checked += 1;
            assert!(
                lb <= count,
                "FALSE UNSAT on random #{idx} {dims:?} planted={count}: lb={lb}"
            );
            let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
            verify_bytes(&t, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }
    assert!(tested >= 96);
    eprintln!(
        "planted-rank check: {tested} tensors tested, {checked} certified checks, 0 false UNSAT"
    );
}

#[test]
fn tamper_suite_rejects_every_corruption() {
    let t = generate::mm(3, 4, 4).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 31, 10).0 else {
        panic!("MM 3x4x4 cap=31 must close");
    };
    let (bytes, _) = encode(&t, 31, &step).unwrap();
    verify_bytes(&t, 31, &bytes).unwrap();

    // 1. cap+1 replay (raw and validly re-bound).
    assert!(verify_bytes(&t, 32, &bytes).is_err());
    let (rebound, _) = encode(&t, 32, &step).unwrap();
    assert!(verify_bytes(&t, 32, &rebound).is_err());
    assert!(verify_bytes(&t, 31, &rebound).is_err());

    // 2. Truncated and bit-flipped zstd frames.
    assert!(verify_bytes(&t, 31, &bytes[..bytes.len() - 1]).is_err());
    for pos in [0usize, 4, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[pos] ^= 0x20;
        assert!(verify_bytes(&t, 31, &flipped).is_err());
    }

    let Step::CoupledConductors(w) = step else {
        panic!("expected Step::CoupledConductors");
    };
    let meta = w.pack_meta().unwrap();
    let (decoded_meta, total_proofs) = Witness::unpack_meta(w.perm, &meta).unwrap();
    assert_eq!(total_proofs, w.children.len());
    assert_eq!(decoded_meta.a_masks, w.a_masks);

    // 3. Trailing / truncated metadata bytes and invalid perm index.
    let mut trailing = meta.clone();
    trailing.push(0);
    assert!(Witness::unpack_meta(w.perm, &trailing).is_err());
    assert!(Witness::unpack_meta(w.perm, &meta[..meta.len() - 1]).is_err());
    assert!(perm_from_index(6).is_err());

    // 4. Noncanonical varint in metadata (offset 4 = first a_mask).
    let mut bad_var = meta.clone();
    bad_var[4] = 0x80;
    bad_var.insert(5, 0x00);
    assert!(Witness::unpack_meta(w.perm, &bad_var).is_err());

    // 5. Corrupted masks (zero / dependent).
    let mut zero_mask = w.clone();
    zero_mask.a_masks[0] = 0;
    assert!(verify(&t, 31, &Step::CoupledConductors(zero_mask)).is_err());

    let mut dep_mask = w.clone();
    dep_mask.b_masks[0] = dep_mask.b_masks[1];
    assert!(verify(&t, 31, &Step::CoupledConductors(dep_mask)).is_err());

    // 6. Wrong child proof & inflated/weakened child lower bound.
    let mut bad_child = w.clone();
    bad_child.children[0] = Step::Flat(0);
    assert!(verify(&t, 31, &Step::CoupledConductors(bad_child)).is_err());

    let mut inflated = w.clone();
    inflated.groups[0].lower += 1;
    assert!(verify(&t, 31, &Step::CoupledConductors(inflated)).is_err());

    let mut weak = w.clone();
    weak.groups[0].lower -= 1;
    assert!(verify(&t, 31, &Step::CoupledConductors(weak)).is_err());

    // 7. Missing / surplus child proofs.
    let mut surplus = w.clone();
    surplus.children.push(Step::Flat(0));
    assert!(verify(&t, 31, &Step::CoupledConductors(surplus)).is_err());

    let mut missing = w.clone();
    missing.children.pop();
    assert!(verify(&t, 31, &Step::CoupledConductors(missing)).is_err());

    // 8. Duplicate (side, j) group rejected.
    let mut dup = w.clone();
    dup.groups.push(dup.groups[0].clone());
    dup.children.push(dup.children[0].clone());
    assert!(verify(&t, 31, &Step::CoupledConductors(dup)).is_err());

    // 9. Explicit child proof mapping round-trips cleanly and rejects tampering.
    let g0 = &w.groups[0];
    let dim = if g0.side == 0 {
        usize::from(w.n)
    } else {
        usize::from(w.t)
    };
    let nplanes = subspace_count(dim, dim - usize::from(g0.j)).unwrap();
    let mut exp_ok = w.clone();
    exp_ok.groups[0].spec = ChildProofSpec::Explicit {
        num_proofs: 1,
        plane_to_proof: vec![0; nplanes],
    };
    let (ez, _) = encode(&t, 31, &Step::CoupledConductors(exp_ok.clone())).unwrap();
    verify_bytes(&t, 31, &ez).unwrap();

    let mut unused_exp = exp_ok;
    unused_exp.groups[0].spec = ChildProofSpec::Explicit {
        num_proofs: 2,
        plane_to_proof: vec![0; nplanes],
    };
    unused_exp.children.insert(1, w.children[0].clone());
    assert!(verify(&t, 31, &Step::CoupledConductors(unused_exp)).is_err());

    // 10. Zero tensor rejected.
    let zero_t = TensorF2::zero(t.dims);
    assert!(verify(&zero_t, 31, &Step::CoupledConductors(w)).is_err());

    // 11. Sanity: invalid group side rejected.
    let bad_group = Witness {
        perm: [0, 2, 1],
        p_blocks: 3,
        n: 4,
        t: 4,
        a_masks: (0..12).map(|i| 1u32 << i).collect(),
        b_masks: (0..12).map(|i| 1u32 << i).collect(),
        groups: vec![ChildGroup {
            side: 2,
            j: 1,
            lower: 26,
            spec: ChildProofSpec::Shared,
        }],
        children: vec![Step::Flat(0)],
    };
    assert!(bad_group.pack_meta().is_err());
}
