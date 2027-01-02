//! End-to-end tests for universal pure-leaf `ProjectionMoments` (SDT v2 opcode 45).
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2,
    encode,
    output_transfer::PERMS,
    projection_moments::{Witness, decide, inspect, verify as verify_pm},
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, dispatch, generate,
    rules::{
        probe_root_lower,
        projection_moments::ProjectionMoments,
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&ProjectionMoments, &mut node, EventMask::ROOT, &b);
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

fn random_planted_rank(dims: [usize; 3], rank_k: usize, rng: &mut Rng) -> TensorF2 {
    let mut t = TensorF2::zero(dims);
    let masks = dims.map(|d| (1u64 << d) - 1);
    for _ in 0..rank_k {
        let u = (rng.next_u64() & masks[0]) as u32;
        let v = (rng.next_u64() & masks[1]) as u32;
        let w = (rng.next_u64() & masks[2]) as u32;
        if u == 0 || v == 0 || w == 0 {
            continue;
        }
        t.add([u, v, w]);
    }
    t
}

#[test]
fn all_seven_new_mm_bounds_unsat_and_open() {
    let cases: [(usize, usize, usize, &[usize], usize); 7] = [
        (3, 5, 5, &[45], 46),
        (4, 4, 4, &[36, 37, 38], 39),
        (4, 4, 5, &[44], 45),
        (4, 5, 5, &[52], 53),
        (5, 5, 5, &[55, 56, 57, 58], 59),
        (4, 4, 6, &[52], 53),
        (5, 5, 6, &[68], 69),
    ];
    for (a, b, c, unsat_caps, open_cap) in cases {
        let t = generate::mm(a, b, c).unwrap();
        for &unsat_cap in unsat_caps {
            let (out, elapsed) = run_rule(&t, unsat_cap, 20);
            let RuleOutcome::Excluded(step) = out else {
                panic!("MM {a}x{b}x{c} cap={unsat_cap} must close via ProjectionMoments");
            };
            assert_eq!(step.name(), "ProjectionMoments");
            assert_eq!(step.cells(), 0, "opcode 45 must be a pure leaf");
            let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
            let vstart = Instant::now();
            let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
            let velapsed = vstart.elapsed();
            assert_eq!(decoded, step);
            assert_eq!(decoded_len, raw_len);
            let Step::ProjectionMoments(ref w) = decoded else {
                panic!("expected Step::ProjectionMoments");
            };
            let payload_len = w.pack().unwrap().len();
            assert!(
                payload_len < 160,
                "MM {a}x{b}x{c} cap={unsat_cap}: payload {payload_len} B >= 160 B"
            );
            assert!(
                bytes.len() < 256,
                "MM {a}x{b}x{c} cap={unsat_cap}: zstd {} B >= 256 B",
                bytes.len()
            );
            assert!(
                velapsed < Duration::from_millis(50),
                "MM {a}x{b}x{c} cap={unsat_cap}: verify took {velapsed:?}"
            );
            // Replay at open_cap must fail.
            assert!(verify_bytes(&t, open_cap, &bytes).is_err());
            eprintln!(
                "MM {a}x{b}x{c} cap={unsat_cap}: UNSAT (payload={payload_len} B, raw={raw_len} B, zstd={} B, search={elapsed:?}, verify={velapsed:?})",
                bytes.len()
            );
        }
        let (open, open_dt) = run_rule(&t, open_cap, 10);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM {a}x{b}x{c} cap={open_cap} must remain Open (got in {open_dt:?})"
        );
    }
}

#[test]
fn probe_root_lower_hits_all_seven_new_bounds_and_frontier_gate() {
    for (a, b_dim, c, expected_lb) in [
        (3usize, 5usize, 5usize, 46usize),
        (4, 4, 4, 39),
        (4, 4, 5, 45),
        (4, 5, 5, 53),
        (5, 5, 5, 59),
        (4, 4, 6, 53),
        (5, 5, 6, 69),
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
        assert_eq!(step.name(), "ProjectionMoments");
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
            ProjectionMoments.probe(&node, EventMask::GRID),
            Applicability::Skip
        );
        assert_eq!(
            ProjectionMoments.probe(&node, EventMask::MODEL),
            Applicability::Skip
        );
        assert_eq!(
            ProjectionMoments.probe(&node, EventMask::EXCLUSION_ADDED),
            Applicability::Skip
        );
        assert_eq!(
            ProjectionMoments.probe_with_budget(&node, EventMask::ROOT, &fb),
            Applicability::Run
        );
    }
}

#[test]
fn dense_gl_and_axis_permuted_mm_close() {
    let mut rng = Rng(0x4545_4444_5555_2027);
    let specs = [
        (4usize, 4usize, 4usize, 38usize, 39usize),
        (3, 5, 5, 45, 46),
        (4, 4, 5, 44, 45),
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
            assert_eq!(step.name(), "ProjectionMoments");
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
fn noisy_rectangle_bonus_and_cap_lt_bonus_soundness() {
    // Embed MM 4x4x4 (16x16x16) inside 17x17x20:
    // - 2 output bits (16, 17) create a nonzero defect space X of dim 2 inside the 16x16 grid.
    // - 2 output bits (18, 19) lie strictly outside the 16x16 grid -> bonus = 2.
    // Scramble all three axes with dense invertible GL matrices.
    let mut rng = Rng(0xB041_4545_105E_0002);
    let mut base = TensorF2::zero([16, 16, 16]);
    for i in 0..16 {
        for j in 0..16 {
            if i / 4 == j / 4 {
                base.bits[i * 16 + j] = 1u32 << ((i % 4) * 4 + (j % 4));
            }
        }
    }
    let mut t = TensorF2::zero([17, 17, 20]);
    for i in 0..16 {
        for j in 0..16 {
            t.bits[i * 17 + j] = base.bits[i * 16 + j];
        }
    }
    // Defect space X of dim 2 inside the 16x16 rectangle.
    t.bits[0 * 17 + 4] ^= 1u32 << 16;
    t.bits[5 * 17 + 1] ^= 1u32 << 17;
    t.bits[11 * 17 + 13] ^= (1u32 << 16) ^ (1u32 << 17);
    // Bonus output directions outside the 16x16 rectangle (bonus = 2).
    t.bits[16 * 17 + 16] = (1u32 << 18) | (1u32 << 19);
    t.bits[16 * 17 + 2] = 1u32 << 18;
    t.bits[4 * 17 + 16] = 1u32 << 19;

    let m0 = random_invertible_matrix(17, &mut rng);
    let m1 = random_invertible_matrix(17, &mut rng);
    let m2 = random_invertible_matrix(20, &mut rng);
    let scrambled = t.map(0, &m0).map(1, &m1).map(2, &m2);
    let inv0 = generate::inverse(&m0).unwrap();
    let inv1 = generate::inverse(&m1).unwrap();
    let a_masks: Vec<u32> = inv0[..16].to_vec();
    let b_masks: Vec<u32> = inv1[..16].to_vec();

    let info = inspect(&scrambled, [0, 1, 2], 4, 4, 4, &a_masks, &b_masks).unwrap();
    assert_eq!(info.defect, 2);
    assert_eq!(info.d0, 20);
    assert_eq!(info.bonus, 2);

    let w = Witness {
        perm: [0, 1, 2],
        x: 4,
        y: 4,
        z: 4,
        a_masks,
        b_masks,
    };
    let step = Step::ProjectionMoments(Box::new(w.clone()));
    // Effective cap = 40 - 2 = 38 -> UNSAT; cap = 41 -> r_adj = 39 -> OPEN.
    let (bytes, _) = encode(&scrambled, 40, &step).unwrap();
    verify_bytes(&scrambled, 40, &bytes).unwrap();
    assert!(verify_bytes(&scrambled, 41, &bytes).is_err());

    // Hardening #1: cap < bonus (cap = 1 < bonus = 2) is immediately UNSAT.
    verify_pm(&scrambled, 1, &w).unwrap();
    verify_pm(&scrambled, 0, &w).unwrap();
}

#[test]
fn zero_false_unsat_on_sat_controls_and_random_planted_tensors() {
    // Known SAT upper bounds for binary MM tensors.
    for (a, b, c, sat_rank) in [
        (2usize, 3usize, 4usize, 20usize),
        (2, 3, 5, 25),
        (2, 4, 4, 26),
        (3, 3, 3, 23),
        (3, 3, 4, 29),
        (3, 4, 4, 38),
        (4, 4, 4, 47),
        (5, 5, 5, 96),
    ] {
        let mut ds = [a, b, c];
        ds.sort_unstable();
        assert!(
            !decide(ds, sat_rank as i128).unwrap().is_unsat(),
            "false UNSAT on MM {a}x{b}x{c} at known SAT rank {sat_rank}"
        );
        let t = generate::mm(a, b, c).unwrap();
        let (out, _) = run_rule(&t, sat_rank, 10);
        assert!(
            matches!(out, RuleOutcome::Open),
            "false UNSAT rule outcome on MM {a}x{b}x{c} at known SAT rank {sat_rank}"
        );
    }

    // 80 random planted-rank tensors across small and structured shapes.
    let mut rng = Rng(0x5A7C_0740_1234_5678);
    let shapes = [
        ([4, 4, 4], 7usize),
        ([4, 4, 4], 10),
        ([6, 6, 6], 15),
        ([8, 8, 8], 20),
        ([9, 9, 9], 23),
        ([12, 12, 16], 32),
        ([16, 16, 16], 38),
        ([15, 25, 15], 45),
    ];
    for trial in 0..80usize {
        let (dims, planted_r) = shapes[trial % shapes.len()];
        let t = random_planted_rank(dims, planted_r, &mut rng);
        let (out, _) = run_rule(&t, planted_r, 5);
        assert!(
            matches!(out, RuleOutcome::Open),
            "false UNSAT on random planted-rank tensor #{trial} dims={dims:?} rank<={planted_r}"
        );
    }
}

#[test]
fn tamper_suite_rejects_all_malformed_certificates() {
    let t = generate::mm(4, 4, 4).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 38, 10).0 else {
        panic!("MM 4x4x4 cap=38 must close");
    };
    let (bytes, _) = encode(&t, 38, &step).unwrap();
    verify_bytes(&t, 38, &bytes).unwrap();
    // cap + 1 replay rejected.
    assert!(verify_bytes(&t, 39, &bytes).is_err());

    let Step::ProjectionMoments(w) = step else {
        panic!("expected Step::ProjectionMoments");
    };

    // Zero mask.
    let mut zero_m = w.clone();
    zero_m.a_masks[0] = 0;
    assert!(verify(&t, 38, &Step::ProjectionMoments(zero_m)).is_err());

    // Dependent mask.
    let mut dep_m = w.clone();
    dep_m.a_masks[1] = dep_m.a_masks[0];
    assert!(verify(&t, 38, &Step::ProjectionMoments(dep_m)).is_err());

    // Out-of-bounds mask bit.
    let mut oob_m = w.clone();
    oob_m.b_masks[0] = 1u32 << 16;
    assert!(verify(&t, 38, &Step::ProjectionMoments(oob_m)).is_err());

    // Wrong x/y/z.
    for (bx, by, bz) in [(3, 4, 4), (4, 3, 4), (4, 4, 3), (5, 4, 4), (1, 4, 4), (8, 4, 4)] {
        let mut bw = w.clone();
        bw.x = bx;
        bw.y = by;
        bw.z = bz;
        assert!(verify(&t, 38, &Step::ProjectionMoments(bw)).is_err());
    }

    // Trailing and truncated payload bytes.
    let payload = w.pack().unwrap();
    let mut trailing = payload.clone();
    trailing.push(0);
    assert!(Witness::unpack(w.perm, &trailing).is_err());
    assert!(Witness::unpack(w.perm, &payload[..payload.len() - 1]).is_err());

    // Non-canonical varint in payload.
    let mut noncanon = payload.clone();
    let v = noncanon[3];
    noncanon[3] = v | 0x80;
    noncanon.insert(4, 0x00);
    assert!(Witness::unpack(w.perm, &noncanon).is_err());

    // Corrupted compressed frame bytes.
    for idx in [0, bytes.len() / 2, bytes.len() - 1] {
        let mut bad = bytes.clone();
        bad[idx] ^= 0x40;
        assert!(verify_bytes(&t, 38, &bad).is_err());
    }

    // Corrupted tensor.
    let mut bad_t = t.clone();
    bad_t.bits[0] ^= 1;
    assert!(verify_bytes(&bad_t, 38, &bytes).is_err());
}
