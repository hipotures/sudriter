//! End-to-end tests for universal `MovingSkew` (SDT v2 opcode 41).
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2, encode,
    moving_skew::{Reason, Stats, Witness, compute_stats, decide, lower_bound_from_stats},
    output_transfer::{PERMS, perm_from_index},
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, dispatch, generate,
    rules::{
        moving_skew::{MovingSkew, probe_lower},
        probe_root_lower,
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&MovingSkew, &mut node, EventMask::ROOT, &b);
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
fn mm244_exact_26_and_open_at_26() {
    let t = generate::mm(2, 4, 4).unwrap();
    let (out, elapsed) = run_rule(&t, 25, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x4x4 cap=25 must close via MovingSkew");
    };
    assert_eq!(step.name(), "MovingSkew");
    let (bytes, raw_len) = encode(&t, 25, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 25, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::MovingSkew(w) = &decoded else {
        panic!("expected Step::MovingSkew");
    };
    let stats = compute_stats(&t, w).unwrap();
    assert_eq!(stats.n, 4);
    assert_eq!(stats.m, 4);
    assert_eq!(stats.d, 16);
    assert_eq!(stats.d_tan, 16);
    assert_eq!(stats.l, 4);
    assert_eq!(stats.l_prime, 4);
    assert_eq!(decide(&stats, 25).unwrap(), Some(Reason::Moving));
    assert_eq!(decide(&stats, 26).unwrap(), None);
    eprintln!(
        "MM 2x4x4 cap=25: UNSAT via MovingSkew ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        bytes.len()
    );

    assert!(verify_bytes(&t, 26, &bytes).is_err());
    let (open, open_dt) = run_rule(&t, 26, 5);
    assert!(matches!(open, RuleOutcome::Open));
    eprintln!("MM 2x4x4 cap=26: Open in {open_dt:?}");
}

#[test]
fn mm245_ge_31_and_open_at_31() {
    let t = generate::mm(2, 4, 5).unwrap();
    let (out, elapsed) = run_rule(&t, 30, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x4x5 cap=30 must close via MovingSkew");
    };
    assert_eq!(step.name(), "MovingSkew");
    let (bytes, raw_len) = encode(&t, 30, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 30, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    eprintln!(
        "MM 2x4x5 cap=30: UNSAT via MovingSkew ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        bytes.len()
    );

    assert!(verify_bytes(&t, 31, &bytes).is_err());
    let (open, open_dt) = run_rule(&t, 31, 5);
    assert!(matches!(open, RuleOutcome::Open));
    eprintln!("MM 2x4x5 cap=31: Open in {open_dt:?}");
}

#[test]
fn mm236_mm235_mm234_and_mm333_boundaries() {
    for (m, n, p, unsat_cap, open_cap) in [
        (2usize, 3usize, 6usize, 29usize, 30usize),
        (2, 3, 5, 24, 25),
        (2, 3, 4, 19, 20),
        (3, 3, 3, 17, 18),
    ] {
        let t = generate::mm(m, n, p).unwrap();
        let (out, elapsed) = run_rule(&t, unsat_cap, 10);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM {m}x{n}x{p} cap={unsat_cap} must close via MovingSkew");
        };
        assert_eq!(step.name(), "MovingSkew");
        let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
        let vstart = Instant::now();
        let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        let velapsed = vstart.elapsed();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        eprintln!(
            "MM {m}x{n}x{p} cap={unsat_cap}: UNSAT via MovingSkew ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
            bytes.len()
        );

        assert!(verify_bytes(&t, open_cap, &bytes).is_err());
        let (open, _) = run_rule(&t, open_cap, 5);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM {m}x{n}x{p} cap={open_cap} must remain Open"
        );
    }
}

#[test]
fn random_invertible_basis_and_axis_permuted_mm244_close() {
    let base = generate::mm(2, 4, 4).unwrap();
    let mut rng = Rng(0x4141_2440_2027_0102);

    // 6 axis permutations with random coordinate permutations + 6 axis permutations
    // with full dense GL(a) x GL(b) x GL(c) invertible changes of basis (12 total,
    // plus 4 extra dense GL trials = 16 total).
    for idx in 0..16usize {
        let ap = PERMS[idx % PERMS.len()];
        let oriented = base.permute(ap.map(usize::from));
        let (kind, t) = if idx < 6 {
            ("coord-perm", permute_coords(&oriented, &mut rng))
        } else {
            ("dense-GL", apply_random_gl(&oriented, &mut rng))
        };
        let (out, elapsed) = run_rule(&t, 25, 10);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM 2x4x4 {kind} #{idx} perm={ap:?} cap=25 must close via MovingSkew");
        };
        assert_eq!(step.name(), "MovingSkew");
        let (bytes, raw_len) = encode(&t, 25, &step).unwrap();
        verify_bytes(&t, 25, &bytes).unwrap();
        assert!(verify_bytes(&t, 26, &bytes).is_err());
        let (open, _) = run_rule(&t, 26, 5);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM 2x4x4 {kind} #{idx} cap=26 must stay Open"
        );
        eprintln!(
            "MM 2x4x4 {kind} #{idx} perm={ap:?}: UNSAT@25 ({raw_len} B raw, {} B zstd) in {elapsed:?}, Open@26",
            bytes.len()
        );
    }
}

#[test]
fn probe_root_lower_and_frontier_skip() {
    for (name, t, min_lb, expect_rule) in [
        ("MM 2x4x4", generate::mm(2, 4, 4).unwrap(), 26usize, Some("MovingSkew")),
        ("MM 2x4x5", generate::mm(2, 4, 5).unwrap(), 31, None),
        ("MM 2x3x6", generate::mm(2, 3, 6).unwrap(), 30, None),
    ] {
        let low = *t.ranks().iter().max().unwrap();
        let b = Budget::new(500_000, Duration::from_secs(10));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, low, min_lb - 1, &b).expect("expected certified root lower bound");
        let dt = start.elapsed();
        assert_eq!(lb, min_lb, "{name} expected exact bound {min_lb}");
        if let Some(expected) = expect_rule {
            assert_eq!(step.name(), expected, "{name} expected {expected}");
        }
        let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
        eprintln!("{name} probe_root_lower: >= {lb} via {} in {dt:?}", step.name());

        let node = NodeState::new(t, min_lb - 1);
        let fb = Budget::new(500_000, Duration::from_secs(10));
        assert_eq!(
            MovingSkew.probe(&node, EventMask::GRID),
            Applicability::Skip
        );
        assert_eq!(
            MovingSkew.probe(&node, EventMask::MODEL),
            Applicability::Skip
        );
        assert_eq!(
            MovingSkew.probe(&node, EventMask::EXCLUSION_ADDED),
            Applicability::Skip
        );
        assert_eq!(
            MovingSkew.probe_with_budget(&node, EventMask::ROOT, &fb),
            Applicability::Run
        );
    }
}

#[test]
fn random_planted_rank_tensors_have_zero_false_unsat() {
    let mut rng = Rng(0xA57A_4141_5EED_0001);
    let b = Budget::new(500_000, Duration::from_secs(2));
    let mut tested = 0usize;
    let mut bounds = 0usize;

    // 48 random matched-block tensors with extra arbitrary first-axis slices + GL scrambling
    // (mirroring ASTRA Frontier controls.py admissible()).
    for idx in 0..48usize {
        let n = 2 + rng.range(3); // 2..=4
        let m = 2 + rng.range(3); // 2..=4
        let extra = 1 + rng.range(3); // 1..=3
        let a = 2 * n + extra;
        let b_dim = 2 * m;
        let c = n + m + 3 + rng.range(7);
        let mut t = TensorF2::zero([a, b_dim, c]);
        let mut planted = 0usize;
        for i in 0..n {
            for j in 0..m {
                let x = (1 + rng.range((1usize << c) - 1)) as u32;
                t.add([1u32 << i, 1u32 << (j + m), x]);
                t.add([1u32 << (i + n), 1u32 << j, x]);
                planted += 2;
            }
        }
        for i in (2 * n)..a {
            for j in 0..b_dim {
                let x = (1 + rng.range((1usize << c) - 1)) as u32;
                t.add([1u32 << i, 1u32 << j, x]);
                planted += 1;
            }
        }
        let scrambled = apply_random_gl(&t, &mut rng);
        // Check explicit planted witness never falsely excludes `planted`.
        let w = Witness {
            perm: [0, 1, 2],
            a_polys: (0..n).map(|i| vec![1u16 << i, 1u16 << (i + n)]).collect(),
            b_polys: (0..m).map(|j| vec![1u16 << j, 1u16 << (j + m)]).collect(),
        };
        if let Ok(st) = compute_stats(&t, &w) {
            let lb = lower_bound_from_stats(&st).unwrap();
            assert!(
                lb <= planted,
                "FALSE UNSAT on matched-block #{idx} dims={:?} planted={planted}: lb={lb}",
                t.dims
            );
            assert!(decide(&st, planted).unwrap().is_none());
            if lb > st.d {
                verify(&t, lb - 1, &Step::MovingSkew(Box::new(w))).unwrap();
            }
            bounds += 1;
        }
        // Also test autonomous discovery on the GL-scrambled tensor.
        if let Some((lb, step)) = probe_lower(&scrambled, 0, &b) {
            bounds += 1;
            assert!(
                lb <= planted,
                "FALSE UNSAT on scrambled matched-block #{idx} dims={:?} planted={planted}: lb={lb}",
                scrambled.dims
            );
            let (bytes, _) = encode(&scrambled, lb - 1, &step).unwrap();
            verify_bytes(&scrambled, lb - 1, &bytes).unwrap();
        }
        tested += 1;
    }

    // 48 unconstrained random planted-rank tensors in dims 2..=6.
    for idx in 0..48usize {
        let dims = [
            2 + rng.range(5),
            2 + rng.range(5),
            2 + rng.range(5),
        ];
        let r_plant = 1 + rng.range(18);
        let mut t = TensorF2::zero(dims);
        let mut count = 0usize;
        for k in 0..r_plant {
            let x = (1 + rng.range((1usize << dims[0]) - 1)) as u32;
            let y = (1 + rng.range((1usize << dims[1]) - 1)) as u32;
            let z = (1 + rng.range((1usize << dims[2]) - 1)) as u32;
            if idx % 9 == 0 && k + 1 == r_plant {
                continue;
            }
            t.add([x, y, z]);
            count += 1;
        }
        if let Some((lb, step)) = probe_lower(&t, 0, &b) {
            bounds += 1;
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
    eprintln!("planted-rank check: {tested} tensors tested, {bounds} certified checks, 0 false UNSAT");
}

#[test]
fn decision_arithmetic_matches_astra_mm244_and_overflow_safe() {
    // MM 2x4x4 exact invariants from ASTRA_FRONTIER_REPORT.md §2.5.
    let s = Stats {
        n: 4,
        m: 4,
        d: 16,
        d_tan: 16,
        l: 4,
        l_prime: 4,
    };
    assert_eq!(lower_bound_from_stats(&s).unwrap(), 26);
    assert_eq!(decide(&s, 25).unwrap(), Some(Reason::Moving));
    assert_eq!(decide(&s, 26).unwrap(), None);

    // Moving equivalence does not trigger when delta = m^2 - D >= m - 3 (delta=1, m=4).
    let s_delta1 = Stats {
        n: 4,
        m: 4,
        d: 16,
        d_tan: 15,
        l: 4,
        l_prime: 4,
    };
    assert_eq!(decide(&s_delta1, 25).unwrap(), None);

    // Invalid dimensions rejected cleanly.
    let bad = Stats {
        n: 1,
        m: 4,
        d: 4,
        d_tan: 4,
        l: 1,
        l_prime: 1,
    };
    assert!(decide(&bad, 10).is_err());

    // Overflow-safe large cap fails closed with an error rather than panicking or accepting.
    assert!(decide(&s, usize::MAX / 2).is_err());
}

#[test]
fn adversarial_tampered_witnesses_are_rejected() {
    let t = generate::mm(2, 4, 4).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 25, 10).0 else {
        panic!("MM 2x4x4 cap=25 must close");
    };
    let (bytes, _) = encode(&t, 25, &step).unwrap();
    verify_bytes(&t, 25, &bytes).unwrap();

    // cap+1 replay (raw and validly re-bound).
    assert!(verify_bytes(&t, 26, &bytes).is_err());
    let (rebound, _) = encode(&t, 26, &step).unwrap();
    assert!(verify_bytes(&t, 26, &rebound).is_err());
    assert!(verify_bytes(&t, 25, &rebound).is_err());

    // Truncated and bit-flipped zstd frames.
    assert!(verify_bytes(&t, 25, &bytes[..bytes.len() - 1]).is_err());
    for pos in [0usize, 5, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[pos] ^= 0x40;
        assert!(verify_bytes(&t, 25, &flipped).is_err());
    }

    let Step::MovingSkew(w) = step else {
        panic!("expected Step::MovingSkew");
    };
    let raw_payload = w.pack().unwrap();
    assert_eq!(*Witness::unpack(w.perm, &raw_payload).unwrap(), *w);

    // Trailing / truncated payload rejected.
    let mut trailing = raw_payload.clone();
    trailing.push(0);
    assert!(Witness::unpack(w.perm, &trailing).is_err());
    assert!(Witness::unpack(w.perm, &raw_payload[..raw_payload.len() - 1]).is_err());

    // Bad n, m, len_a, len_b bounds rejected.
    for (idx, bad_val) in [(0usize, 1u8), (0, 17), (1, 1), (1, 17), (2, 1), (2, 10), (3, 1), (3, 10)] {
        let mut mutated = raw_payload.clone();
        mutated[idx] = bad_val;
        assert!(Witness::unpack(w.perm, &mutated).is_err(), "header[{idx}]={bad_val} must fail");
    }

    // Bad permutation index / repeated axis.
    let mut bad_perm = w.clone();
    bad_perm.perm = [0, 0, 2];
    assert!(bad_perm.pack().is_err());
    assert!(verify(&t, 25, &Step::MovingSkew(bad_perm)).is_err());
    assert!(perm_from_index(6).is_err());

    // Every single bit flip in a_polys and b_polys must fail verification.
    for i in 0..w.a_polys.len() {
        for p in 0..w.a_polys[i].len() {
            for bit in 0..16u16 {
                let mut mutated = w.clone();
                mutated.a_polys[i][p] ^= 1u16 << bit;
                assert!(
                    verify(&t, 25, &Step::MovingSkew(mutated)).is_err(),
                    "single bit flip a_polys[{i}][{p}] bit {bit} accepted"
                );
            }
        }
    }
    for j in 0..w.b_polys.len() {
        for p in 0..w.b_polys[j].len() {
            for bit in 0..16u16 {
                let mut mutated = w.clone();
                mutated.b_polys[j][p] ^= 1u16 << bit;
                assert!(
                    verify(&t, 25, &Step::MovingSkew(mutated)).is_err(),
                    "single bit flip b_polys[{j}][{p}] bit {bit} accepted"
                );
            }
        }
    }

    // Explicit dependent a_polys / b_polys rejected with clear error.
    let mut dep_a = w.clone();
    dep_a.a_polys[0] = dep_a.a_polys[1].clone();
    let (z, _) = encode(&t, 25, &Step::MovingSkew(dep_a)).unwrap();
    assert!(
        verify_bytes(&t, 25, &z)
            .unwrap_err()
            .to_string()
            .contains("not K-independent")
    );

    let mut dep_b = w.clone();
    dep_b.b_polys[0] = dep_b.b_polys[1].clone();
    let (z, _) = encode(&t, 25, &Step::MovingSkew(dep_b)).unwrap();
    assert!(
        verify_bytes(&t, 25, &z)
            .unwrap_err()
            .to_string()
            .contains("not K-independent")
    );

    // Zero contraction holds on a zero tensor, so binary freeness specifically fails.
    let zero_t = TensorF2::zero([8, 8, 16]);
    let (z, _) = encode(&zero_t, 25, &Step::MovingSkew(w.clone())).unwrap();
    assert!(
        verify_bytes(&zero_t, 25, &z)
            .unwrap_err()
            .to_string()
            .contains("freeness")
    );

    // Non-zero T(a_i, b_j) specifically fails (swap coeff of a_0[0] with a_0[1] so independent
    // still holds, yet T(a_0, b_0) != 0).
    let mut bad_conv = w.clone();
    bad_conv.a_polys[0].swap(0, 1);
    let (z, _) = encode(&t, 25, &Step::MovingSkew(bad_conv)).unwrap();
    assert!(
        verify_bytes(&t, 25, &z)
            .unwrap_err()
            .to_string()
            .contains("nonzero contraction")
    );
}
