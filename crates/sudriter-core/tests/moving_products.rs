//! End-to-end tests for universal `MovingProducts` (SDT v2 opcode 42).
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2, encode,
    moving_products::{
        ChildSpec, PlaneBinding, Stats, Witness, decide, parse_chart, rref_subspaces,
        subspace_count,
    },
    output_transfer::{PERMS, perm_from_index},
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, dispatch, generate,
    rules::{
        moving_products::{MovingProducts, probe_lower},
        probe_root_lower,
    },
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&MovingProducts, &mut node, EventMask::ROOT, &b);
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
fn canonical_mm_benchmarks_unsat_and_open() {
    let cases = [
        (4usize, 4usize, 4usize, 35usize, 36usize, true),
        (3, 4, 4, 30, 31, false),
        (3, 3, 4, 25, 26, true),
        (2, 4, 4, 25, 26, false),
        (2, 4, 5, 31, 32, false),
        (2, 5, 5, 37, 38, false),
        (2, 3, 7, 34, 35, false),
        (2, 3, 8, 39, 40, false),
        (2, 3, 9, 44, 45, false),
        (3, 3, 3, 19, 20, true),
        (5, 5, 5, 54, 55, true),
    ];
    for (a, b, c, unsat_cap, open_cap, expect_child) in cases {
        let t = generate::mm(a, b, c).unwrap();
        let (out, elapsed) = run_rule(&t, unsat_cap, 15);
        let RuleOutcome::Excluded(step) = out else {
            panic!("MM {a}x{b}x{c} cap={unsat_cap} must close via MovingProducts");
        };
        assert_eq!(step.name(), "MovingProducts");
        let (bytes, raw_len) = encode(&t, unsat_cap, &step).unwrap();
        let vstart = Instant::now();
        let (decoded, decoded_len) = verify_bytes(&t, unsat_cap, &bytes).unwrap();
        let velapsed = vstart.elapsed();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        if expect_child {
            let Step::MovingProducts(w) = &decoded else {
                panic!("expected Step::MovingProducts");
            };
            assert!(
                w.child.is_some(),
                "MM {a}x{b}x{c} cap={unsat_cap} expected recursive child proof"
            );
        }
        eprintln!(
            "MM {a}x{b}x{c} cap={unsat_cap}: UNSAT ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
            bytes.len()
        );

        assert!(verify_bytes(&t, open_cap, &bytes).is_err());
        let (open, open_dt) = run_rule(&t, open_cap, 5);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM {a}x{b}x{c} cap={open_cap} must remain Open (got in {open_dt:?})"
        );
    }
}

#[test]
fn random_basis_and_axis_permuted_mm_close() {
    let mut rng = Rng(0x4242_5052_4F44_2027);
    let specs = [
        (3usize, 3usize, 4usize, 25usize, 26usize),
        (3, 4, 4, 30, 31),
        (4, 4, 4, 35, 36),
        (2, 4, 5, 31, 32),
        (2, 3, 7, 34, 35),
    ];
    for (a, b, c, unsat_cap, open_cap) in specs {
        let base = generate::mm(a, b, c).unwrap();
        for trial in 0..4usize {
            let ap = PERMS[(trial + a + b) % PERMS.len()];
            let oriented = base.permute(ap.map(usize::from));
            let (kind, t) = if trial < 2 {
                ("coord-perm", permute_coords(&oriented, &mut rng))
            } else {
                ("dense-GL", apply_random_gl(&oriented, &mut rng))
            };
            let (out, elapsed) = run_rule(&t, unsat_cap, 15);
            let RuleOutcome::Excluded(step) = out else {
                panic!("MM {a}x{b}x{c} {kind} #{trial} perm={ap:?} cap={unsat_cap} must close");
            };
            assert_eq!(step.name(), "MovingProducts");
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
fn probe_root_lower_and_frontier_gate() {
    for (name, t, expected_lb) in [
        ("MM 4x4x4", generate::mm(4, 4, 4).unwrap(), 36usize),
        ("MM 3x4x4", generate::mm(3, 4, 4).unwrap(), 31),
        ("MM 3x3x4", generate::mm(3, 3, 4).unwrap(), 26),
        ("MM 2x4x4", generate::mm(2, 4, 4).unwrap(), 26),
        ("MM 2x4x5", generate::mm(2, 4, 5).unwrap(), 32),
        ("MM 2x5x5", generate::mm(2, 5, 5).unwrap(), 38),
        ("MM 2x3x7", generate::mm(2, 3, 7).unwrap(), 35),
        ("MM 2x3x8", generate::mm(2, 3, 8).unwrap(), 40),
        ("MM 2x3x9", generate::mm(2, 3, 9).unwrap(), 45),
        ("MM 3x3x3", generate::mm(3, 3, 3).unwrap(), 21),
    ] {
        let low = *t.ranks().iter().max().unwrap();
        let b = Budget::new(500_000, Duration::from_secs(15));
        let start = Instant::now();
        let (lb, step) =
            probe_root_lower(&t, low, expected_lb - 1, &b).expect("expected root lower bound");
        let dt = start.elapsed();
        assert_eq!(lb, expected_lb, "{name} expected >= {expected_lb}, got {lb}");
        let (bytes, _) = encode(&t, lb - 1, &step).unwrap();
        verify_bytes(&t, lb - 1, &bytes).unwrap();
        eprintln!("{name} probe_root_lower: >= {lb} via {} in {dt:?}", step.name());

        let node = NodeState::new(t, expected_lb - 1);
        let fb = Budget::new(500_000, Duration::from_secs(5));
        assert_eq!(MovingProducts.probe(&node, EventMask::GRID), Applicability::Skip);
        assert_eq!(MovingProducts.probe(&node, EventMask::MODEL), Applicability::Skip);
        assert_eq!(
            MovingProducts.probe(&node, EventMask::EXCLUSION_ADDED),
            Applicability::Skip
        );
        assert_eq!(
            MovingProducts.probe_with_budget(&node, EventMask::ROOT, &fb),
            Applicability::Run
        );
    }
}

#[test]
fn random_planted_rank_tensors_have_zero_false_unsat() {
    let mut rng = Rng(0xA57A_4242_5EED_9999);
    let b = Budget::new(500_000, Duration::from_secs(2));
    let mut tested = 0usize;
    let mut certified = 0usize;

    // 48 matched-block tensors with extra arbitrary first-axis slices + GL scrambling.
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
        let w = Witness {
            perm: [0, 1, 2],
            v: 1,
            powers: vec![vec![0], vec![1]],
            a_polys: (0..n).map(|i| vec![1u32 << i, 1u32 << (i + n)]).collect(),
            b_polys: (0..m).map(|j| vec![1u32 << j, 1u32 << (j + m)]).collect(),
            probes: vec![1],
            transfers: Vec::new(),
            child: None,
            children: Vec::new(),
        };
        if let Ok(data) = parse_chart(&t, &w) {
            assert!(
                !decide(&data.stats, planted).unwrap(),
                "FALSE UNSAT on matched-block #{idx} dims={:?} planted={planted}",
                t.dims
            );
            certified += 1;
        }
        let scrambled = apply_random_gl(&t, &mut rng);
        if let Some((lb, step)) = probe_lower(&scrambled, 0, &b) {
            certified += 1;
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
        let dims = [2 + rng.range(5), 2 + rng.range(5), 2 + rng.range(5)];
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
            certified += 1;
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
    eprintln!("planted-rank check: {tested} tensors tested, {certified} certified checks, 0 false UNSAT");
}

#[test]
fn audit_hardenings_and_overflow_safety() {
    // Hardening #2 (#153): §4 Step 3 gluing must compare against w_ord (with w_ord > 0),
    // NOT total probe count w!
    // With n=4, m=4, d=16, defect=0, ordinary=16:
    //   m - 1 - defect = 3.
    //   With w_ord = 2 and total w = 3:
    //     old `> w` (3 > 3) would NOT fire square-glue;
    //     hardened `> w_ord` (3 > 2) DOES fire square-glue!
    // With n=4, m=5, d=20, ordinary=19 (defect=1), full=false, g_rank=20, row_rank=8, cap=28 (h=3):
    //   m - 1 - defect = 3; g_excess = 20 - 8 - 3 = 9, g_cost = 9 / 3 = 3, kh = 9, p_hi = 6 = p_lo.
    //   So (q, rho, p) = (3, 3, 6) is the sole tuple with k=3, rho=k.
    //   2*defect = 2 < (n-1)*(n-2) = 6, so Step 3 rectangular-glue fires iff w_ord > 0 && 3 > w_ord.
    //   With w=3, w_ord=3: old `> w` and hardened `> w_ord` both stay OPEN (false).
    //   With w=3, w_ord=2: old `> w` (3>3) stays OPEN, hardened `> w_ord` (3>2) returns UNSAT (true)!
    //   With w=3, w_ord=0: hardened `w_ord > 0` guard stays OPEN (false)!
    let base = Stats {
        n: 4,
        m: 5,
        b: 10,
        d: 20,
        g_rank: 20,
        row_rank: 8,
        ordinary: 19,
        w: 3,
        w_ord: 3,
        full: false,
        nu: 0,
        iso: false,
        width: 0,
        binary: false,
        floor: 0,
        child_count: 0,
        loss: 0,
        points: None,
    };
    assert!(!decide(&base, 28).unwrap(), "w_ord=3 must not trigger gluing");
    let mut s_word2 = base.clone();
    s_word2.w_ord = 2;
    assert!(decide(&s_word2, 28).unwrap(), "w_ord=2 must trigger rectangular gluing");
    let mut s_word0 = base.clone();
    s_word0.w_ord = 0;
    assert!(!decide(&s_word0, 28).unwrap(), "w_ord=0 must not trigger gluing");
    // Overflow safety on huge cap fails closed with Err.
    assert!(decide(&base, usize::MAX / 2).is_err());

    // Hardening #1 (#153): row-group with dim == 0 MUST be rejected when child is present.
    let t = TensorF2::zero([4, 4, 4]);
    let bad_empty = Witness {
        perm: [0, 1, 2],
        v: 1,
        powers: vec![vec![0], vec![1]],
        a_polys: vec![vec![1, 2], vec![4, 8]],
        b_polys: vec![vec![1, 2], vec![4, 8]],
        probes: vec![1],
        transfers: vec![vec![2, 8]],
        child: Some(ChildSpec::Shared { codim: 1, l_g: 1 }),
        children: vec![Step::Flat(0)],
    };
    assert!(parse_chart(&t, &bad_empty).is_err());
    // Verify subspace counts match Gaussian binomials.
    assert_eq!(subspace_count(3, 2).unwrap(), 7);
    assert_eq!(subspace_count(4, 2).unwrap(), 35);
    assert_eq!(subspace_count(5, 3).unwrap(), 155);
}

#[test]
fn explicit_plane_bindings_and_tamper_suite() {
    let t = generate::mm(3, 3, 4).unwrap();
    let RuleOutcome::Excluded(step) = run_rule(&t, 25, 10).0 else {
        panic!("MM 3x3x4 cap=25 must close");
    };
    let (bytes, _) = encode(&t, 25, &step).unwrap();
    verify_bytes(&t, 25, &bytes).unwrap();

    // 1. cap+1 replay (raw and validly re-bound).
    assert!(verify_bytes(&t, 26, &bytes).is_err());
    let (rebound, _) = encode(&t, 26, &step).unwrap();
    assert!(verify_bytes(&t, 26, &rebound).is_err());
    assert!(verify_bytes(&t, 25, &rebound).is_err());

    // 2. Truncated and bit-flipped zstd frames.
    assert!(verify_bytes(&t, 25, &bytes[..bytes.len() - 1]).is_err());
    for pos in [0usize, 5, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[pos] ^= 0x40;
        assert!(verify_bytes(&t, 25, &flipped).is_err());
    }

    let Step::MovingProducts(w) = step else {
        panic!("expected Step::MovingProducts");
    };
    let meta = w.pack_meta().unwrap();
    let (decoded_meta, nc) = Witness::unpack_meta(w.perm, &meta).unwrap();
    assert_eq!(nc, w.children.len());
    assert_eq!(decoded_meta.powers, w.powers);

    // 3. Trailing / truncated metadata bytes and invalid perm index.
    let mut trailing = meta.clone();
    trailing.push(0);
    assert!(Witness::unpack_meta(w.perm, &trailing).is_err());
    assert!(Witness::unpack_meta(w.perm, &meta[..meta.len() - 1]).is_err());
    assert!(perm_from_index(6).is_err());

    // 4. Noncanonical varint in metadata (trailing 0x00 with continuation bit).
    let mut bad_var = meta.clone();
    // Replace first mask varint (offset 8 + v*num_monos) with [0x81, 0x00].
    let off = 8 + usize::from(w.v) * w.powers.len();
    bad_var[off] = 0x80;
    bad_var.insert(off + 1, 0x00);
    assert!(Witness::unpack_meta(w.perm, &bad_var).is_err());

    // 5. Weakened child cap rejected (l_g - 1).
    if let Some(ChildSpec::Shared { codim, l_g }) = w.child {
        let mut weak = w.clone();
        weak.child = Some(ChildSpec::Shared {
            codim,
            l_g: l_g - 1,
        });
        assert!(verify(&t, 25, &Step::MovingProducts(weak)).is_err());

        // 6. Explicit bindings round-trip cleanly and reject tampering.
        let nplanes = rref_subspaces(w.a_polys.len(), w.a_polys.len() - usize::from(codim))
            .unwrap()
            .len();
        let mut exp_ok = w.clone();
        exp_ok.child = Some(ChildSpec::Explicit {
            codim,
            num_children: 1,
            bindings: (0..nplanes)
                .map(|_| PlaneBinding { l_g, child_idx: 0 })
                .collect(),
        });
        let (ez, _) = encode(&t, 25, &Step::MovingProducts(exp_ok.clone())).unwrap();
        verify_bytes(&t, 25, &ez).unwrap();

        // Unreferenced second child proof rejected.
        let mut dangling = exp_ok.clone();
        dangling.child = Some(ChildSpec::Explicit {
            codim,
            num_children: 2,
            bindings: (0..nplanes)
                .map(|_| PlaneBinding { l_g, child_idx: 0 })
                .collect(),
        });
        dangling.children.push(w.children[0].clone());
        assert!(verify(&t, 25, &Step::MovingProducts(dangling)).is_err());

        // Mismatched l_g on two planes sharing child_idx=0 rejected.
        let mut mismatch_lg = exp_ok;
        if let Some(ChildSpec::Explicit { bindings, .. }) = &mut mismatch_lg.child {
            bindings[1].l_g = l_g - 1;
        }
        assert!(verify(&t, 25, &Step::MovingProducts(mismatch_lg)).is_err());
    } else {
        panic!("MM 3x3x4 expected shared child");
    }

    // 7. Broken Hasse balance on mixed jet (1, 1): T(a, b) == 0 identically, yet
    // T(d_1 a, d_2 b) + T(d_2 a, d_1 b) != 0!
    // Construct a 2x2 tensor with a_0 = e_0 + t1 e_1 + t2 e_2, b_0 = e_0 + t2 e_3 + t1 e_4
    // where T(e_1, e_3) = 1 != T(e_2, e_4) = 0 -> T(a, b) = t1 t2 (make T(e_0, e_0)=0, cancel
    // product via e_5):
    let mut jt = TensorF2::zero([4, 4, 4]);
    // Make T(a_0, b_0) == 0 identically while T(d1 a_0, d2 b_0) != T(d2 a_0, d1 b_0):
    // a_0 = e_0 + t1 e_1 + t2 e_2 + t1 t2 e_3 (wait: e_0..e_3)
    // b_0 = e_0 + t1 e_1 + t2 e_2
    // Coeff of t1*t2 in T(a_0, b_0) is T(e_1, e_2) ^ T(e_2, e_1) ^ T(e_3, e_0).
    // Set T(e_1, e_2) = 1, T(e_3, e_0) = 1 (all else 0).
    // Then T(a_0, b_0) = (1 ^ 1) t1 t2 = 0 identically!
    // Yet for eta = (1, 1):
    //   act = [F, F, F, T] (only t1 t2 dominates (1,1)).
    //   T(D^{11} a_0, b_0) = T(e_3, e_0) = 1, while T(a_0, D^{11} b_0) = 0 -> unbalanced!
    jt.add([1 << 1, 1 << 2, 1]);
    jt.add([1 << 3, 1 << 0, 1]);
    jt.add([1 << 0, 1 << 3, 2]);
    let bad_jet = Witness {
        perm: [0, 1, 2],
        v: 2,
        powers: vec![vec![0, 0], vec![1, 0], vec![0, 1], vec![1, 1]],
        a_polys: vec![vec![1, 2, 4, 8], vec![2, 0, 0, 0]],
        b_polys: vec![vec![1, 2, 4, 0], vec![8, 0, 0, 0]],
        probes: vec![1, 2, 3],
        transfers: Vec::new(),
        child: None,
        children: Vec::new(),
    };
    let err = parse_chart(&jt, &bad_jet).unwrap_err().to_string();
    assert!(
        err.contains("unbalanced Hasse jet"),
        "expected unbalanced Hasse jet error, got: {err}"
    );

    // 8. Broken transfer (does not stay in common range) and broken freeness (zero tensor).
    let mut bad_tx = w.clone();
    bad_tx.transfers[0][0] = bad_tx.a_polys[0][0]; // collides with mats[0] -> fails joint rank
    assert!(parse_chart(&t, &bad_tx).is_err());

    let zero_t = TensorF2::zero(t.dims);
    assert!(verify(&zero_t, 25, &Step::MovingProducts(w.clone())).is_err());

    // 9. Broken contraction (swap constant and moving coefficient of a_0).
    let mut bad_conv = w.clone();
    bad_conv.a_polys[0].swap(0, 1);
    assert!(
        verify(&t, 25, &Step::MovingProducts(bad_conv))
            .unwrap_err()
            .to_string()
            .contains("nonzero contraction")
    );

    // 10. Dependent left list fails constant full-rank check.
    let mut dep = w;
    dep.a_polys[0] = dep.a_polys[1].clone();
    assert!(
        verify(&t, 25, &Step::MovingProducts(dep))
            .unwrap_err()
            .to_string()
            .contains("not full rank")
    );
}
