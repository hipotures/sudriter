//! End-to-end tests for universal `AnisotropicKrawtchouk` (SDT v2 opcode 43).
use std::time::Duration;
use sudriter_cert::{
    Step, TensorF2,
    anisotropic_krawtchouk::{DualTerm, Witness},
    encode, rank, verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, RuleOutcome, generate,
    rules::{
        anisotropic_krawtchouk::{
            AnisotropicKrawtchouk, exclude_anisotropic_only, exclude_cut_parity_only, probe_lower,
        },
        pencil_dual, weight_distribution,
    },
};

/// Simple deterministic PRNG (SplitMix64) for reproducible random tensors.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

/// Python `random.Random` Mersenne-Twister is unnecessary for general tests; we
/// search a small deterministic family of random tensors and check exact claims.
fn random_tensor(dims: [usize; 3], seed: u64) -> TensorF2 {
    let mut rng = Rng(seed);
    let [a, b, c] = dims;
    let mask = (1u64 << c) - 1;
    let bits = (0..a * b)
        .map(|_| (rng.next_u64() & mask) as u32)
        .collect();
    TensorF2 { dims, bits }
}

fn planted_tensor(dims: [usize; 3], r_plant: usize, seed: u64) -> (TensorF2, Vec<[u32; 3]>) {
    let mut rng = Rng(seed);
    let [a, b, c] = dims;
    let mut t = TensorF2::zero(dims);
    let mut terms = Vec::with_capacity(r_plant);
    for _ in 0..r_plant {
        let x = (rng.gen_range((1 << a) - 1) + 1) as u32;
        let y = (rng.gen_range((1 << b) - 1) + 1) as u32;
        let z = (rng.gen_range((1 << c) - 1) + 1) as u32;
        let term = [x, y, z];
        t.add(term);
        terms.push(term);
    }
    assert!(t.verified(&terms));
    (t, terms)
}

fn random_invertible_matrix(n: usize, rng: &mut Rng) -> Vec<u32> {
    let mask = (1u32 << n) - 1;
    loop {
        let rows: Vec<u32> = (0..n).map(|_| rng.next_u64() as u32 & mask).collect();
        if rank(rows.iter().copied()) == n {
            return rows;
        }
    }
}

fn wd_lower(t: &TensorF2, axis: usize, start: usize, end: usize) -> usize {
    let b = Budget::new(100_000, Duration::from_secs(5));
    let mut r = start;
    while r <= end {
        let mut node = NodeState::new(t.clone(), r);
        let RuleOutcome::Excluded(step) =
            weight_distribution::WeightDistribution.apply(&mut node, b.clone())
        else {
            return r;
        };
        let _ = axis;
        verify(t, r, &step).unwrap();
        r += 1;
    }
    r
}

fn ak_dual_lower(t: &TensorF2, axis: usize, start: usize, end: usize) -> usize {
    let mut r = start;
    while r <= end {
        if let Some(step) = exclude_anisotropic_only(t, axis, r) {
            let (bytes, _) = encode(t, r, &step).unwrap();
            let (decoded, _) = verify_bytes(t, r, &bytes).unwrap();
            assert_eq!(decoded, step);
            r += 1;
        } else {
            return r;
        }
    }
    r
}

#[test]
fn cut_parity_strictly_improves_over_wd_on_dense_random_6x6x6() {
    // Exact ASTRA_ETG_F2 D6x6x6-0 fixture (WD = 12, CutParity = 13).
    let d6_0 = TensorF2 {
        dims: [6, 6, 6],
        bits: vec![
            5, 34, 47, 56, 36, 48, 17, 8, 61, 39, 21, 55, 49, 34, 47, 3, 5, 32,
            38, 1, 9, 31, 3, 58, 53, 20, 17, 42, 51, 43, 15, 7, 24, 13, 13, 26,
        ],
    };
    let wd0 = wd_lower(&d6_0, 0, 6, 16);
    assert_eq!(wd0, 12, "expected WD=12 on ASTRA D6x6x6-0");
    let step = exclude_cut_parity_only(&d6_0, 0, 12)
        .expect("CutParity must exclude cap=12 on ASTRA D6x6x6-0");
    let (bytes, _) = encode(&d6_0, 12, &step).unwrap();
    let (decoded, _) = verify_bytes(&d6_0, 12, &bytes).unwrap();
    assert_eq!(decoded, step);
    assert!(matches!(
        decoded,
        Step::AnisotropicKrawtchouk(_, w) if matches!(*w, Witness::CutParity { .. })
    ));
    eprintln!("CutParity closed ASTRA D6x6x6-0 cap=12 (>=13, beats WD=12) in {} bytes", bytes.len());
}

#[test]
fn etg_ak_strictly_beats_wd_and_pencil_dual_on_dense_5x5x5_and_6x6x6() {
    let b = Budget::new(100_000, Duration::from_secs(5));
    let mut beat_5 = false;
    for seed in 1u64..40 {
        let t = random_tensor([5, 5, 5], 50_000 + seed);
        let wd = wd_lower(&t, 0, 5, 13);
        let pd = pencil_dual::lower_bound_until(&t, None, &b)
            .map(|(lb, _, _)| lb)
            .unwrap_or(0);
        let base = wd.max(pd);
        if let Some(step) = exclude_anisotropic_only(&t, 0, base) {
            let (bytes, _) = encode(&t, base, &step).unwrap();
            let (decoded, _) = verify_bytes(&t, base, &bytes).unwrap();
            assert_eq!(decoded, step);
            assert!(verify_bytes(&t, base + 1, &bytes).is_err());
            eprintln!("ETG-AK beat max(WD={wd}, PD={pd}) on 5x5x5 seed={}: {base} -> {}", 50_000 + seed, base + 1);
            beat_5 = true;
            break;
        }
    }
    assert!(beat_5, "expected ETG-AK to strictly beat max(WD, PD) on a dense 5x5x5 tensor");

    let mut beat_6 = false;
    for seed in 1u64..40 {
        let t = random_tensor([6, 6, 6], 60_000 + seed);
        let wd = wd_lower(&t, 0, 6, 15);
        let pd = pencil_dual::lower_bound_until(&t, None, &b)
            .map(|(lb, _, _)| lb)
            .unwrap_or(0);
        let base = wd.max(pd);
        if let Some(step) = exclude_anisotropic_only(&t, 0, base) {
            let (bytes, _) = encode(&t, base, &step).unwrap();
            let (decoded, _) = verify_bytes(&t, base, &bytes).unwrap();
            assert_eq!(decoded, step);
            eprintln!("ETG-AK beat max(WD={wd}, PD={pd}) on 6x6x6 seed={}: {base} -> {}", 60_000 + seed, base + 1);
            beat_6 = true;
            break;
        }
    }
    assert!(beat_6, "expected ETG-AK to strictly beat max(WD, PD) on a dense 6x6x6 tensor");
}

#[test]
fn universal_verifier_certifies_mm333_above_wd() {
    // Exact universal zero-trust AnisotropicDual proof on MM 3x3x3 (9x9x9, axis 0)
    // at cap = 16 (>= 17, strictly beating Op 31 WD = 16 with ZERO pencils!).
    // Uses only j in {1, 16} with integer weights mu = 12 (v = 0), 2 (rank-2 v),
    // and 1 (rank-3 v) — 926 sparse terms total, verified per-mask without any
    // knowledge of MM inside `sudriter-cert`.
    let t = generate::mm(3, 3, 3).unwrap();
    let wd_lb = wd_lower(&t, 0, 14, 19);
    assert_eq!(wd_lb, 16, "expected WD baseline 16 on MM 3x3x3");

    let mut terms = Vec::with_capacity(926);
    for j in [1u16, 16u16] {
        for v in 0u32..512 {
            let rk = rank([v & 7, (v >> 3) & 7, (v >> 6) & 7]);
            let mu = match rk {
                0 => 12,
                2 => 2,
                3 => 1,
                _ => 0,
            };
            if mu > 0 {
                terms.push(DualTerm { j, v, mu });
            }
        }
    }
    assert_eq!(terms.len(), 926);
    let wit = Box::new(Witness::AnisotropicDual {
        use_parity: false,
        terms,
        pencils: vec![],
    });
    let step = Step::AnisotropicKrawtchouk(0, wit);
    let (bytes, _) = encode(&t, 16, &step).unwrap();
    let (decoded, _) = verify_bytes(&t, 16, &bytes).unwrap();
    assert_eq!(decoded, step);
    assert!(verify_bytes(&t, 17, &bytes).is_err());
    eprintln!(
        "MM 3x3x3 cap=16 (>=17, beats WD=16, 0 pencils) certified by AnisotropicDual ({} bytes)",
        bytes.len()
    );
}

#[test]
fn zero_false_unsat_on_60_planted_rank_tensors() {
    let mut beats_both = 0usize;
    let b = Budget::new(100_000, Duration::from_secs(5));
    for idx in 0..60usize {
        let dims = [[4, 5, 5], [5, 5, 5], [5, 6, 6]][idx % 3];
        let r_plant = [7, 8, 9, 10, 11, 12][idx % 6];
        let (t, terms) = planted_tensor(dims, r_plant, 9000 + idx as u64);
        assert!(t.verified(&terms));
        // Must NEVER exclude the planted rank `r_plant` on ANY axis!
        for axis in 0..3 {
            if dims[axis] <= 6 {
                assert!(
                    exclude_cut_parity_only(&t, axis, r_plant).is_none(),
                    "FALSE UNSAT (CutParity) idx={idx} axis={axis} dims={dims:?} r={r_plant}"
                );
                assert!(
                    exclude_anisotropic_only(&t, axis, r_plant).is_none(),
                    "FALSE UNSAT (AnisotropicDual) idx={idx} axis={axis} dims={dims:?} r={r_plant}"
                );
            }
        }
        // Check if ETG-AK beats max(WD, PD) at axis 0.
        let wd = wd_lower(&t, 0, 1, r_plant);
        let pd = pencil_dual::lower_bound_until(&t, None, &b)
            .map(|(lb, _, _)| lb)
            .unwrap_or(0);
        let base = wd.max(pd);
        if base < r_plant && exclude_anisotropic_only(&t, 0, base).is_some() {
            beats_both += 1;
        }
    }
    eprintln!("60 planted-rank tensors: 0/60 false UNSAT, ETG-AK beat max(WD, PD) on {beats_both}/60");
}

#[test]
fn gl_basis_invariance_and_frontier_gate() {
    let base_t = random_tensor([5, 5, 5], 7777);
    let base_lb = ak_dual_lower(&base_t, 0, 5, 13);
    let mut rng = Rng(8888);
    let ma = random_invertible_matrix(5, &mut rng);
    let mb = random_invertible_matrix(5, &mut rng);
    let mc = random_invertible_matrix(5, &mut rng);
    let transformed = base_t.map(0, &ma).map(1, &mb).map(2, &mc);
    let trans_lb = ak_dual_lower(&transformed, 0, 5, 13);
    assert_eq!(base_lb, trans_lb, "AnisotropicKrawtchouk must be GL(a)xGL(b)xGL(c) invariant");

    // Frontier gate: skipped on frontier descendants, runs on root!
    let b_root = Budget::new(50_000, Duration::from_secs(2));
    let mut b_front = Budget::new(50_000, Duration::from_secs(2));
    let _ = &mut b_front;
    let node = NodeState::new(base_t.clone(), base_lb - 1);
    assert_eq!(
        AnisotropicKrawtchouk.probe_with_budget(&node, EventMask::ROOT, &b_root),
        Applicability::Run
    );
    assert_eq!(
        AnisotropicKrawtchouk.probe(&node, EventMask::GRID),
        Applicability::Skip
    );
    let (lb, step) = probe_lower(&base_t, 5, 13, &b_root).expect("expected certified probe_lower");
    assert_eq!(lb, base_lb);
    verify(&base_t, lb - 1, &step).unwrap();
}
