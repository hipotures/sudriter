//! End-to-end soundness, tamper, and MM(3,3,3) tests for universal pure-leaf
//! `OrbitResidual` (SDT v2 opcode 46).
use std::collections::VecDeque;
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2, encode,
    orbit_residual::{
        Budgets, Gen, Graph, Hints, MAX_BYTES, MAX_CAP, MAX_GENS_PER_LIST, MAX_NODES, Solver,
        State, Witness, ident, run_trial, verify as verify_or, verify_with_budgets,
    },
    output_transfer::PERMS,
    verify, verify_bytes,
};
use sudriter_core::{
    Applicability, Budget, EventMask, NodeState, Rule, generate,
    rules::orbit_residual::{OrbitResidual, try_prove},
};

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
        if u != 0 && v != 0 && w != 0 {
            t.add([u, v, w]);
        }
    }
    t
}

fn pack_tensor_id(t: &TensorF2) -> usize {
    let c = t.dims[2];
    let mut id = 0usize;
    for (idx, &v) in t.bits.iter().enumerate() {
        id |= (v as usize) << (idx * c);
    }
    id
}

fn unpack_tensor_id(dims: [usize; 3], id: usize) -> TensorF2 {
    let [a, b, c] = dims;
    let mask = (1usize << c) - 1;
    let mut bits = Vec::with_capacity(a * b);
    for idx in 0..(a * b) {
        bits.push(((id >> (idx * c)) & mask) as u32);
    }
    TensorF2 { dims, bits }
}

fn exact_bfs_distances(dims: [usize; 3]) -> Vec<u8> {
    let [a, b, c] = dims;
    let total = 1usize << (a * b * c);
    let mut gens = Vec::new();
    for x in 1usize..1 << a {
        for y in 1usize..1 << b {
            for z in 1usize..1 << c {
                let mut g = 0usize;
                for i in 0..a {
                    if (x >> i) & 1 != 0 {
                        for j in 0..b {
                            if (y >> j) & 1 != 0 {
                                g ^= z << ((i * b + j) * c);
                            }
                        }
                    }
                }
                gens.push(g);
            }
        }
    }
    gens.sort_unstable();
    gens.dedup();
    let mut dist = vec![u8::MAX; total];
    dist[0] = 0;
    let mut q = VecDeque::new();
    q.push_back(0usize);
    while let Some(u) = q.pop_front() {
        let nd = dist[u] + 1;
        for &g in &gens {
            let v = u ^ g;
            if dist[v] == u8::MAX {
                dist[v] = nd;
                q.push_back(v);
            }
        }
    }
    dist
}

fn replay_exact_id(t: &TensorF2, split_p: usize) -> Vec<usize> {
    let gens: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let hints = Hints::build(t, split_p, ident(t.dims[0]), &gens).unwrap();
    let g = Graph::build(t, hints).unwrap();
    let solver = Solver::build(&g).unwrap();
    let budgets = Budgets::default();
    let mut low = vec![0usize; g.nodes.len()];
    for d in 0..=t.dims[0] {
        for i in 0..g.nodes.len() {
            if g.nodes[i].base.len() != d {
                continue;
            }
            let mut r = g.elementary(i, &low).unwrap();
            loop {
                if g.cheap(i, r, &low) {
                    r += 1;
                    continue;
                }
                let (st, _) = run_trial(&g, i, r, &low, &solver, &budgets, false, None, None);
                match st {
                    State::Cut => r += 1,
                    State::Open => break,
                    State::Unknown => panic!("unexpected Unknown on small exact replay"),
                }
            }
            low[i] = r;
        }
    }
    low
}

fn mm333_sat23() -> Vec<[u32; 3]> {
    // Verified 23-term Laderman expansion of MM(3,3,3) over F2.
    let triples: [[u32; 3]; 23] = [
        [415, 16, 2],
        [9, 18, 24],
        [16, 379, 8],
        [25, 19, 26],
        [24, 3, 18],
        [1, 1, 351],
        [193, 37, 324],
        [65, 36, 320],
        [192, 5, 260],
        [247, 32, 4],
        [128, 253, 64],
        [388, 208, 194],
        [260, 144, 192],
        [4, 64, 239],
        [384, 192, 130],
        [52, 352, 44],
        [36, 288, 40],
        [48, 320, 36],
        [2, 8, 1],
        [32, 128, 16],
        [8, 4, 32],
        [64, 2, 128],
        [256, 256, 256],
    ];
    triples.to_vec()
}

fn small_op46_cert(dims: [usize; 3], id: usize, perm: [u8; 3]) -> (TensorF2, usize, Witness) {
    let t = unpack_tensor_id(dims, id);
    let oriented = t.permute(perm.map(usize::from));
    let low = replay_exact_id(&oriented, 1);
    let exact_rank = low[0];
    assert!(exact_rank >= 1);
    let cap = exact_rank - 1;
    let w = Witness {
        perm,
        dims: oriented.dims.map(|x| x as u8),
        split_p: 1,
        split_basis: ident(oriented.dims[0]).into_iter().map(|v| v as u16).collect(),
        gens: [Vec::new(), Vec::new(), Vec::new()],
        targets: low.into_iter().map(|v| v as u8).collect(),
    };
    verify_or(&t, cap, &w).unwrap();
    (t, cap, w)
}

#[test]
fn exact_bfs_soundness_2x2x2_all_256() {
    let dims = [2, 2, 2];
    let dist = exact_bfs_distances(dims);
    let mut tested_producer = 0usize;
    for id in 0..dist.len() {
        let t = unpack_tensor_id(dims, id);
        let exact = usize::from(dist[id]);
        let low = replay_exact_id(&t, 2);
        assert_eq!(
            low[0], exact,
            "2x2x2 id={id}: orbit_residual got {}, exact BFS={exact}",
            low[0]
        );
        // Zero false cuts at exact rank via Witness verification.
        if exact >= 1 && t.ranks() == dims {
            let cap = exact - 1;
            let w = Witness {
                perm: [0, 1, 2],
                dims: [2, 2, 2],
                split_p: 2,
                split_basis: vec![1, 2],
                gens: [Vec::new(), Vec::new(), Vec::new()],
                targets: low.iter().map(|&v| v as u8).collect(),
            };
            verify_or(&t, cap, &w).unwrap();
            let mut bad_w = w.clone();
            bad_w.targets[0] = (exact + 1) as u8;
            assert!(
                verify_or(&t, exact, &bad_w).is_err(),
                "false cut at exact rank {exact} for 2x2x2 id={id}"
            );
            // Producer soundness at exact rank (must return None) and cap=exact-1.
            let b = Budget::new(500_000, Duration::from_secs(2));
            assert!(
                try_prove(&t, exact, &b).is_none(),
                "producer false cut on 2x2x2 id={id} at exact rank {exact}"
            );
            if tested_producer < 16 {
                let step = try_prove(&t, cap, &b).expect("expected Op 46 cert on 2x2x2");
                assert_eq!(step.name(), "OrbitResidual");
                assert_eq!(step.cells(), 0);
                let (bytes, _) = encode(&t, cap, &step).unwrap();
                verify_bytes(&t, cap, &bytes).unwrap();
                assert!(verify_bytes(&t, exact, &bytes).is_err());
                tested_producer += 1;
            }
        }
    }
}

#[test]
fn exact_bfs_soundness_2x2x3_all_4096() {
    let dims = [2, 2, 3];
    let dist = exact_bfs_distances(dims);
    let mut checked_replay = 0usize;
    let mut checked_producer = 0usize;
    for id in 0..dist.len() {
        let t = unpack_tensor_id(dims, id);
        let exact = usize::from(dist[id]);
        assert_eq!(pack_tensor_id(&t), id);
        // Full exact replay on every 2x2x3 tensor (all 4,096) with split_p=1 and split_p=2.
        let low = replay_exact_id(&t, if id % 2 == 0 { 1 } else { 2 });
        assert_eq!(
            low[0], exact,
            "2x2x3 id={id}: orbit_residual got {}, exact BFS={exact}",
            low[0]
        );
        checked_replay += 1;
        if exact >= 1 && id % 97 == 0 && t.ranks() == dims {
            let b = Budget::new(500_000, Duration::from_secs(2));
            assert!(
                try_prove(&t, exact, &b).is_none(),
                "producer false cut on 2x2x3 id={id} at exact rank {exact}"
            );
            let step = try_prove(&t, exact - 1, &b).expect("expected Op 46 cert on 2x2x3");
            let (bytes, _) = encode(&t, exact - 1, &step).unwrap();
            verify_bytes(&t, exact - 1, &bytes).unwrap();
            checked_producer += 1;
        }
    }
    assert_eq!(checked_replay, 4096);
    assert!(checked_producer > 0);
}

#[test]
fn sat_controls_zero_false_unsat() {
    // MM(3,3,3) verified 23-term expansion: cap=23 must never produce UNSAT.
    let mm3 = generate::mm(3, 3, 3).unwrap();
    let sat23 = mm333_sat23();
    assert_eq!(sat23.len(), 23);
    assert!(mm3.verified(&sat23));
    let b = Budget::new(500_000, Duration::from_millis(500));
    assert!(try_prove(&mm3, 23, &b).is_none());

    // Random small planted-rank tensors across dims <= 9: 0 false UNSAT.
    let mut rng = Rng(0x4646_5A7C_0740_1234);
    let shapes = [
        ([2, 2, 2], 3usize),
        ([2, 2, 3], 3),
        ([2, 3, 3], 4),
        ([3, 3, 2], 5),
        ([3, 3, 3], 6),
        ([4, 4, 4], 8),
        ([4, 6, 6], 11),
        ([6, 6, 6], 14),
        ([9, 9, 9], 23),
    ];
    for trial in 0..48usize {
        let (dims, rk) = shapes[trial % shapes.len()];
        let t = random_planted_rank(dims, rk, &mut rng);
        let b = Budget::new(500_000, Duration::from_millis(250));
        assert!(
            try_prove(&t, rk, &b).is_none(),
            "false UNSAT on planted-rank tensor #{trial} dims={dims:?} rank<={rk}"
        );
    }
}

#[test]
fn all_six_axis_perms_round_trip_and_gates() {
    let dims = [2, 2, 3];
    let dist = exact_bfs_distances(dims);
    let id = (0..dist.len())
        .find(|&i| dist[i] == 3 && unpack_tensor_id(dims, i).ranks() == dims)
        .unwrap();
    for perm in PERMS {
        let (t, cap, w) = small_op46_cert(dims, id, perm);
        assert_eq!(cap, 2);
        let step = Step::OrbitResidual(Box::new(w.clone()));
        assert_eq!(step.name(), "OrbitResidual");
        assert_eq!(step.cells(), 0);
        let (bytes, raw_len) = encode(&t, cap, &step).unwrap();
        let (decoded, decoded_len) = verify_bytes(&t, cap, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        assert!(verify_bytes(&t, cap + 1, &bytes).is_err());
    }

    // Root/non-root event gate and oversized-dim gate must always skip.
    let mm3 = generate::mm(3, 3, 3).unwrap();
    let node3 = NodeState::new(mm3, 21);
    let b = Budget::new(500_000, Duration::from_secs(5));
    assert_eq!(
        OrbitResidual.probe_with_budget(&node3, EventMask::ROOT, &b),
        Applicability::Run
    );
    assert_eq!(
        OrbitResidual.probe(&node3, EventMask::GRID),
        Applicability::Skip
    );
    assert_eq!(
        OrbitResidual.probe(&node3, EventMask::MODEL),
        Applicability::Skip
    );
    let mm334 = generate::mm(3, 3, 4).unwrap();
    assert_eq!(
        OrbitResidual.probe_with_budget(&NodeState::new(mm334, 26), EventMask::ROOT, &b),
        Applicability::Skip
    );
}

#[test]
fn tamper_suite_12_mutation_classes_zero_panics() {
    let dims = [2, 2, 3];
    let dist = exact_bfs_distances(dims);
    let id = (0..dist.len())
        .find(|&i| dist[i] == 3 && unpack_tensor_id(dims, i).ranks() == dims)
        .unwrap();
    let (t, cap, w) = small_op46_cert(dims, id, [0, 1, 2]);
    let step = Step::OrbitResidual(Box::new(w.clone()));
    let (bytes, _) = encode(&t, cap, &step).unwrap();
    verify_bytes(&t, cap, &bytes).unwrap();
    let payload = w.pack().unwrap();
    assert_eq!(*Witness::unpack(w.perm, &payload).unwrap(), w);

    // 1. Wrong cap (both raw replay and validly re-encoded).
    assert!(verify_bytes(&t, cap + 1, &bytes).is_err());
    let (rebound, _) = encode(&t, cap + 1, &step).unwrap();
    assert!(verify_bytes(&t, cap + 1, &rebound).is_err());

    // 2. Altered tensor entry (digest rejects raw frame; dropping rank breaks raw verify_or).
    let mut bad_t = t.clone();
    bad_t.bits[0] ^= 1;
    assert!(verify_bytes(&bad_t, cap, &bytes).is_err());
    let mut drop_t = t.clone();
    drop_t.bits.fill(0);
    drop_t.add([1, 1, 1]);
    assert!(verify_or(&drop_t, cap, &w).is_err());

    // 3. Non-invertible generator map.
    let mut non_inv = w.clone();
    non_inv.gens[0].push(Gen {
        swap: false,
        maps: [vec![1, 1], vec![1, 2], vec![1, 2, 4]],
    });
    assert!(verify(&t, cap, &Step::OrbitResidual(Box::new(non_inv))).is_err());

    // 4. False tensor automorphism (invertible maps not preserving t).
    let mut false_auto = w.clone();
    false_auto.gens[0].push(Gen {
        swap: false,
        maps: [vec![1, 3], vec![1, 2], vec![1, 2, 4]],
    });
    assert!(verify(&t, cap, &Step::OrbitResidual(Box::new(false_auto))).is_err());

    // 5. Valid symmetry in wrong subgroup (list 2 must fix A pointwise and not swap).
    let id_t = {
        let mut z = TensorF2::zero([2, 2, 2]);
        z.add([1, 1, 1]);
        z.add([2, 2, 2]);
        z
    };
    let mut wrong_sub_a = Witness {
        perm: [0, 1, 2],
        dims: [2, 2, 2],
        split_p: 1,
        split_basis: vec![1, 2],
        gens: [
            Vec::new(),
            Vec::new(),
            vec![Gen {
                swap: false,
                maps: [vec![2, 1], vec![2, 1], vec![2, 1]],
            }],
        ],
        targets: replay_exact_id(&id_t, 1).into_iter().map(|v| v as u8).collect(),
    };
    assert!(verify_or(&id_t, 1, &wrong_sub_a).is_err());
    wrong_sub_a.gens[2][0] = Gen {
        swap: true,
        maps: [vec![1, 2], vec![1, 2], vec![1, 2]],
    };
    assert!(verify_or(&id_t, 1, &wrong_sub_a).is_err());

    // 6. Wrong root obligation.
    let mut bad_root = w.clone();
    bad_root.targets[0] = (cap + 2) as u8;
    assert!(verify_or(&t, cap, &bad_root).is_err());

    // 7. Impossible zero-dim node obligation.
    let mut bad_zero = w.clone();
    *bad_zero.targets.last_mut().unwrap() = 1;
    assert!(verify_or(&t, cap, &bad_zero).is_err());

    // 8. Invalid split_p and non-invertible split_basis.
    for bad_p in [0u8, 3u8] {
        let mut bp = w.clone();
        bp.split_p = bad_p;
        assert!(bp.pack().is_err());
        assert!(verify_or(&t, cap, &bp).is_err());
    }
    let mut bad_sb = w.clone();
    bad_sb.split_basis = vec![1, 1];
    assert!(verify_or(&t, cap, &bad_sb).is_err());

    // 9. Malformed wire header, counts, truncation, trailing bytes, non-canonical varint, oversize.
    assert!(Witness::unpack([0, 0, 1], &payload).is_err());
    assert!(Witness::unpack(w.perm, &payload[..payload.len() - 1]).is_err());
    let mut trailing = payload.clone();
    trailing.push(0);
    assert!(Witness::unpack(w.perm, &trailing).is_err());

    let mut bad_schema = payload.clone();
    bad_schema[0] = 2;
    assert!(Witness::unpack(w.perm, &bad_schema).is_err());
    for bad_dim in [0u8, 10u8] {
        let mut bd = payload.clone();
        bd[1] = bad_dim;
        assert!(Witness::unpack(w.perm, &bd).is_err());
    }
    let mut bad_gen_cnt = payload.clone();
    bad_gen_cnt[7] = (MAX_GENS_PER_LIST + 1) as u8;
    assert!(Witness::unpack(w.perm, &bad_gen_cnt).is_err());

    // Non-canonical varint at split_basis[0] (offset 5).
    let mut noncanon = payload.clone();
    noncanon[5] |= 0x80;
    noncanon.insert(6, 0x00);
    assert!(Witness::unpack(w.perm, &noncanon).is_err());

    // Declared node_count >= MAX_NODES.
    let mut too_many = payload[..payload.len() - w.targets.len() - 1].to_vec();
    let mut v = MAX_NODES as u32;
    while v >= 128 {
        too_many.push((v as u8) | 128);
        v >>= 7;
    }
    too_many.push(v as u8);
    assert!(Witness::unpack(w.perm, &too_many).is_err());

    // Declared node_count = 0.
    let mut zero_nodes = payload[..payload.len() - w.targets.len() - 1].to_vec();
    zero_nodes.push(0);
    assert!(Witness::unpack(w.perm, &zero_nodes).is_err());

    // Oversized payload > 64 KiB.
    let huge = vec![0u8; MAX_BYTES + 1];
    assert!(Witness::unpack(w.perm, &huge).is_err());

    // Target > MAX_CAP.
    let mut bad_tgt = payload.clone();
    *bad_tgt.last_mut().unwrap() = (MAX_CAP + 1) as u8;
    assert!(Witness::unpack(w.perm, &bad_tgt).is_err());

    // 10. Exhausted fuel budgets must return clean Err, never Ok.
    let mut rng = Rng(0x4646_BADB_0D6E_0010);
    let gens_empty: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let mut found_budget_case = None;
    'search: for (dims, rk_in, stop_r) in [
        ([3usize, 3, 4], 6usize, 6usize),
        ([4, 4, 4], 8, 7),
        ([4, 4, 5], 9, 8),
        ([4, 5, 5], 10, 8),
    ] {
        for _ in 0..80 {
            let cand = random_planted_rank(dims, rk_in, &mut rng);
            if cand.ranks() != dims {
                continue;
            }
            let hints_c = Hints::build(&cand, 1, ident(dims[0]), &gens_empty).unwrap();
            let g_c = Graph::build(&cand, hints_c).unwrap();
            let Ok(solver_c) = Solver::build(&g_c) else {
                continue;
            };
            let mut low_c = vec![0usize; g_c.nodes.len()];
            let small_b = Budgets {
                prefix: 20_000,
                residual: 20_000,
                ..Budgets::default()
            };
            let mut hit_trial = false;
            for d in 0..=dims[0] {
                for i in 0..g_c.nodes.len() {
                    if g_c.nodes[i].base.len() != d {
                        continue;
                    }
                    let mut r = g_c.elementary(i, &low_c).unwrap();
                    while r < stop_r {
                        if !g_c.cheap(i, r, &low_c) {
                            let (st, stats) = run_trial(
                                &g_c, i, r, &low_c, &solver_c, &small_b, false, None, None,
                            );
                            if matches!(st, State::Cut) && stats.prefixes > 1 && stats.nodes > 1 {
                                hit_trial = true;
                            }
                            if !matches!(st, State::Cut) {
                                break;
                            }
                        }
                        r += 1;
                    }
                    low_c[i] = r;
                }
            }
            if hit_trial && low_c[0] >= 5 {
                let cap_c = low_c[0] - 1;
                let w_c = Witness {
                    perm: [0, 1, 2],
                    dims: dims.map(|x| x as u8),
                    split_p: 1,
                    split_basis: ident(dims[0]).into_iter().map(|v| v as u16).collect(),
                    gens: gens_empty.clone(),
                    targets: low_c.into_iter().map(|v| v as u8).collect(),
                };
                if verify_or(&cand, cap_c, &w_c).is_ok() {
                    found_budget_case = Some((cand, cap_c, w_c));
                    break 'search;
                }
            }
        }
    }
    let (nt_t, nt_cap, nt_w) =
        found_budget_case.expect("expected small tensor exercising run_trial");
    for bad_budget in [
        Budgets {
            prefix: 1,
            ..Budgets::default()
        },
        Budgets {
            residual: 1,
            ..Budgets::default()
        },
        Budgets {
            prefix: 0,
            ..Budgets::default()
        },
    ] {
        assert!(
            verify_with_budgets(&nt_t, nt_cap, &nt_w, &bad_budget).is_err(),
            "exhausted budget {bad_budget:?} must return Err"
        );
    }
    // Also check incidence exhaustion directly on a trial with multiple capacity rows.
    let mm23 = generate::mm(2, 2, 3).unwrap();
    let hints_mm23 = Hints::build(&mm23, 1, ident(4), &gens_empty).unwrap();
    let g_mm23 = Graph::build(&mm23, hints_mm23).unwrap();
    let solver_mm23 = Solver::build(&g_mm23).unwrap();
    let low_inc = vec![0usize; g_mm23.nodes.len()];
    let (inc_st, _) = run_trial(
        &g_mm23,
        0,
        6,
        &low_inc,
        &solver_mm23,
        &Budgets {
            incidence: 1,
            ..Budgets::default()
        },
        false,
        None,
        None,
    );
    let _ = inc_st; // low=0 skips collect; check with realistic child bounds below.
    let mut low_real = vec![0usize; g_mm23.nodes.len()];
    for d in 0..3 {
        for i in 0..g_mm23.nodes.len() {
            if g_mm23.nodes[i].base.len() == d {
                low_real[i] = g_mm23.elementary(i, &low_real).unwrap();
            }
        }
    }
    let (inc_st2, _) = run_trial(
        &g_mm23,
        0,
        10,
        &low_real,
        &solver_mm23,
        &Budgets {
            incidence: 1,
            ..Budgets::default()
        },
        false,
        None,
        None,
    );
    assert_eq!(inc_st2, State::Unknown, "exhausted incidence budget must return Unknown");

    // 11. Corrupted compressed zstd frame bytes and transport digest mismatch.
    for pos in [0usize, bytes.len() / 2, bytes.len() - 1] {
        let mut flipped = bytes.clone();
        flipped[pos] ^= 0x40;
        assert!(verify_bytes(&t, cap, &flipped).is_err());
    }

    // 12. Wire dims mismatch vs oriented tensor and mutated child obligation.
    let mut bad_dims = w.clone();
    bad_dims.dims = [2, 3, 2];
    assert!(verify_or(&t, cap, &bad_dims).is_err());
    let mut inflated_child = w.clone();
    inflated_child.targets[1] = inflated_child.targets[1].saturating_add(1);
    assert!(verify_or(&t, cap, &inflated_child).is_err());
}

#[test]
#[ignore = "heavy full MM(3,3,3) Op 46 emit+verify; run with --ignored"]
fn mm333_canonical_gl_and_permuted_prove_rank_ge_22() {
    // Also answer the bonus question: does MM(3,3,3)>=22 unlock MM(3,3,4)>=27 in Op 44?
    let mut b_cc = std::collections::BTreeMap::new();
    b_cc.insert((0u8, 1u8), 20i64);
    b_cc.insert((1u8, 1u8), 21i64);
    let d21 = sudriter_cert::coupled_conductors::decide_detailed(3, 4, 2, 26, &b_cc).unwrap();
    b_cc.insert((1u8, 1u8), 22i64);
    let d22 = sudriter_cert::coupled_conductors::decide_detailed(3, 4, 2, 26, &b_cc).unwrap();
    eprintln!("BONUS Op44 MM(3,3,4) cap=26: with MM333>=21 -> {d21:?}; with MM333>=22 -> {d22:?}");

    let mut rng = Rng(0x3333_4646_2027_0022);
    let base = generate::mm(3, 3, 3).unwrap();
    let mut perm_order = [0usize, 1, 2];
    rng.shuffle(&mut perm_order);
    let cases = [
        ("canonical", base.clone()),
        ("dense-GL", apply_random_gl(&base, &mut rng)),
        ("axis-permuted", base.permute([2, 0, 1])),
    ];
    for (label, t) in cases {
        let b = Budget::new(500_000, Duration::from_secs(300));
        let start = Instant::now();
        let step = try_prove(&t, 21, &b)
            .unwrap_or_else(|| panic!("MM(3,3,3) {label} cap=21 must close via OrbitResidual"));
        let produce_dt = start.elapsed();
        assert_eq!(step.name(), "OrbitResidual");
        assert_eq!(step.cells(), 0);
        let Step::OrbitResidual(ref w) = step else {
            panic!("expected Step::OrbitResidual");
        };
        let payload_len = w.pack().unwrap().len();
        assert!(
            payload_len <= 4096,
            "MM(3,3,3) {label}: payload {payload_len} B unexpectedly large"
        );
        let (bytes, raw_len) = encode(&t, 21, &step).unwrap();
        let vstart = Instant::now();
        let (decoded, decoded_len) = verify_bytes(&t, 21, &bytes).unwrap();
        let verify_dt = vstart.elapsed();
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        assert!(verify_bytes(&t, 22, &bytes).is_err());
        eprintln!(
            "MM(3,3,3) {label} cap=21 -> R>=22: nodes={}, payload={payload_len} B, raw={raw_len} B, zstd={} B, produce={produce_dt:?}, verify={verify_dt:?}",
            w.targets.len(),
            bytes.len()
        );
    }
}
