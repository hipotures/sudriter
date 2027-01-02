//! Universal root-only `OrbitResidual` producer (SDT v2 opcode 46).
//!
//! Completely tensor-name / shape / MM agnostic across all 6 `S_3` axis
//! permutations and `GL(a) x GL(b) x GL(c)` basis changes for concise tensors
//! with `dims in 1..=9` and `cap <= 40`:
//! 1. Discovers symmetry generators and a matching Kronecker split chart
//!    algebraically (either via minimal-rank slice image/kernel intersection
//!    classes invariant under `GL(a) x GL(b) x GL(c)`, or via fast coordinate
//!    permutations / block shears / swaps).
//! 2. Computes node lower-bound obligations bottom-up (`d = 0..=a`) via the
//!    shared `sudriter_cert::orbit_residual` kernel, respecting `b.until`.
//! 3. Self-verifies every emitted `Step::OrbitResidual` via
//!    `sudriter_cert::verify` before returning.
use super::*;
use rayon::prelude::*;
use std::collections::BTreeMap;
use sudriter_cert::{
    orbit_residual::{
        Action, Budgets, Gen, Graph, Hints, MAX_CAP, MAX_DIM, MAX_GENS_PER_LIST, Solver, State,
        Witness, ident, run_trial, verify as verify_or,
    },
    output_transfer::{PERMS, bbase_desc, bnull_desc, btranspose},
};

pub struct OrbitResidual;

const MAX_WALL: Duration = Duration::from_secs(300);

fn eligible_shape(dims: [usize; 3], cap: usize) -> bool {
    cap <= MAX_CAP && dims.iter().all(|&d| (1..=MAX_DIM).contains(&d))
}

#[inline]
fn eval_slice(t: &TensorF2, u: u32, out: &mut [u32]) {
    let b = t.dims[1];
    out.fill(0);
    for i in ones(u) {
        let src = &t.bits[i * b..(i + 1) * b];
        for (dst, &s) in out.iter_mut().zip(src) {
            *dst ^= s;
        }
    }
}

#[inline]
fn apply_slice(sl: &[u32], v: u32) -> u32 {
    let mut acc = 0u32;
    for j in ones(v) {
        acc ^= sl[j];
    }
    acc
}

fn mat_inv_cols(cols: &[u32]) -> Option<Vec<u32>> {
    let n = cols.len();
    let mut piv = [0u32; 32];
    let mut comb = [0u32; 32];
    for (k, &(mut v)) in cols.iter().enumerate() {
        let mut c = 1u32 << k;
        while v != 0 {
            let bit = v.trailing_zeros() as usize;
            if piv[bit] == 0 {
                piv[bit] = v;
                comb[bit] = c;
                break;
            }
            v ^= piv[bit];
            c ^= comb[bit];
        }
    }
    let mut inv = Vec::with_capacity(n);
    for j in 0..n {
        let mut rem = 1u32 << j;
        let mut c = 0u32;
        while rem != 0 {
            let bit = rem.trailing_zeros() as usize;
            if piv[bit] == 0 {
                return None;
            }
            rem ^= piv[bit];
            c ^= comb[bit];
        }
        inv.push(c);
    }
    Some(inv)
}

fn mat_transpose(cols: &[u32], rows: usize) -> Vec<u32> {
    let mut out = vec![0u32; rows];
    for (j, &col) in cols.iter().enumerate() {
        for i in ones(col) {
            out[i] |= 1u32 << j;
        }
    }
    out
}

#[inline]
fn mat_apply(cols: &[u32], x: u32) -> u32 {
    let mut out = 0u32;
    for j in ones(x) {
        out ^= cols[j];
    }
    out
}

fn mat_mul(a: &[u32], b: &[u32]) -> Vec<u32> {
    b.iter().map(|&col| mat_apply(a, col)).collect()
}

fn mat_conj(m: &[u32], m_inv: &[u32], f: &[u32]) -> Vec<u16> {
    mat_mul(m, &mat_mul(f, m_inv))
        .into_iter()
        .map(|v| v as u16)
        .collect()
}

fn solve_in_basis(basis: &[u32], sl: &[u32], target: u32) -> Option<u32> {
    let src: Vec<u32> = basis.iter().map(|&v| apply_slice(sl, v)).collect();
    let mut piv = [0u32; 32];
    let mut comb = [0u32; 32];
    for (k, &(mut v)) in src.iter().enumerate() {
        let mut c = 1u32 << k;
        while v != 0 {
            let bit = v.trailing_zeros() as usize;
            if piv[bit] == 0 {
                piv[bit] = v;
                comb[bit] = c;
                break;
            }
            v ^= piv[bit];
            c ^= comb[bit];
        }
    }
    let mut rem = target;
    let mut mask = 0u32;
    while rem != 0 {
        let bit = rem.trailing_zeros() as usize;
        if piv[bit] == 0 {
            return None;
        }
        rem ^= piv[bit];
        mask ^= comb[bit];
    }
    let mut out = 0u32;
    for k in ones(mask) {
        out ^= basis[k];
    }
    Some(out)
}

fn intersect_dim1(u_basis: &[u32], v_basis: &[u32], dim: usize) -> Option<u32> {
    // Orthogonal complements of U and V; their union's nullspace is U cap V.
    let mut eq = bnull_desc(u_basis, dim);
    eq.extend(bnull_desc(v_basis, dim));
    let inter = bnull_desc(&eq, dim);
    (inter.len() == 1).then(|| inter[0])
}

fn pick_independent_classes<'a>(
    classes: &'a [(Vec<u32>, Vec<u32>)],
    want_count: usize,
    each_dim: usize,
    total_dim: usize,
) -> Option<Vec<&'a Vec<u32>>> {
    let mut picked = Vec::with_capacity(want_count);
    let mut piv = [0u32; 32];
    let mut rk = 0usize;
    for (_, basis) in classes {
        if basis.len() != each_dim {
            continue;
        }
        let mut tmp = piv;
        let mut nrk = rk;
        for &v in basis {
            if sudriter_cert::insert(&mut tmp, v) {
                nrk += 1;
            }
        }
        if nrk == rk + each_dim {
            piv = tmp;
            rk = nrk;
            picked.push(basis);
            if picked.len() == want_count {
                return (rk == total_dim).then_some(picked);
            }
        }
    }
    None
}


fn id_u16(n: usize) -> Vec<u16> {
    (0..n).map(|i| 1u16 << i).collect()
}

/// Convert `orbit_transport::Action` (pullback convention) into `Gen`
/// (pushforward convention used by `orbit_residual::Action::from_gen`).
fn action_to_gen(r: &TensorF2, act: &sudriter_cert::orbit_transport::Action) -> Option<Gen> {
    let swap = match act.perm {
        [0, 1, 2] => false,
        [0, 2, 1] if r.dims[1] == r.dims[2] => true,
        _ => return None,
    };
    let a_map = mat_transpose(&act.rows[0], r.dims[0]);
    let b_map = mat_inv_cols(&mat_transpose(&act.rows[1], r.dims[1]))?;
    let c_map = mat_inv_cols(&mat_transpose(&act.rows[2], r.dims[2]))?;
    let maps = [
        a_map.into_iter().map(|v| v as u16).collect(),
        b_map.into_iter().map(|v| v as u16).collect(),
        c_map.into_iter().map(|v| v as u16).collect(),
    ];
    let g = Gen { swap, maps };
    let packed: Vec<u128> = (0..r.dims[0])
        .map(|i| {
            (0..r.dims[1]).fold(0u128, |acc, j| {
                acc | ((r.bits[i * r.dims[1] + j] as u128) << (j * r.dims[2]))
            })
        })
        .collect();
    Action::from_gen(r, &packed, &g, false).ok()?;
    Some(g)
}

/// Fallback universal symmetry discovery using `orbit_transport::discover_fast_actions`.
fn discover_fast_gens(r: &TensorF2, b: &Budget) -> [Vec<Gen>; 3] {
    let mut gens: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let actions = orbit_transport::discover_fast_actions(r, b);
    let [a, dim_b, dim_c] = r.dims;
    let id_a = id_u16(a);
    let sb = ident(a);
    for act in actions {
        let Some(g) = action_to_gen(r, &act) else {
            continue;
        };
        if !g.swap && g.maps[0] == id_a {
            if gens[2].len() < MAX_GENS_PER_LIST {
                let mut trial = gens.clone();
                trial[2].push(g.clone());
                if Hints::build(r, 1, sb.clone(), &trial).is_ok() {
                    gens[2].push(g);
                }
            }
            continue;
        }
        let fixes_b = !g.swap && g.maps[1] == id_u16(dim_b);
        let fixes_c = !g.swap && g.maps[2] == id_u16(dim_c);
        if fixes_b && gens[0].len() < MAX_GENS_PER_LIST {
            let mut trial = gens.clone();
            trial[0].push(g.clone());
            if Hints::build(r, 1, sb.clone(), &trial).is_ok() {
                gens[0].push(g);
            }
        } else if (fixes_c || g.swap) && gens[1].len() < MAX_GENS_PER_LIST {
            let mut trial = gens.clone();
            trial[1].push(g.clone());
            if Hints::build(r, 1, sb.clone(), &trial).is_ok() {
                gens[1].push(g);
            }
        } else if gens[0].len() < MAX_GENS_PER_LIST {
            let mut trial = gens.clone();
            trial[0].push(g.clone());
            if Hints::build(r, 1, sb.clone(), &trial).is_ok() {
                gens[0].push(g);
            }
        }
    }
    gens
}

fn try_prove_with_hints(
    t: &TensorF2,
    perm: [u8; 3],
    oriented: &TensorF2,
    split_p: usize,
    split_basis: Vec<usize>,
    gens: [Vec<Gen>; 3],
    cap: usize,
    b: &Budget,
) -> Option<Step> {
    if b.expired() {
        return None;
    }
    let hints = Hints::build(oriented, split_p, split_basis.clone(), &gens).ok()?;
    let g = Graph::build(oriented, hints).ok()?;
    let solver = Solver::build(&g).ok()?;
    let a = oriented.dims[0];
    let deadline = Some(b.until);
    let mut low = vec![0usize; g.nodes.len()];
    let full_pass = a <= 6;

    for d in 0..=a {
        if b.expired() {
            return None;
        }
        let budgets = if full_pass {
            Budgets::default()
        } else {
            let (prefix, residual) = match d {
                0..=3 => (2_000_000, 500_000),
                4..=6 => (2_000_000, 4_000_000),
                _ => (250_000_000, 4_000_000),
            };
            Budgets {
                prefix,
                residual,
                ..Budgets::default()
            }
        };
        let mut tasks: Vec<usize> = (0..low.len())
            .filter(|&i| g.nodes[i].base.len() == d)
            .collect();
        let stop_at = if d == a { cap.saturating_add(1) } else { cap };
        let solve_one = |i: usize| -> Option<(usize, usize)> {
            let mut cur = g.elementary(i, &low).ok()?;
            while cur < stop_at && cur <= MAX_CAP {
                if b.expired() {
                    return None;
                }
                if !g.cheap(i, cur, &low) {
                    let (state, _st) = run_trial(
                        &g,
                        i,
                        cur,
                        &low,
                        &solver,
                        &budgets,
                        d >= 7,
                        Some(&b.stop),
                        deadline,
                    );
                    if !matches!(state, State::Cut) {
                        break;
                    }
                }
                cur += 1;
            }
            Some((i, cur.min(MAX_CAP)))
        };

        let updates: Option<Vec<(usize, usize)>> = if d <= 6 && tasks.len() > 1 {
            tasks.sort_by_key(|&i| std::cmp::Reverse(g.nodes[i].edges.len()));
            tasks.par_iter().map(|&i| solve_one(i)).collect()
        } else {
            tasks.into_iter().map(solve_one).collect()
        };
        let updates = updates?;
        for (i, val) in updates {
            low[i] = val;
        }
        if d == a && low[0] <= cap {
            return None;
        }
    }

    if low[0] != cap + 1 {
        low[0] = cap + 1;
    }
    let witness = Witness {
        perm,
        dims: oriented.dims.map(|x| x as u8),
        split_p: split_p as u8,
        split_basis: split_basis.into_iter().map(|v| v as u16).collect(),
        gens,
        targets: low.into_iter().map(|v| v as u8).collect(),
    };
    verify_or(t, cap, &witness).ok()?;
    Some(Step::OrbitResidual(Box::new(witness)))
}

/// Universal `GL(a) x GL(b) x GL(c)`-invariant discovery of a Kronecker
/// multiplication chart, split basis, and elementary transvection generators.
fn discover_kronecker_gens(r: &TensorF2) -> Option<(usize, Vec<usize>, [Vec<Gen>; 3])> {
    let [a, b, c] = r.dims;
    if a < 4 || b < 4 || c < 4 {
        return None;
    }
    let mut sl = vec![0u32; b];
    let mut prev = 0u32;
    let mut min_rk = b.min(c);
    let mut im_map: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
    let mut ker_map: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
    for step in 1..(1u32 << a) {
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        let src = &r.bits[bit * b..(bit + 1) * b];
        for (dst, &s) in sl.iter_mut().zip(src) {
            *dst ^= s;
        }
        let rk = rank(sl.iter().copied());
        if rk == 0 || rk > min_rk {
            continue;
        }
        if rk < min_rk {
            min_rk = rk;
            im_map.clear();
            ker_map.clear();
        }
        let im_key = bbase_desc(&sl);
        let ker_key = bbase_desc(&btranspose(&sl, c));
        im_map.entry(im_key).or_default().push(gray);
        ker_map.entry(ker_key).or_default().push(gray);
    }
    let t_dim = min_rk;
    if t_dim < 2 || b % t_dim != 0 || c % t_dim != 0 {
        return None;
    }
    let k_dim = b / t_dim;
    let m_dim = c / t_dim;
    if m_dim < 2 || k_dim < 2 || m_dim * k_dim != a {
        return None;
    }
    let im_classes: Vec<(Vec<u32>, Vec<u32>)> = im_map
        .into_iter()
        .map(|(k, vs)| (k, bbase_desc(&vs)))
        .collect();
    let ker_classes: Vec<(Vec<u32>, Vec<u32>)> = ker_map
        .into_iter()
        .map(|(k, vs)| (k, bbase_desc(&vs)))
        .collect();
    let u_picked = pick_independent_classes(&im_classes, m_dim, k_dim, a)?;
    let v_picked = pick_independent_classes(&ker_classes, k_dim, m_dim, a)?;

    let mut w_a = Vec::with_capacity(a);
    for u_bas in &u_picked {
        for v_bas in &v_picked {
            w_a.push(intersect_dim1(u_bas, v_bas, a)?);
        }
    }
    if rank(w_a.iter().copied()) != a {
        return None;
    }

    let mut b_blocks = Vec::with_capacity(k_dim);
    let mut tmp = vec![0u32; b];
    for j in 0..k_dim {
        let mut constraints = Vec::new();
        for i in 0..m_dim {
            for j2 in 0..k_dim {
                if j2 != j {
                    eval_slice(r, w_a[i * k_dim + j2], &mut tmp);
                    constraints.extend(bbase_desc(&btranspose(&tmp, c)));
                }
            }
        }
        let basis = bnull_desc(&constraints, b);
        if basis.len() != t_dim {
            return None;
        }
        b_blocks.push(basis);
    }
    if rank(b_blocks.iter().flat_map(|bl| bl.iter().copied())) != b {
        return None;
    }

    let mut m_b = vec![0u32; b];
    let mut m_c = vec![0u32; c];
    for l in 0..t_dim {
        m_b[l] = b_blocks[0][l];
    }
    for i in 0..m_dim {
        eval_slice(r, w_a[i * k_dim], &mut tmp);
        for l in 0..t_dim {
            m_c[i * t_dim + l] = apply_slice(&tmp, m_b[l]);
        }
    }
    if rank(m_c.iter().copied()) != c {
        return None;
    }
    for j in 1..k_dim {
        eval_slice(r, w_a[j], &mut tmp);
        for l in 0..t_dim {
            m_b[j * t_dim + l] = solve_in_basis(&b_blocks[j], &tmp, m_c[l])?;
        }
    }
    if rank(m_b.iter().copied()) != b {
        return None;
    }
    for i in 0..m_dim {
        for j in 0..k_dim {
            eval_slice(r, w_a[i * k_dim + j], &mut tmp);
            for j2 in 0..k_dim {
                for l in 0..t_dim {
                    let expected = if j == j2 { m_c[i * t_dim + l] } else { 0 };
                    if apply_slice(&tmp, m_b[j2 * t_dim + l]) != expected {
                        return None;
                    }
                }
            }
        }
    }

    let m_a_inv = mat_inv_cols(&w_a)?;
    let m_b_t = mat_transpose(&m_b, b);
    let m_b_inv_t = mat_inv_cols(&m_b_t)?;
    let m_c_inv = mat_inv_cols(&m_c)?;
    let split_basis: Vec<usize> = w_a.iter().map(|&v| v as usize).collect();

    let mut gens: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let push_gen = |list: &mut Vec<Gen>, g: Gen| {
        if list.len() < MAX_GENS_PER_LIST {
            list.push(g);
        }
    };

    for i in 0..m_dim {
        for j in 0..m_dim {
            if i == j {
                continue;
            }
            let mut ga: Vec<u32> = (0..a).map(|s| 1u32 << s).collect();
            for s in 0..k_dim {
                ga[j * k_dim + s] ^= 1u32 << (i * k_dim + s);
            }
            let mut gc: Vec<u32> = (0..c).map(|s| 1u32 << s).collect();
            for l in 0..t_dim {
                gc[j * t_dim + l] ^= 1u32 << (i * t_dim + l);
            }
            push_gen(
                &mut gens[0],
                Gen {
                    swap: false,
                    maps: [
                        mat_conj(&w_a, &m_a_inv, &ga),
                        id_u16(b),
                        mat_conj(&m_c, &m_c_inv, &gc),
                    ],
                },
            );
        }
    }
    for i in 0..k_dim {
        for j in 0..k_dim {
            if i == j {
                continue;
            }
            let mut ga: Vec<u32> = (0..a).map(|s| 1u32 << s).collect();
            for row in 0..m_dim {
                ga[row * k_dim + j] ^= 1u32 << (row * k_dim + i);
            }
            let mut gb: Vec<u32> = (0..b).map(|s| 1u32 << s).collect();
            for l in 0..t_dim {
                gb[j * t_dim + l] ^= 1u32 << (i * t_dim + l);
            }
            push_gen(
                &mut gens[1],
                Gen {
                    swap: false,
                    maps: [
                        mat_conj(&w_a, &m_a_inv, &ga),
                        mat_conj(&m_b_inv_t, &m_b_t, &gb),
                        id_u16(c),
                    ],
                },
            );
        }
    }
    if b == c && m_dim == k_dim && m_dim == t_dim {
        let trans_a: Vec<u32> = (0..a)
            .map(|idx| 1u32 << ((idx % m_dim) * m_dim + idx / m_dim))
            .collect();
        let gb_swap: Vec<u16> = mat_mul(&m_b_inv_t, &m_c_inv)
            .into_iter()
            .map(|v| v as u16)
            .collect();
        let gc_swap: Vec<u16> = mat_mul(&m_c, &m_b_t)
            .into_iter()
            .map(|v| v as u16)
            .collect();
        push_gen(
            &mut gens[1],
            Gen {
                swap: true,
                maps: [mat_conj(&w_a, &m_a_inv, &trans_a), gb_swap, gc_swap],
            },
        );
    }
    for i in 0..t_dim {
        for j in 0..t_dim {
            if i == j {
                continue;
            }
            let mut gb: Vec<u32> = (0..b).map(|s| 1u32 << s).collect();
            for s in 0..k_dim {
                gb[s * t_dim + j] ^= 1u32 << (s * t_dim + i);
            }
            let mut gc: Vec<u32> = (0..c).map(|s| 1u32 << s).collect();
            for row in 0..m_dim {
                gc[row * t_dim + i] ^= 1u32 << (row * t_dim + j);
            }
            push_gen(
                &mut gens[2],
                Gen {
                    swap: false,
                    maps: [
                        id_u16(a),
                        mat_conj(&m_b_inv_t, &m_b_t, &gb),
                        mat_conj(&m_c, &m_c_inv, &gc),
                    ],
                },
            );
        }
    }

    let mut kept: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for g_idx in 0..3 {
        let mut single: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        single[g_idx] = gens[g_idx].clone();
        if Hints::build(r, m_dim, split_basis.clone(), &single).is_ok() {
            kept[g_idx] = gens[g_idx].clone();
        }
    }
    // Validate the combined structure up front.
    let _ = Hints::build(r, m_dim, split_basis.clone(), &kept).ok()?;
    Some((m_dim, split_basis, kept))
}

/// Produce a verified `Step::OrbitResidual` refuting `rank(t) <= cap`, if possible
/// within `b`. Strictly root-only (`!b.frontier`).
pub fn try_prove(t: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.frontier || b.expired() || !eligible_shape(t.dims, cap) || cap >= t.bits.len() {
        return None;
    }
    if t.ranks() != t.dims {
        return None;
    }
    let remaining = b.until.saturating_duration_since(Instant::now());
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + remaining.min(MAX_WALL));

    // Order permutations so smaller b*c (fewer first-pair reps) comes first.
    let mut perms = PERMS;
    perms.sort_by_key(|p| {
        let a = t.dims[usize::from(p[0])];
        let b_dim = t.dims[usize::from(p[1])];
        let c_dim = t.dims[usize::from(p[2])];
        (b_dim * c_dim, a, b_dim)
    });

    // Pass 1: GL-invariant Kronecker chart discovery (fast, handles dense GL scrambling).
    for perm in perms {
        if sb.expired() {
            return None;
        }
        let oriented = t.permute(perm.map(usize::from));
        if let Some((split_p, split_basis, gens)) = discover_kronecker_gens(&oriented)
            && let Some(step) =
                try_prove_with_hints(t, perm, &oriented, split_p, split_basis, gens, cap, &sb)
        {
            return Some(step);
        }
    }

    // Pass 2: general fast symmetry discovery (handles small/general tensors).
    for perm in perms {
        if sb.expired() {
            return None;
        }
        let oriented = t.permute(perm.map(usize::from));
        let a = oriented.dims[0];
        let gens = discover_fast_gens(&oriented, &sb);
        let mut divisors: Vec<usize> = (2..a).filter(|&d| a % d == 0).collect();
        divisors.push(1);
        for split_p in divisors {
            if let Some(step) = try_prove_with_hints(
                t,
                perm,
                &oriented,
                split_p,
                ident(a),
                gens.clone(),
                cap,
                &sb,
            ) {
                return Some(step);
            }
        }
    }

    None
}

impl Rule for OrbitResidual {
    fn id(&self) -> RuleId {
        RuleId::OrbitResidual
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap < s.tensor.bits.len()
            && eligible_shape(s.tensor.dims, s.cap)
            && s.ranks() == s.tensor.dims)
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return Applicability::Skip;
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        match try_prove(s.tensor(), s.cap(), &b) {
            Some(step) => Excluded(step),
            None => Open,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_and_large_dims_always_skip() {
        let mut b = Budget::new(500_000, Duration::from_secs(5));
        let t = generate::mm(3, 3, 3).unwrap();
        let node = NodeState::new(t, 21);
        assert_eq!(
            OrbitResidual.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            OrbitResidual.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
        b.frontier = false;
        let big = generate::mm(3, 3, 4).unwrap();
        let big_node = NodeState::new(big, 26);
        assert_eq!(
            OrbitResidual.probe_with_budget(&big_node, EventMask::ROOT, &b),
            Applicability::Skip
        );
    }
}
