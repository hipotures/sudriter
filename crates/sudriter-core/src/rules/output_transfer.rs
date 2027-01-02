//! Universal `OutputTransfer` producer (SDT v2 opcode 39, Astra Rule B + Rule C).
//!
//! Discovers linear transfers from tensor entries over `GF(2^deg)` across all
//! 6 axis permutations using slice kernel/image grids, rank-preserving binary
//! chords, and coordinate fallback. Handles:
//! - Rule B standalone (`MM 2x3x4 >= 20`),
//! - Rule B with coupled substitution and recursive SDT v2 child proofs (`MM 2x3x5 >= 25`),
//! - Rule B + Rule C three-mask binary support obstruction (`MM 3x3x3 >= 21`).
//!
//! Every emitted `Step::OutputTransfer` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use sudriter_cert::{
    output_transfer::{
        ChildRef, FastField, MAX_CHILDREN, MAX_TRANSFERS, Mode, PERMS, TransferStats, Witness,
        bbase_desc, bnull_desc, btranspose, charge_table, fibre_bases, full_support,
        internal_three, output_span_basis, project_a, slice_cols, trans_matrix,
        verify_transfer_premises,
    },
    simultaneous_lifts::{first_irreducible_poly, slice_k},
};

const MAX_SEARCH_A: usize = 10;
const MAX_MODE1_A: usize = 11;
const MAX_MODE1_B: usize = 14;
const MAX_MODE1_C: usize = 10;
const MAX_PLANE_H_DIM: usize = 10;
const MAX_SIDON_TRIES: usize = 8;

pub struct OutputTransfer;

/// Group coordinate slices strictly by matching row-space (kernel) and image spaces.
fn grid(t: &TensorF2) -> Option<Vec<Vec<usize>>> {
    let [a, b, c] = t.dims;
    let mut kernels: BTreeMap<Vec<u32>, BTreeMap<Vec<u32>, usize>> = BTreeMap::new();
    for i in 0..a {
        let sl = &t.bits[i * b..(i + 1) * b];
        let key = bbase_desc(&btranspose(sl, c));
        let im = bbase_desc(sl);
        if key.is_empty() {
            return None;
        }
        let row = kernels.entry(key).or_default();
        if row.contains_key(&im) {
            return None;
        }
        row.insert(im, i);
    }
    let first = kernels.values().next()?;
    let images: Vec<Vec<u32>> = first.keys().cloned().collect();
    if kernels
        .values()
        .any(|g| g.len() != images.len() || images.iter().any(|im| !g.contains_key(im)))
    {
        return None;
    }
    Some(
        kernels
            .values()
            .map(|g| images.iter().map(|im| g[im]).collect())
            .collect(),
    )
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

    fn nonzero_elem(&mut self, limit: u32) -> u32 {
        let span = u64::from(limit - 1);
        ((self.next_u64() % span) as u32) + 1
    }
}

fn arcs(t: &TensorF2, k: &FastField) -> Option<[Vec<u32>; 3]> {
    let [a, b, _] = t.dims;
    let ranks: Vec<usize> = (0..a)
        .map(|i| rank(t.bits[i * b..(i + 1) * b].iter().copied()))
        .collect();
    let &min_rk = ranks.iter().min()?;
    if min_rk == 0 {
        return None;
    }
    let low: Vec<usize> = ranks
        .iter()
        .enumerate()
        .filter(|&(_, &rk)| rk == min_rk)
        .map(|(i, _)| i)
        .collect();
    if low.len() < 3 {
        return None;
    }
    let mut is_low = vec![false; a];
    for &i in &low {
        is_low[i] = true;
    }
    let mut edges: Vec<(usize, usize, usize)> = Vec::new();
    let mut used = is_low.clone();
    let mut sum_buf = vec![0u32; b];
    for (p, &i) in low.iter().enumerate() {
        for &j in &low[p + 1..] {
            let si = &t.bits[i * b..(i + 1) * b];
            let sj = &t.bits[j * b..(j + 1) * b];
            let mut found = None;
            for c_idx in 0..a {
                if is_low[c_idx] {
                    continue;
                }
                let sc = &t.bits[c_idx * b..(c_idx + 1) * b];
                for ((dst, &x), (&y, &z)) in sum_buf.iter_mut().zip(si).zip(sj.iter().zip(sc)) {
                    *dst = x ^ y ^ z;
                }
                if rank(sum_buf.iter().copied()) == min_rk {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(c_idx);
                }
            }
            let edge_k = found?;
            if used[edge_k] {
                return None;
            }
            used[edge_k] = true;
            edges.push((i, j, edge_k));
        }
    }
    if used.iter().any(|&u| !u) {
        return None;
    }
    let curve = |vals: &[u32]| -> Vec<u32> {
        let mut r = vec![0u32; a];
        for &i in &low {
            r[i] = k.mul(vals[i], vals[i]);
        }
        for &(i, j, edge_k) in &edges {
            r[edge_k] = k.mul(vals[i], vals[j]);
        }
        r
    };
    let delta = |vals: &[u32], idx: usize| -> Vec<u32> {
        let c0 = curve(vals);
        let mut shifted = vals.to_vec();
        shifted[idx] ^= 1;
        let c1 = curve(&shifted);
        (0..a)
            .map(|m| c0[m] ^ c1[m] ^ u32::from(m == idx))
            .collect()
    };
    let mut rng = Rng(3107);
    let mut vals = vec![0u32; a];
    for _ in 0..40 {
        for &i in &low {
            vals[i] = rng.nonzero_elem(k.limit());
        }
        let l_mask = curve(&vals);
        if rank(l_mask.iter().copied()) == a {
            let p_mask = delta(&vals, low[0]);
            let mut q_mask = vec![0u32; a];
            q_mask[low[0]] = 1;
            return Some([l_mask, p_mask, q_mask]);
        }
    }
    None
}

fn patterns(r: &TensorF2, k: &FastField) -> Vec<[Vec<u32>; 3]> {
    let a = r.dims[0];
    let deg = k.deg() as usize;
    let mut out = Vec::new();
    if let Some(g) = grid(r)
        && g[0].len() >= 2
    {
        let n = g.len();
        let cols = g[0].len();
        let exps: Vec<usize> = (0..n).map(|j| (1usize << j) - 1).collect();
        if n >= 3 && 2 * exps[n - 1] < deg && exps[n - 1] < deg {
            let mut rng = Rng(165);
            let mut found_cos = Vec::new();
            for _ in 0..160 {
                let cand: Vec<u32> = (0..cols).map(|_| rng.nonzero_elem(k.limit())).collect();
                let span_rk = rank(
                    cand.iter()
                        .flat_map(|&x| exps.iter().map(move |&p| k.mul(1u32 << p, x))),
                );
                if span_rk == a {
                    found_cos.push(cand);
                    if found_cos.len() >= MAX_SIDON_TRIES {
                        break;
                    }
                }
            }
            for co in found_cos {
                let mut l_mask = vec![0u32; a];
                let mut s_mask = vec![0u32; a];
                let mut u_mask = vec![0u32; a];
                for (i, row) in g.iter().enumerate() {
                    let pw = 1u32 << exps[i];
                    for (j, &idx) in row.iter().enumerate() {
                        l_mask[idx] = k.mul(pw, co[j]);
                        if j == 1 {
                            s_mask[idx] = pw;
                        }
                        if j == 2 {
                            u_mask[idx] = pw;
                        }
                    }
                }
                out.push([l_mask, s_mask, u_mask]);
            }
        }
        if n <= deg && n * cols <= deg {
            let co: Vec<u32> = (0..cols).map(|j| 1u32 << (n * j)).collect();
            let mut l_mask = vec![0u32; a];
            let mut s_mask = vec![0u32; a];
            let mut u_mask = vec![0u32; a];
            for (i, row) in g.iter().enumerate() {
                let pw = 1u32 << i;
                for (j, &idx) in row.iter().enumerate() {
                    l_mask[idx] = k.mul(pw, co[j]);
                    if j == 1 {
                        s_mask[idx] = pw;
                    }
                    if j == 2 {
                        u_mask[idx] = pw;
                    }
                }
            }
            out.push([l_mask, s_mask, u_mask]);
        }
    }
    if let Some(pat) = arcs(r, k) {
        out.push(pat);
    }
    let l_mask: Vec<u32> = (0..a).map(|j| 1u32 << j).collect();
    let mut s_mask = vec![0u32; a];
    s_mask[0] = 1;
    let mut u_mask = vec![0u32; a];
    if a >= 2 {
        u_mask[1] = 1;
    }
    out.push([l_mask, s_mask, u_mask]);
    out
}

/// Solve for transfer tuples `(Q_0, ..., Q_{k-1})` satisfying `T_{Q_i}^* = F T_{u_i}^*`
/// for a shared linear map `F : B_K^* -> B_K^*`, greedily keeping tuples that add
/// `c` independent columns each to the stacked `[H, H^{(1)}, ...]` matrix.
fn transfer_search(r: &TensorF2, k_field: &FastField, masks: &[Vec<u32>]) -> Vec<Vec<Vec<u32>>> {
    let [a, b, c] = r.dims;
    let k = masks.len();
    let base = trans_matrix(r, masks);
    let mut stack_pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(k * b);
    for row in &base {
        let mut v = row.clone();
        k_field.insert_pivot(&mut stack_pivs, &mut v, k * b);
    }
    if stack_pivs.len() != c {
        return Vec::new();
    }

    let mut old = Vec::with_capacity(k * c);
    for m in masks {
        old.extend(slice_cols(&slice_k(r, m), c));
    }
    // Dependencies among the k*c columns of `old` (rows are B-coordinates).
    let mut dep_rows = Vec::with_capacity(b);
    for i in 0..b {
        dep_rows.push(old.iter().map(|v| v[i]).collect::<Vec<u32>>());
    }
    let deps = k_field.nullspace(&dep_rows, k * c);
    let mut eq_pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(k * a);
    for dep in &deps {
        for i in 0..b {
            let mut row = Vec::with_capacity(k * a);
            for j in 0..k {
                let off = j * c;
                for m in 0..a {
                    let word = r.bits[m * b + i];
                    let mut acc = 0u32;
                    for s in ones(word) {
                        acc ^= dep[off + s];
                    }
                    row.push(acc);
                }
            }
            if k_field.insert_pivot(&mut eq_pivs, &mut row, k * a) && eq_pivs.len() == k * a {
                return Vec::new();
            }
        }
    }
    let eq_rows: Vec<Vec<u32>> = eq_pivs.into_iter().map(|(_, v)| v).collect();
    let cands = k_field.nullspace(&eq_rows, k * a);

    let mut chosen = Vec::new();
    for v in cands {
        if chosen.len() >= MAX_TRANSFERS || stack_pivs.len() + c > k * b {
            break;
        }
        let q: Vec<Vec<u32>> = (0..k).map(|j| v[j * a..(j + 1) * a].to_vec()).collect();
        let h = trans_matrix(r, &q);
        let before = stack_pivs.len();
        let mut trial = stack_pivs.clone();
        for row in h {
            let mut cand = row;
            k_field.insert_pivot(&mut trial, &mut cand, k * b);
        }
        if trial.len() == before + c {
            stack_pivs = trial;
            chosen.push(q);
        }
    }
    chosen
}

fn independent_indices_wide(vecs: &[Vec<u64>]) -> Vec<usize> {
    let mut pivs: Vec<(usize, Vec<u64>)> = Vec::new();
    let mut ids = Vec::new();
    for (i, raw) in vecs.iter().enumerate() {
        let mut v = raw.clone();
        loop {
            let Some((wi, &word)) = v.iter().enumerate().find(|&(_, w)| *w != 0) else {
                break;
            };
            let bit = wi * 64 + (word.trailing_zeros() as usize);
            if let Some(pos) = pivs.iter().position(|&(p, _)| p == bit) {
                for (d, &s) in v.iter_mut().zip(&pivs[pos].1) {
                    *d ^= s;
                }
            } else {
                let pos = pivs.partition_point(|&(p, _)| p < bit);
                pivs.insert(pos, (bit, v));
                ids.push(i);
                break;
            }
        }
    }
    ids
}

/// Select coordinate projections on axes 0, 1, 2 to make `t` concise, returning
/// `(concise_tensor, project_steps)` so any proof on `concise_tensor` wraps
/// cleanly in `Step::Project` for the original `t`.
fn concise_project(t: &TensorF2) -> (TensorF2, Vec<(u8, Vec<u32>)>) {
    let mut cur = t.clone();
    let mut axes = [0usize, 1, 2];
    let mut wraps = Vec::new();
    for _ in 0..3 {
        let [a, b, c] = cur.dims;
        let words = (b * c).div_ceil(64).max(1);
        let slices: Vec<Vec<u64>> = (0..a)
            .map(|i| {
                let mut v = vec![0u64; words];
                let row = &cur.bits[i * b..(i + 1) * b];
                for (j, &w) in row.iter().enumerate() {
                    let base = j * c;
                    for o in ones(w) {
                        let idx = base + o;
                        v[idx >> 6] |= 1u64 << (idx & 63);
                    }
                }
                v
            })
            .collect();
        let ids = independent_indices_wide(&slices);
        if ids.is_empty() {
            break;
        }
        if ids.len() < a {
            let map: Vec<u32> = ids.iter().map(|&i| 1u32 << i).collect();
            wraps.push((axes[0] as u8, map.clone()));
            cur = cur.map(0, &map);
        }
        cur = cur.permute([1, 2, 0]);
        axes = [axes[1], axes[2], axes[0]];
    }
    (cur, wraps)
}

fn wrap_projects(mut step: Step, wraps: &[(u8, Vec<u32>)]) -> Step {
    for (axis, map) in wraps.iter().rev() {
        step = Step::Project(*axis, map.clone(), Box::new(step));
    }
    step
}

fn apply_order_local(t: &TensorF2, g: &[u32], order: &[u8]) -> (TensorF2, Vec<u32>) {
    let rows: Vec<u32> = order.iter().map(|&x| 1u32 << x).collect();
    let t_ord = t.map(0, &rows);
    let g_ord: Vec<u32> = g
        .iter()
        .map(|&v| {
            let mut nv = 0u32;
            for (i, &x) in order.iter().enumerate() {
                if (v >> x) & 1 != 0 {
                    nv |= 1u32 << i;
                }
            }
            nv
        })
        .collect();
    (t_ord, bbase_desc(&g_ord))
}

fn grid_order(t: &TensorF2) -> Option<Vec<u8>> {
    let g = grid(t)?;
    let cols = g.first()?.len();
    let mut order = Vec::with_capacity(t.dims[0]);
    for j in 0..cols {
        for row in &g {
            order.push(row[j] as u8);
        }
    }
    if order.len() == t.dims[0] && order.iter().enumerate().any(|(i, &x)| usize::from(x) != i) {
        Some(order)
    } else {
        None
    }
}

/// Find the strongest standalone Rule B proof (no nested children) on `t`,
/// restricting mask count to `k_order`.
fn search_rule_b_leaf(t: &TensorF2, k_order: &[usize], b: &Budget) -> Option<(usize, Step)> {
    let mut best_lb = 0usize;
    let mut best_step: Option<Step> = None;
    for &k in k_order {
        for perm in PERMS {
            if b.expired() {
                break;
            }
            let r = t.permute(perm.map(usize::from));
            let [a, dim_b, c] = r.dims;
            if !(k..=MAX_SEARCH_A).contains(&a)
                || dim_b == 0
                || c == 0
                || r.support(2).len() != c
                || r.support(1).len() != dim_b
            {
                continue;
            }
            let Some(poly) = first_irreducible_poly(a as u8) else {
                continue;
            };
            let Ok(k_field) = FastField::new(a as u8, poly) else {
                continue;
            };
            let mut seen_masks = BTreeSet::new();
            for pat in patterns(&r, &k_field) {
                if b.expired() {
                    break;
                }
                let masks: Vec<Vec<u32>> = pat[..k].to_vec();
                if rank(masks[0].iter().copied()) != a || !seen_masks.insert(masks.clone()) {
                    continue;
                }
                let transfers = transfer_search(&r, &k_field, &masks);
                let try_free = k == 3 && dim_b <= 14;
                let free_flag = if try_free {
                    let mats: Vec<Vec<Vec<u32>>> = masks.iter().map(|m| slice_k(&r, m)).collect();
                    let mut old = Vec::with_capacity(k * c);
                    for mat in &mats {
                        old.extend(slice_cols(mat, c));
                    }
                    k_field.rank(&old, dim_b) < dim_b
                        && sudriter_cert::output_transfer::check_free_word(
                            &k_field, &mats, dim_b, c,
                        )
                } else {
                    false
                };
                let Ok((st, _, _)) =
                    verify_transfer_premises(&r, &k_field, &masks, &transfers, free_flag)
                else {
                    continue;
                };
                let lb = st.basic_lower_bound();
                if lb <= best_lb {
                    continue;
                }
                let w = Witness {
                    perm,
                    degree: a as u8,
                    poly,
                    masks,
                    transfers,
                    free: free_flag,
                    mode: Mode::RuleB { coupled: None },
                    children: Vec::new(),
                };
                let step = Step::OutputTransfer(Box::new(w));
                if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
                    best_lb = lb;
                    best_step = Some(step);
                }
            }
        }
    }
    best_step.map(|s| (best_lb, s))
}

fn prove_sub_tensor(
    p_g: &TensorF2,
    k_order: &[usize],
    stop_at: Option<usize>,
    b: &Budget,
) -> Option<(usize, Step)> {
    if p_g.dims[0] == 0 {
        return None;
    }
    let l_flat = p_g.ranks().into_iter().max().unwrap_or(0);
    if stop_at.is_some_and(|need| l_flat >= need) {
        return None;
    }
    let (v, wraps) = concise_project(p_g);
    if v.dims.contains(&0) {
        return None;
    }
    let (lb, inner) = search_rule_b_leaf(&v, k_order, b)?;
    if lb <= l_flat {
        return None;
    }
    let step = wrap_projects(inner, &wraps);
    if sudriter_cert::verify(p_g, lb - 1, &step).is_ok() {
        Some((lb, step))
    } else {
        None
    }
}

fn try_rule_b_coupled(
    orig_t: &TensorF2,
    r_tensor: &TensorF2,
    k_field: &FastField,
    perm: [u8; 3],
    poly: u32,
    masks: &[Vec<u32>],
    transfers: &[Vec<Vec<u32>>],
    free: bool,
    st: &TransferStats,
    r: usize,
    b: &Budget,
) -> Option<Step> {
    let (d_lo, e_hi) = st.bounds_at(r);
    if d_lo != e_hi || d_lo <= 0 {
        return None;
    }
    let c = r_tensor.dims[2];
    let fibres = fibre_bases(k_field, masks).ok()?;
    let mut children: Vec<Step> = Vec::new();
    let mut refs: Vec<Option<ChildRef>> = Vec::new();
    let mut sum_cap = 0usize;
    let mut empty_feasible = false;
    for g in fibres {
        if b.expired() {
            return None;
        }
        let p_g = project_a(r_tensor, &g);
        let h_g = if p_g.dims[0] == 0 {
            (0..c).map(|i| 1u32 << i).collect()
        } else {
            bnull_desc(&output_span_basis(&p_g), c)
        };
        if h_g.is_empty() {
            continue;
        }
        let s_g = h_g.len();
        let costs = charge_table(r_tensor, &h_g);
        let best_for = |lg: usize| -> Option<usize> {
            let mut best = None;
            for (j, &cost) in costs.iter().enumerate() {
                if cost != usize::MAX
                    && let (Some(lhs), Some(rhs)) = (
                        cost.checked_add(lg).and_then(|v| v.checked_add(s_g)),
                        r.checked_add(j),
                    )
                    && lhs <= rhs
                {
                    best = Some(j);
                }
            }
            best
        };
        let mut l_g = if p_g.dims[0] == 0 {
            0
        } else {
            p_g.ranks().into_iter().max().unwrap_or(0)
        };
        let mut cref = None;
        if best_for(l_g).is_some_and(|j| j > 0)
            && children.len() < MAX_CHILDREN
            && let Some((sub_lb, sub_step)) = prove_sub_tensor(&p_g, &[2, 3], None, b)
            && sub_lb > l_g
        {
            let child_idx = children.len() as u16;
            children.push(sub_step);
            l_g = sub_lb;
            cref = Some(ChildRef {
                l_g: sub_lb as u16,
                child_idx,
                order: None,
            });
        }
        match best_for(l_g) {
            Some(j) => sum_cap += j,
            None => empty_feasible = true,
        }
        refs.push(cref);
    }
    if !empty_feasible && (sum_cap as isize) >= d_lo {
        return None;
    }
    let w = Witness {
        perm,
        degree: k_field.deg(),
        poly,
        masks: masks.to_vec(),
        transfers: transfers.to_vec(),
        free,
        mode: Mode::RuleB {
            coupled: Some(refs),
        },
        children,
    };
    let step = Step::OutputTransfer(Box::new(w));
    sudriter_cert::verify(orig_t, r, &step).ok().map(|()| step)
}

fn projective3(k_field: &FastField, v: [u32; 3]) -> Option<[u32; 3]> {
    let first = v.into_iter().find(|&x| x != 0)?;
    let inv = k_field.inv(first)?;
    Some([
        k_field.mul(inv, v[0]),
        k_field.mul(inv, v[1]),
        k_field.mul(inv, v[2]),
    ])
}

fn plane_normal(k_field: &FastField, u: [u32; 3], v: [u32; 3]) -> Option<[u32; 3]> {
    let n = [
        k_field.mul(u[1], v[2]) ^ k_field.mul(u[2], v[1]),
        k_field.mul(u[2], v[0]) ^ k_field.mul(u[0], v[2]),
        k_field.mul(u[0], v[1]) ^ k_field.mul(u[1], v[0]),
    ];
    projective3(k_field, n)
}

#[allow(clippy::too_many_arguments)]
fn try_rule_c(
    orig_t: &TensorF2,
    r_tensor: &TensorF2,
    k_field: &FastField,
    perm: [u8; 3],
    poly: u32,
    masks: &[Vec<u32>],
    transfers: &[Vec<Vec<u32>>],
    st: &TransferStats,
    families: &[Vec<Vec<u32>>],
    r: usize,
    b: &Budget,
) -> Option<Step> {
    let [a, dim_b, c] = r_tensor.dims;
    if !(st.k == 3
        && st.free
        && st.y == 6
        && st.n == 2
        && a <= MAX_MODE1_A
        && dim_b <= MAX_MODE1_B
        && c <= MAX_MODE1_C)
    {
        return None;
    }
    let c_i = c as i64;
    let r_i = r as i64;
    if 3 * (c_i + 6) - 2 * r_i < 5 || r_i > c_i + 11 || r_i >= 2 * c_i + 3 {
        return None;
    }
    if k_field.rank(&families[0], dim_b) != 3 {
        return None;
    }
    let mut combined = Vec::with_capacity(families[0].len() * 3);
    for fam in families {
        combined.extend_from_slice(fam);
    }
    if k_field.rank(&combined, dim_b) != 9 {
        return None;
    }
    // Extract 3-vector basis of X.
    let mut basis: Vec<Vec<u32>> = Vec::with_capacity(3);
    let mut pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(3);
    for v in &families[0] {
        let mut cand = v.clone();
        if k_field.insert_pivot(&mut pivs, &mut cand, dim_b) {
            basis.push(v.clone());
            if basis.len() == 3 {
                break;
            }
        }
    }
    if basis.len() != 3 {
        return None;
    }
    let mut hm: Vec<[u32; 3]> = Vec::with_capacity(3 * c);
    for v in &families[0] {
        let sol = k_field.solve(&basis, v)?;
        hm.push([sol[0], sol[1], sol[2]]);
    }

    let mut pts: BTreeSet<[u32; 3]> = BTreeSet::new();
    let mut lines: BTreeSet<[u32; 3]> = BTreeSet::new();
    let mut tests: BTreeMap<u32, ([u32; 3], [u32; 3], Vec<u32>, Vec<u32>)> = BTreeMap::new();
    let mut right: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
    for h in 1..(1u32 << c) {
        let mut d_mat = [[0u32; 3]; 3];
        for o in ones(h) {
            for j in 0..3 {
                let row = &hm[j * c + o];
                for m in 0..3 {
                    d_mat[j][m] ^= row[m];
                }
            }
        }
        match k_field.rank_3x3(&d_mat) {
            1 => {
                let col_vec = (0..3)
                    .map(|m| [d_mat[0][m], d_mat[1][m], d_mat[2][m]])
                    .find(|v| *v != [0; 3])?;
                let row_vec = d_mat.iter().copied().find(|v| *v != [0; 3])?;
                let p = projective3(k_field, col_vec)?;
                let tv = projective3(k_field, row_vec)?;
                let (sa, sb) = full_support(r_tensor, &[h]);
                if sa.len() != 3 || sb.len() != 3 {
                    return None;
                }
                if let Some(prev) = right.get(&tv) {
                    if prev != &sb {
                        return None;
                    }
                } else {
                    right.insert(tv, sb.clone());
                }
                pts.insert(p);
                tests.insert(h, (p, tv, sa, sb));
            }
            2 => {
                let cols: Vec<Vec<u32>> = (0..3)
                    .map(|m| vec![d_mat[0][m], d_mat[1][m], d_mat[2][m]])
                    .collect();
                let ns = k_field.nullspace(&cols, 3);
                if ns.len() != 1 {
                    return None;
                }
                lines.insert(projective3(k_field, [ns[0][0], ns[0][1], ns[0][2]])?);
            }
            _ => {}
        }
    }
    let pts_vec: Vec<[u32; 3]> = pts.iter().copied().collect();
    for i in 0..pts_vec.len() {
        for j in (i + 1)..pts_vec.len() {
            if let Some(n) = plane_normal(k_field, pts_vec[i], pts_vec[j]) {
                lines.insert(n);
            }
        }
    }
    if pts.is_empty() || pts.len() > 24 || lines.len() > 60 {
        return None;
    }

    // Check unlisted projective evaluation classes have binary span <= 1.
    let mut ev: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
    for x in 1..(1u32 << a) {
        let mut raw = [0u32; 3];
        for j in 0..3 {
            let mut acc = 0u32;
            for i in ones(x) {
                acc ^= masks[j][i];
            }
            raw[j] = acc;
        }
        let p = projective3(k_field, raw)?;
        ev.entry(p).or_default().push(x);
    }
    for (p, vs) in &ev {
        if !pts.contains(p) && rank(vs.iter().copied()) > 1 {
            return None;
        }
    }
    let mut point_g: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
    for &p in &pts {
        point_g.insert(p, bbase_desc(ev.get(&p)?));
    }
    if tests.values().any(|(p, _, sa, _)| &point_g[p] != sa) {
        return None;
    }

    // Build point projection child proofs on both sides.
    let flip = r_tensor.permute([1, 0, 2]);
    let mut children: Vec<Step> = Vec::new();
    let mut pt_refs: Vec<Option<ChildRef>> = Vec::with_capacity(point_g.len() + right.len());
    for (side_tensor, groups) in [(r_tensor, &point_g), (&flip, &right)] {
        let pref_order = grid_order(side_tensor);
        for g in groups.values() {
            if b.expired() {
                return None;
            }
            let candidates = if let Some(ord) = &pref_order {
                vec![Some(ord.clone()), None]
            } else {
                vec![None]
            };
            let mut resolved = None;
            for ord_opt in candidates {
                let (t_ord, g_ord) = if let Some(ord) = &ord_opt {
                    apply_order_local(side_tensor, g, ord)
                } else {
                    (side_tensor.clone(), g.clone())
                };
                let p_g = project_a(&t_ord, &g_ord);
                let h_g = if p_g.dims[0] == 0 {
                    (0..c).map(|i| 1u32 << i).collect()
                } else {
                    bnull_desc(&output_span_basis(&p_g), c)
                };
                let s_g = h_g.len();
                let costs = charge_table(&t_ord, &h_g);
                let ok_at = |lg: usize| -> bool {
                    let mut any = false;
                    for (j, &cost) in costs.iter().enumerate() {
                        if cost != usize::MAX
                            && let (Some(lhs), Some(rhs)) = (
                                cost.checked_add(lg).and_then(|v| v.checked_add(s_g)),
                                r.checked_add(j),
                            )
                            && lhs <= rhs
                        {
                            any = true;
                            let t_ub = (r + j) - (lg + s_g);
                            if j > 1 || t_ub > 3 || (t_ub == 3 && j == 0) {
                                return false;
                            }
                        }
                    }
                    any
                };
                let l_flat = if p_g.dims[0] == 0 {
                    0
                } else {
                    p_g.ranks().into_iter().max().unwrap_or(0)
                };
                if ok_at(l_flat) {
                    resolved = Some((None::<(u16, Step, Option<Vec<u8>>)>,));
                    break;
                }
                if children.len() < MAX_CHILDREN
                    && let Some((sub_lb, sub_step)) = prove_sub_tensor(&p_g, &[3, 2], None, b)
                    && ok_at(sub_lb)
                {
                    resolved = Some((Some((sub_lb as u16, sub_step, ord_opt)),));
                    break;
                }
            }
            let (entry,) = resolved?;
            if let Some((l_g, sub_step, order)) = entry {
                let child_idx = children.len() as u16;
                children.push(sub_step);
                pt_refs.push(Some(ChildRef {
                    l_g,
                    child_idx,
                    order,
                }));
            } else {
                pt_refs.push(None);
            }
        }
    }

    // Build plane projection checks on left side.
    let mut pl_refs: Vec<Option<ChildRef>> = Vec::with_capacity(lines.len());
    for normal in &lines {
        if b.expired() {
            return None;
        }
        let mut g_raw = Vec::new();
        for (p, vs) in &ev {
            if k_field.dot(normal, p) == 0 {
                g_raw.extend_from_slice(vs);
            }
        }
        let g = bbase_desc(&g_raw);
        let p_g = project_a(r_tensor, &g);
        let h_g = if p_g.dims[0] == 0 {
            (0..c).map(|i| 1u32 << i).collect()
        } else {
            bnull_desc(&output_span_basis(&p_g), c)
        };
        let s_g = h_g.len();
        if s_g > MAX_PLANE_H_DIM {
            return None;
        }
        // Quick non-child checks (independent of L_G).
        for x in 1..(1u32 << s_g) {
            let mut h = 0u32;
            for j in ones(x) {
                h ^= h_g[j];
            }
            if !tests.contains_key(&h) && full_support(r_tensor, &[h]).0.len() < 6 {
                return None;
            }
        }
        let on_line: Vec<[u32; 3]> = pts
            .iter()
            .copied()
            .filter(|p| k_field.dot(normal, p) == 0)
            .collect();
        for i in 0..on_line.len() {
            for j in (i + 1)..on_line.len() {
                let mut union = point_g[&on_line[i]].clone();
                union.extend_from_slice(&point_g[&on_line[j]]);
                if rank(union) < 6 {
                    return None;
                }
            }
        }
        let ok_plane = |lg: usize| -> bool {
            let target = r as isize - lg as isize - s_g as isize + 4;
            let max_d = s_g.min(2) as isize;
            (r as isize - lg as isize - s_g as isize + max_d <= 7)
                && (s_g < 3 || internal_three(r_tensor, &h_g, target))
        };
        let l_flat = if p_g.dims[0] == 0 {
            0
        } else {
            p_g.ranks().into_iter().max().unwrap_or(0)
        };
        if ok_plane(l_flat) {
            pl_refs.push(None);
        } else if children.len() < MAX_CHILDREN
            && let Some((sub_lb, sub_step)) = prove_sub_tensor(&p_g, &[3, 2], None, b)
            && ok_plane(sub_lb)
        {
            let child_idx = children.len() as u16;
            children.push(sub_step);
            pl_refs.push(Some(ChildRef {
                l_g: sub_lb as u16,
                child_idx,
                order: None,
            }));
        } else {
            return None;
        }
    }

    // Build plane projection checks on right side.
    let mut right_lines: BTreeSet<[u32; 3]> = BTreeSet::new();
    let right_pts: Vec<[u32; 3]> = right.keys().copied().collect();
    for i in 0..right_pts.len() {
        for j in (i + 1)..right_pts.len() {
            if let Some(n) = plane_normal(k_field, right_pts[i], right_pts[j]) {
                right_lines.insert(n);
            }
        }
    }
    let mut pr_refs: Vec<Option<ChildRef>> = Vec::with_capacity(right_lines.len());
    for normal in &right_lines {
        if b.expired() {
            return None;
        }
        let mut g_raw = Vec::new();
        for (tp, sb) in &right {
            if k_field.dot(normal, tp) == 0 {
                g_raw.extend_from_slice(sb);
            }
        }
        let g = bbase_desc(&g_raw);
        let p_g = project_a(&flip, &g);
        let h_g = if p_g.dims[0] == 0 {
            (0..c).map(|i| 1u32 << i).collect()
        } else {
            bnull_desc(&output_span_basis(&p_g), c)
        };
        let s_g = h_g.len();
        let ok_plane = |lg: usize| -> bool {
            let target = r as isize - lg as isize - s_g as isize + 4;
            let max_d = s_g.min(2) as isize;
            (r as isize - lg as isize - s_g as isize + max_d <= 7)
                && (s_g < 3 || internal_three(&flip, &h_g, target))
        };
        let l_flat = if p_g.dims[0] == 0 {
            0
        } else {
            p_g.ranks().into_iter().max().unwrap_or(0)
        };
        if ok_plane(l_flat) {
            pr_refs.push(None);
        } else if children.len() < MAX_CHILDREN
            && let Some((sub_lb, sub_step)) = prove_sub_tensor(&p_g, &[3, 2], None, b)
            && ok_plane(sub_lb)
        {
            let child_idx = children.len() as u16;
            children.push(sub_step);
            pr_refs.push(Some(ChildRef {
                l_g: sub_lb as u16,
                child_idx,
                order: None,
            }));
        } else {
            return None;
        }
    }

    let w = Witness {
        perm,
        degree: k_field.deg(),
        poly,
        masks: masks.to_vec(),
        transfers: transfers.to_vec(),
        free: true,
        mode: Mode::RuleBC {
            pts: pt_refs,
            planes_left: pl_refs,
            planes_right: pr_refs,
        },
        children,
    };
    let step = Step::OutputTransfer(Box::new(w));
    sudriter_cert::verify(orig_t, r, &step).ok().map(|()| step)
}

fn search_at_cap(t: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    for &k in &[3usize, 2] {
        for perm in PERMS {
            if b.expired() {
                return None;
            }
            let r_tensor = t.permute(perm.map(usize::from));
            let [a, dim_b, c] = r_tensor.dims;
            if !(k..=MAX_SEARCH_A).contains(&a)
                || dim_b == 0
                || c == 0
                || r_tensor.support(2).len() != c
                || r_tensor.support(1).len() != dim_b
            {
                continue;
            }
            let Some(poly) = first_irreducible_poly(a as u8) else {
                continue;
            };
            let Ok(k_field) = FastField::new(a as u8, poly) else {
                continue;
            };
            let mut seen_masks = BTreeSet::new();
            for pat in patterns(&r_tensor, &k_field) {
                if b.expired() {
                    return None;
                }
                let masks: Vec<Vec<u32>> = pat[..k].to_vec();
                if rank(masks[0].iter().copied()) != a || !seen_masks.insert(masks.clone()) {
                    continue;
                }
                let transfers = transfer_search(&r_tensor, &k_field, &masks);
                let free_flag = if k == 3 && dim_b <= 14 {
                    let mats: Vec<Vec<Vec<u32>>> =
                        masks.iter().map(|m| slice_k(&r_tensor, m)).collect();
                    let mut old = Vec::with_capacity(k * c);
                    for mat in &mats {
                        old.extend(slice_cols(mat, c));
                    }
                    k_field.rank(&old, dim_b) < dim_b
                        && sudriter_cert::output_transfer::check_free_word(
                            &k_field, &mats, dim_b, c,
                        )
                } else {
                    false
                };
                let Ok((st, families, _)) =
                    verify_transfer_premises(&r_tensor, &k_field, &masks, &transfers, free_flag)
                else {
                    continue;
                };
                let (d_lo, e_hi) = st.bounds_at(cap);
                if d_lo > e_hi {
                    let w = Witness {
                        perm,
                        degree: a as u8,
                        poly,
                        masks: masks.clone(),
                        transfers: transfers.clone(),
                        free: free_flag,
                        mode: Mode::RuleB { coupled: None },
                        children: Vec::new(),
                    };
                    let step = Step::OutputTransfer(Box::new(w));
                    if sudriter_cert::verify(t, cap, &step).is_ok() {
                        return Some(step);
                    }
                }
                if d_lo == e_hi
                    && d_lo > 0
                    && let Some(step) = try_rule_b_coupled(
                        t, &r_tensor, &k_field, perm, poly, &masks, &transfers, free_flag, &st,
                        cap, b,
                    )
                {
                    return Some(step);
                }
                if k == 3
                    && let Some(step) = try_rule_c(
                        t, &r_tensor, &k_field, perm, poly, &masks, &transfers, &st, &families,
                        cap, b,
                    )
                {
                    return Some(step);
                }
            }
        }
    }
    None
}

/// Probe `OutputTransfer` at the closed-form maximum Rule-C eligible caps in
/// `low..=high` (root-only). Returns the strongest certified `(lb, step)`.
pub fn probe_lower(t: &TensorF2, low: usize, high: usize, b: &Budget) -> Option<(usize, Step)> {
    if low > high
        || b.frontier
        || b.expired()
        || !t.dims.iter().any(|&n| (2..=MAX_SEARCH_A).contains(&n))
    {
        return None;
    }
    let mut caps: Vec<usize> = t
        .dims
        .into_iter()
        .filter(|&c| c > 0 && c <= MAX_MODE1_C)
        .map(|c| ((3 * c + 13) / 2).min(c + 11).min(2 * c + 2))
        .filter(|&r| r >= low && r <= high)
        .collect();
    caps.sort_unstable_by(|a, b| b.cmp(a));
    caps.dedup();
    if caps.is_empty() {
        caps.push(low);
    }
    for cap in caps {
        if b.expired() {
            break;
        }
        if let Some(step) = search_at_cap(t, cap, b)
            && sudriter_cert::verify(t, cap, &step).is_ok()
        {
            return Some((cap + 1, step));
        }
    }
    None
}

impl Rule for OutputTransfer {
    fn id(&self) -> RuleId {
        RuleId::OutputTransfer
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap < s.tensor.bits.len()
            && s.tensor.dims.iter().any(|&n| (2..=MAX_SEARCH_A).contains(&n)))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return Applicability::Skip;
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        match search_at_cap(s.tensor(), s.cap(), &b) {
            Some(step) => Excluded(step),
            None => Open,
        }
    }
}
