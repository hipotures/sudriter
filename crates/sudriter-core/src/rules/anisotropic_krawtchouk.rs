//! Universal `AnisotropicKrawtchouk` producer (SDT v2 opcode 43).
//!
//! Two complementary exact-certificate stages, both 100% universal across all 3
//! axes and invariant under `GL(a) x GL(b) x GL(c)`:
//! - **Stage A (`CutParity` — `ASTRA_ETG_F2` Rule A):**
//!   Runs on axes with `dim <= 12` and `max_d < r <= MAX_CAP`. Groups masks into
//!   parity-bucket profiles via FWHT, runs a Phase-I-free cutting-plane simplex
//!   over Krawtchouk dual coefficients `c_j >= 0`, rounds to exact integer scores
//!   `f[0..=r]`, and self-verifies with the exact `I512` verifier.
//! - **Stage B (`AnisotropicDual` — `ETG-AK`):**
//!   Runs on axes with `dim <= 6` and `r <= 40`. Solves the finite-F2
//!   Bochner–MacWilliams LP combining `B_j(v) >= 0` (`j in 1..=r`, `v in 0..2^a`,
//!   separated via FWHT) and strictly undominated 2-slice subspace bounds
//!   (idempotent pencils + `1x2` / `2x1` block flattenings). Extracts the exact
//!   Farkas dual certificate, rounds to sparse nonnegative integer multipliers
//!   `(mu, alpha)`, and self-verifies with the exact `I512` verifier (trying both
//!   `use_parity = false` and `use_parity = true`).
use super::*;
use std::collections::BTreeSet;
use sudriter_cert::{
    anisotropic_krawtchouk::{
        DualTerm, MAX_AXIS_DIM, MAX_CAP, MAX_DUAL_TERMS, MAX_PENCILS, MAX_SCORE_ABS, MAX_WEIGHT,
        PencilCut, PencilTerm, Witness,
    },
    inverse_triple::oriented,
    pencil_dual::{MAX_BLOCK_SIZE, block_flat_rank, pencil_demand},
};

const MAX_STAGE_B_DIM: usize = 6;
const MAX_STAGE_B_CAP: usize = 40;
const MAX_ROOT_WALL: Duration = Duration::from_millis(250);
const MAX_PROBE_WALL: Duration = Duration::from_millis(150);

pub struct AnisotropicKrawtchouk;

fn fwht_i64(arr: &mut [i64]) {
    let n = arr.len();
    let mut step = 1usize;
    while step < n {
        let stride = step * 2;
        for base in (0..n).step_by(stride) {
            for i in base..(base + step) {
                let x = arr[i];
                let y = arr[i + step];
                arr[i] = x + y;
                arr[i + step] = x - y;
            }
        }
        step = stride;
    }
}

fn fwht_f64(arr: &mut [f64]) {
    let n = arr.len();
    let mut step = 1usize;
    while step < n {
        let stride = step * 2;
        for base in (0..n).step_by(stride) {
            for i in base..(base + step) {
                let x = arr[i];
                let y = arr[i + step];
                arr[i] = x + y;
                arr[i + step] = x - y;
            }
        }
        step = stride;
    }
}

/// Normalized Krawtchouk table `k_norm[w][j] = K_j(w; r) / C(r, j)` in `f64`,
/// staying inside `[-1.0, 1.0]` for all `r <= 128`.
fn kraw_norm_table(r: usize) -> Vec<Vec<f64>> {
    let mut tab = vec![vec![0.0f64; r + 1]; r + 1];
    for (w, row) in tab.iter_mut().enumerate() {
        row[0] = 1.0;
        if r == 0 {
            continue;
        }
        let rf = r as f64;
        let delta = rf - 2.0 * w as f64;
        row[1] = delta / rf;
        for j in 1..r {
            let jf = j as f64;
            row[j + 1] = (delta * row[j] - jf * row[j - 1]) / (rf - jf);
        }
    }
    tab
}

/// Exact `K_j(w; r)` in `i128` (returns `None` on overflow for very large `r`).
fn kraw_i128_row(r: usize, w: usize) -> Option<Vec<i128>> {
    let mut row = Vec::with_capacity(r + 1);
    row.push(1i128);
    if r == 0 {
        return Some(row);
    }
    let delta = r as i128 - 2 * w as i128;
    row.push(delta);
    for j in 1..r {
        let t1 = delta.checked_mul(row[j])?;
        let t2 = (r as i128 - j as i128 + 1).checked_mul(row[j - 1])?;
        let num = t1.checked_sub(t2)?;
        row.push(num / (j as i128 + 1));
    }
    Some(row)
}

/// Binomial coefficients `C(r, j)` in `f64` for `j = 0..=r`.
fn binom_f64(r: usize) -> Vec<f64> {
    let mut c = vec![1.0f64; r + 1];
    for j in 1..=r {
        c[j] = c[j - 1] * ((r + 1 - j) as f64) / (j as f64);
    }
    c
}

/// Exact contraction ranks `ranks[0..1<<a]` (with `ranks[0] = 0`) in Gray order.
fn slice_ranks(ot: &TensorF2, stop: &dyn Fn() -> bool) -> Option<(Vec<usize>, usize)> {
    let a = ot.dims[0];
    let n_masks = 1usize << a;
    let unit: Vec<Vec<u32>> = (0..a).map(|i| ot.contraction(0, 1u32 << i)).collect();
    let mut cur = vec![0u32; ot.dims[1]];
    let mut prev = 0usize;
    let mut ranks = vec![0usize; n_masks];
    let mut max_d = 0usize;
    for step in 1..n_masks {
        if step & 127 == 0 && stop() {
            return None;
        }
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        for (dst, &src) in cur.iter_mut().zip(&unit[bit]) {
            *dst ^= src;
        }
        let d = rank(cur.iter().copied());
        ranks[gray] = d;
        max_d = max_d.max(d);
    }
    Some((ranks, max_d))
}

/// Minimal dictionary simplex for `min obj^T x` subject to `A x <= b, x >= 0`
/// with explicit slack columns so Phase-I Farkas multipliers `y >= 0` can be
/// read directly from the final objective row.
enum LpResult {
    Optimal(Vec<f64>),
    Infeasible(Vec<f64>),
    Aborted,
}

fn simplex_min_le(
    a_rows: &[Vec<f64>],
    b_rhs: &[f64],
    obj: &[f64],
    n_vars: usize,
    max_iters: usize,
    stop: &dyn Fn() -> bool,
) -> LpResult {
    let m = a_rows.len();
    if m == 0 || n_vars == 0 {
        return LpResult::Aborted;
    }
    let need_phase1 = b_rhs.iter().any(|&v| v < -1e-11);
    let x0_col = n_vars;
    let slack_off = n_vars + usize::from(need_phase1);
    let total_cols = slack_off + m;
    let rhs_col = total_cols;
    let stride = total_cols + 1;

    let mut tab = vec![0.0f64; (m + 1) * stride];
    let mut basis: Vec<usize> = (0..m).map(|i| slack_off + i).collect();
    for i in 0..m {
        let base = i * stride;
        tab[base..base + n_vars].copy_from_slice(&a_rows[i]);
        if need_phase1 && b_rhs[i] < -1e-11 {
            tab[base + x0_col] = -1.0;
        }
        tab[base + slack_off + i] = 1.0;
        tab[base + rhs_col] = b_rhs[i];
    }

    let pivot = |tab: &mut [f64], basis: &mut [usize], leave: usize, enter: usize| {
        let lbase = leave * stride;
        let inv_p = 1.0 / tab[lbase + enter];
        for c in 0..=rhs_col {
            tab[lbase + c] *= inv_p;
        }
        tab[lbase + enter] = 1.0;
        for r in 0..=m {
            if r == leave {
                continue;
            }
            let rbase = r * stride;
            let f = tab[rbase + enter];
            if f.abs() < 1e-15 {
                tab[rbase + enter] = 0.0;
                continue;
            }
            for c in 0..=rhs_col {
                tab[rbase + c] -= f * tab[lbase + c];
            }
            tab[rbase + enter] = 0.0;
        }
        basis[leave] = enter;
    };

    let run_pivots = |tab: &mut [f64],
                      basis: &mut [usize],
                      forbid_x0: bool,
                      budget: &mut usize|
     -> bool {
        let obj_base = m * stride;
        while *budget > 0 {
            *budget -= 1;
            if *budget & 63 == 0 && stop() {
                return false;
            }
            // Dantzig pricing (switch to Bland if near degeneracy stalls).
            let mut enter = None;
            let mut best_rc = -1e-9;
            for c in 0..total_cols {
                if forbid_x0 && c == x0_col {
                    continue;
                }
                let rc = tab[obj_base + c];
                if rc < best_rc {
                    best_rc = rc;
                    enter = Some(c);
                }
            }
            let Some(enter) = enter else {
                return true;
            };
            let mut leave = None;
            let mut best_ratio = f64::INFINITY;
            for r in 0..m {
                let rbase = r * stride;
                let a = tab[rbase + enter];
                if a > 1e-10 {
                    let ratio = tab[rbase + rhs_col].max(0.0) / a;
                    let tie = (ratio - best_ratio).abs() <= 1e-12
                        && leave.is_none_or(|lv| basis[r] < basis[lv]);
                    if ratio < best_ratio - 1e-12 || tie {
                        best_ratio = ratio;
                        leave = Some(r);
                    }
                }
            }
            let Some(leave) = leave else {
                return false;
            };
            pivot(tab, basis, leave, enter);
        }
        false
    };

    let mut budget = max_iters;
    let obj_base = m * stride;

    if need_phase1 {
        // Minimize x_0: initial objective row has +1 at x0_col.
        tab[obj_base + x0_col] = 1.0;
        let leave = (0..m)
            .min_by(|&a, &b| tab[a * stride + rhs_col].total_cmp(&tab[b * stride + rhs_col]))
            .unwrap();
        pivot(&mut tab, &mut basis, leave, x0_col);
        if !run_pivots(&mut tab, &mut basis, false, &mut budget) {
            return LpResult::Aborted;
        }
        let x0_val = -tab[obj_base + rhs_col];
        if x0_val > 1e-7 {
            let y: Vec<f64> = (0..m)
                .map(|i| tab[obj_base + slack_off + i].max(0.0))
                .collect();
            return LpResult::Infeasible(y);
        }
        // Pivot x_0 out of the basis if still basic at 0.
        if let Some(row_x0) = basis.iter().position(|&b| b == x0_col) {
            if let Some(enter) = (0..total_cols)
                .find(|&c| c != x0_col && tab[row_x0 * stride + c].abs() > 1e-10)
            {
                pivot(&mut tab, &mut basis, row_x0, enter);
            }
        }
        if obj.iter().all(|&v| v == 0.0) {
            let mut x = vec![0.0f64; n_vars];
            for (r, &bv) in basis.iter().enumerate() {
                if bv < n_vars {
                    x[bv] = tab[r * stride + rhs_col].max(0.0);
                }
            }
            return LpResult::Optimal(x);
        }
    }

    // Phase II: minimize obj^T x.
    for c in 0..=rhs_col {
        tab[obj_base + c] = 0.0;
    }
    for c in 0..n_vars {
        tab[obj_base + c] = obj[c];
    }
    for (r, &bv) in basis.iter().enumerate() {
        let rc = tab[obj_base + bv];
        if rc.abs() > 1e-15 {
            let rbase = r * stride;
            for c in 0..=rhs_col {
                tab[obj_base + c] -= rc * tab[rbase + c];
            }
            tab[obj_base + bv] = 0.0;
        }
    }
    if !run_pivots(&mut tab, &mut basis, need_phase1, &mut budget) {
        return LpResult::Aborted;
    }
    let mut x = vec![0.0f64; n_vars];
    for (r, &bv) in basis.iter().enumerate() {
        if bv < n_vars {
            x[bv] = tab[r * stride + rhs_col].max(0.0);
        }
    }
    LpResult::Optimal(x)
}

/// Stage A (`CutParity`, mode 0): finds an exact integer score `f[0..=r]` with
/// `F_j >= 0` (`j = 1..=r`) whose parity-aware FWHT bound excludes cap `r`,
/// via the non-degenerate primal feasibility LP over the exact parity profiles
/// (returning the Farkas multipliers directly on infeasibility).
fn seek_cut_parity(
    ot: &TensorF2,
    r: usize,
    ranks: &[usize],
    max_d: usize,
    stop: &dyn Fn() -> bool,
) -> Option<Box<Witness>> {
    let a = ot.dims[0];
    if a > MAX_AXIS_DIM || r == 0 || r > MAX_CAP || max_d >= r {
        return None;
    }
    let n_masks = 1usize << a;
    let mut hist = vec![0i64; max_d + 1];
    for &d in &ranks[1..] {
        if d == 0 || d > r {
            return None;
        }
        hist[d] += 1;
    }
    // Build parity-bucketed profile `P[lambda][w]` for `w in 0..=max_d + 1`.
    let w_len = max_d + 2;
    let mut profiles = vec![0i64; n_masks * w_len];
    let mut tvec = vec![0i64; n_masks];
    for d in 1..=max_d {
        let cnt = hist[d];
        if cnt == 0 {
            continue;
        }
        if stop() {
            return None;
        }
        tvec.fill(0);
        for h in 1..n_masks {
            if ranks[h] == d {
                tvec[h] = 1;
            }
        }
        fwht_i64(&mut tvec);
        let even_w = d + (d & 1);
        let odd_w = d + 1 - (d & 1);
        for lam in 0..n_masks {
            let even = (cnt + tvec[lam]) / 2;
            let odd = cnt - even;
            let row = &mut profiles[lam * w_len..(lam + 1) * w_len];
            row[even_w] += even;
            row[odd_w] += odd;
        }
    }
    let mut active = Vec::new();
    for w in 1..w_len {
        if (0..n_masks).any(|lam| profiles[lam * w_len + w] > 0) {
            active.push(w);
        }
    }
    if active.is_empty() {
        return None;
    }
    // Deduplicate parity profiles; cap at 512 so Phase-I simplex stays fast.
    let mut unique_rows: Vec<Vec<i64>> = Vec::new();
    let mut seen: BTreeSet<Vec<i64>> = BTreeSet::new();
    for lam in 0..n_masks {
        let sig: Vec<i64> = active
            .iter()
            .map(|&w| profiles[lam * w_len + w])
            .collect();
        if seen.insert(sig.clone()) {
            unique_rows.push(sig);
            if unique_rows.len() > 512 {
                return None;
            }
        }
    }

    let k_norm = kraw_norm_table(r);
    let binom = binom_f64(r);
    let k_int: Option<Vec<Vec<i128>>> = (0..=r).map(|w| kraw_i128_row(r, w)).collect();
    let k_int = k_int?;

    let n_u = unique_rows.len();
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for (l, &w) in active.iter().enumerate() {
        let mut wp = w;
        while wp <= r {
            pairs.push((l, wp));
            wp += 2;
        }
    }
    let n_p = pairs.len();
    let n_vars = n_u + n_p;
    let mut a_rows: Vec<Vec<f64>> = Vec::with_capacity(2 + 2 * active.len() + r);
    let mut b_rhs: Vec<f64> = Vec::with_capacity(2 + 2 * active.len() + r);

    // 1. Convex combination over all distinct parity profiles: sum_u lam_u == 1.
    let mut sum_pos = vec![0.0f64; n_vars];
    for v in &mut sum_pos[..n_u] {
        *v = 1.0;
    }
    let sum_neg: Vec<f64> = sum_pos.iter().map(|&v| -v).collect();
    a_rows.push(sum_pos);
    b_rhs.push(1.0);
    a_rows.push(sum_neg);
    b_rhs.push(-1.0);

    // 2. Mass transport per parity bucket: sum_{wp} p[w->wp] - sum_u u_w lam_u == 0.
    for l in 0..active.len() {
        let mut eq_pos = vec![0.0f64; n_vars];
        for (ui, urow) in unique_rows.iter().enumerate() {
            eq_pos[ui] = -(urow[l] as f64);
        }
        for (pi, &(pl, _)) in pairs.iter().enumerate() {
            if pl == l {
                eq_pos[n_u + pi] = 1.0;
            }
        }
        let eq_neg: Vec<f64> = eq_pos.iter().map(|&v| -v).collect();
        a_rows.push(eq_pos);
        b_rhs.push(0.0);
        a_rows.push(eq_neg);
        b_rhs.push(0.0);
    }

    // 3. Krawtchouk nonnegativity: -sum_{w, wp} p[w->wp] * k_norm[wp][j] <= 1.0 for j = 1..=r.
    for j in 1..=r {
        let mut row = vec![0.0f64; n_vars];
        for (pi, &(_, wp)) in pairs.iter().enumerate() {
            row[n_u + pi] = -k_norm[wp][j];
        }
        a_rows.push(row);
        b_rhs.push(1.0);
    }

    let zero_obj = vec![0.0f64; n_vars];
    let max_iters = if n_u <= 64 { 4000 } else { 6000 };
    let LpResult::Infeasible(y) = simplex_min_le(&a_rows, &b_rhs, &zero_obj, n_vars, max_iters, stop)
    else {
        return None;
    };
    let yk = &y[y.len() - r..];
    let max_yk = yk.iter().copied().fold(0.0f64, f64::max);
    if max_yk <= 0.0 || !max_yk.is_finite() {
        return None;
    }

    // Round Farkas multipliers alpha_j = round((yk[j] / max_yk) * S / C(r, j+1)) >= 0
    // so `F_j = 2^r * alpha_j >= 0` holds automatically, then verify exact CutParity.
    for shift in [40u32, 56, 72, 92] {
        let scale = (1u128 << shift) as f64;
        let mut alphas = vec![0i128; r];
        let mut any_nz = false;
        for j in 0..r {
            if yk[j] > 1e-12 && binom[j + 1] > 0.0 {
                let v = ((yk[j] / max_yk) * scale / binom[j + 1]).round();
                if v >= 1.0 && v < (1u128 << 100) as f64 {
                    alphas[j] = v as i128;
                    any_nz = true;
                }
            }
        }
        if !any_nz {
            continue;
        }
        let mut score = vec![0i128; r + 1];
        let mut ok = true;
        for w in 0..=r {
            let mut acc = 0i128;
            for j in 0..r {
                if alphas[j] != 0 {
                    let Some(term) = alphas[j].checked_mul(k_int[w][j + 1]) else {
                        ok = false;
                        break;
                    };
                    let Some(sum) = acc.checked_add(term) else {
                        ok = false;
                        break;
                    };
                    acc = sum;
                }
            }
            if !ok || acc.unsigned_abs() > MAX_SCORE_ABS {
                ok = false;
                break;
            }
            score[w] = acc;
        }
        if !ok {
            continue;
        }
        let wit = Box::new(Witness::CutParity { score });
        if wit.check_oriented(ot, r).is_ok() {
            return Some(wit);
        }
    }
    None
}

fn invert_sq(mut a: Vec<u32>) -> Option<Vec<u32>> {
    let n = a.len();
    let mut b: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
    for col in 0..n {
        let piv = (col..n).find(|&r| (a[r] >> col) & 1 != 0)?;
        a.swap(col, piv);
        b.swap(col, piv);
        for r in 0..n {
            if r != col && (a[r] >> col) & 1 != 0 {
                a[r] ^= a[col];
                b[r] ^= b[col];
            }
        }
    }
    Some(b)
}

fn extract_anchor(m0: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
    let mut piv = [0u32; 32];
    let mut rows = Vec::new();
    let mut cols = Vec::new();
    for (i, &r) in m0.iter().enumerate() {
        let mut v = r;
        while v != 0 {
            let c = v.trailing_zeros() as usize;
            if piv[c] == 0 {
                piv[c] = v;
                rows.push(i);
                cols.push(c);
                break;
            }
            v ^= piv[c];
        }
    }
    if rows.is_empty() {
        return None;
    }
    let sub: Vec<u32> = rows
        .iter()
        .map(|&ri| {
            cols.iter()
                .enumerate()
                .fold(0u32, |acc, (j, &cj)| acc | (((m0[ri] >> cj) & 1) << j))
        })
        .collect();
    let inv = invert_sq(sub)?;
    let l: Vec<u32> = inv
        .iter()
        .map(|&row| ones(row).fold(0u32, |acc, idx| acc | (1u32 << rows[idx])))
        .collect();
    let r: Vec<u32> = cols.iter().map(|&c| 1u32 << c).collect();
    Some((l, r))
}

fn eval_pencil_anchor(m0: &[u32], m1: &[u32]) -> Option<(usize, Vec<u32>, Vec<u32>)> {
    let (l, r) = extract_anchor(m0)?;
    let n = l.len();
    let mut x = vec![0u32; n];
    for (i, &lrow) in l.iter().enumerate() {
        let mut lm = 0u32;
        for j in ones(lrow) {
            lm ^= m1[j];
        }
        let mut row = 0u32;
        for (k, &rcol) in r.iter().enumerate() {
            row |= parity(lm, rcol) << k;
        }
        x[i] = row;
    }
    Some((pencil_demand(&x), l, r))
}

struct PencilCand {
    u0: u32,
    u1: u32,
    u2: u32,
    lb: usize,
    cut: PencilCut,
}

fn collect_pencils(
    ot: &TensorF2,
    ranks: &[usize],
    stop: &dyn Fn() -> bool,
) -> Option<Vec<PencilCand>> {
    let [a, b, c] = ot.dims;
    let n_masks = 1usize << a;
    let mut mats = vec![Vec::new(); n_masks];
    for h in 1..n_masks {
        if h & 31 == 0 && stop() {
            return None;
        }
        mats[h] = ot.contraction(0, h as u32);
    }
    let can_h = b <= MAX_BLOCK_SIZE && 2 * c <= MAX_BLOCK_SIZE;
    let can_v = 2 * b <= MAX_BLOCK_SIZE && c <= MAX_BLOCK_SIZE;
    let mut out = Vec::new();
    for h1 in 1..n_masks {
        if stop() {
            return None;
        }
        for h2 in (h1 + 1)..n_masks {
            let h3 = h1 ^ h2;
            if h3 < h2 {
                continue;
            }
            let r1 = ranks[h1];
            let r2 = ranks[h2];
            let r3 = ranks[h3];
            let sum_r = r1 + r2 + r3;
            let mut best_d = r1.max(r2).max(r3);
            let mut best_cut: Option<PencilCut> = None;
            if can_h && let Ok(fh) = block_flat_rank(ot, 1, 2, &[h1 as u32, h2 as u32]) && fh > best_d {
                best_d = fh;
                best_cut = Some(PencilCut::FlatHoriz {
                    u0: h1 as u32,
                    u1: h2 as u32,
                });
            }
            if can_v && let Ok(fv) = block_flat_rank(ot, 2, 1, &[h1 as u32, h2 as u32]) && fv > best_d {
                best_d = fv;
                best_cut = Some(PencilCut::FlatVert {
                    u0: h1 as u32,
                    u1: h2 as u32,
                });
            }
            for (u0, u1) in [(h1, h2), (h2, h1), (h3, h1)] {
                if ranks[u0] == 0 {
                    continue;
                }
                if let Some((d, l, r)) = eval_pencil_anchor(&mats[u0], &mats[u1])
                    && d > best_d
                {
                    best_d = d;
                    best_cut = Some(PencilCut::Idempotent {
                        u0: u0 as u32,
                        u1: u1 as u32,
                        l,
                        r,
                    });
                }
            }
            if 2 * best_d > sum_r
                && let Some(cut) = best_cut
            {
                let (u0, u1) = cut.masks();
                out.push(PencilCand {
                    u0,
                    u1,
                    u2: u0 ^ u1,
                    lb: best_d,
                    cut,
                });
            }
        }
    }
    Some(out)
}

/// Stage B (`AnisotropicDual`, mode 1): primal cutting-plane LP with Farkas
/// extraction and zero-trust exact integer verification.
fn seek_anisotropic_dual(
    ot: &TensorF2,
    r: usize,
    ranks: &[usize],
    max_d: usize,
    stop: &dyn Fn() -> bool,
) -> Option<Box<Witness>> {
    let a = ot.dims[0];
    if a > MAX_STAGE_B_DIM || r == 0 || r > MAX_STAGE_B_CAP || max_d > r {
        return None;
    }
    let n_masks = 1usize << a;
    let nf = n_masks as f64;
    let k_norm = kraw_norm_table(r);
    let binom = binom_f64(r);
    let pencils = collect_pencils(ot, ranks, stop)?;

    // Variable layout: for each h in 1..n_masks with ranks[h] < r, variables
    // p[h, w] for w in ranks[h]..r (eliminating p[h, r] = 1 - sum_{w < r} p[h, w]).
    let mut var_off = vec![0usize; n_masks];
    let mut n_vars = 0usize;
    for h in 1..n_masks {
        var_off[h] = n_vars;
        n_vars += r - ranks[h];
    }
    if n_vars == 0 {
        return None;
    }

    // Normalization rows: sum_{w < r} p[h, w] <= 1.0 for each h with ranks[h] < r.
    let mut norm_a: Vec<Vec<f64>> = Vec::new();
    let mut norm_b: Vec<f64> = Vec::new();
    for h in 1..n_masks {
        if ranks[h] < r {
            let mut row = vec![0.0f64; n_vars];
            for v in &mut row[var_off[h]..var_off[h] + (r - ranks[h])] {
                *v = 1.0;
            }
            norm_a.push(row);
            norm_b.push(1.0);
        }
    }
    let m_norm = norm_a.len();

    // Seed active Krawtchouk cuts: (v=0, j=1..=r) [WD] and (v=1..N-1, j=1) [PencilDual].
    let mut active_k: Vec<(u32, u16)> = Vec::new();
    let mut seen_k: BTreeSet<(u32, u16)> = BTreeSet::new();
    for j in 1..=r as u16 {
        active_k.push((0, j));
        seen_k.insert((0, j));
    }
    for v in 1..n_masks as u32 {
        active_k.push((v, 1));
        seen_k.insert((v, 1));
    }
    let mut active_p: Vec<usize> = if pencils.len() <= 80 {
        (0..pencils.len()).collect()
    } else {
        Vec::new()
    };
    let mut seen_p: BTreeSet<usize> = active_p.iter().copied().collect();

    let make_k_row = |v: u32, j: u16| -> (Vec<f64>, f64) {
        let ju = usize::from(j);
        let kr = k_norm[r][ju];
        let mut row = vec![0.0f64; n_vars];
        let mut rhs_sum = 1.0 + 0.0; // K_j(0) / C(r, j) == 1.0
        for h in 1..n_masks {
            let sgn = if parity(h as u32, v) == 0 { 1.0 } else { -1.0 };
            rhs_sum += sgn * kr;
            let off = var_off[h];
            for w in ranks[h]..r {
                row[off + (w - ranks[h])] = -sgn * (k_norm[w][ju] - kr) / nf;
            }
        }
        (row, rhs_sum / nf)
    };
    let make_p_row = |p_idx: usize| -> (Vec<f64>, f64) {
        let p = &pencils[p_idx];
        let mut row = vec![0.0f64; n_vars];
        for h in [p.u0 as usize, p.u1 as usize, p.u2 as usize] {
            let off = var_off[h];
            for w in ranks[h]..r {
                row[off + (w - ranks[h])] = (r - w) as f64;
            }
        }
        (row, 3.0 * r as f64 - 2.0 * p.lb as f64)
    };

    let zero_obj = vec![0.0f64; n_vars];
    let max_rounds = 12;

    for _ in 0..max_rounds {
        if stop() {
            return None;
        }
        let mut a_rows = norm_a.clone();
        let mut b_rhs = norm_b.clone();
        for &(v, j) in &active_k {
            let (row, rhs) = make_k_row(v, j);
            a_rows.push(row);
            b_rhs.push(rhs);
        }
        for &p_idx in &active_p {
            let (row, rhs) = make_p_row(p_idx);
            a_rows.push(row);
            b_rhs.push(rhs);
        }
        match simplex_min_le(&a_rows, &b_rhs, &zero_obj, n_vars, 3500, stop) {
            LpResult::Aborted => return None,
            LpResult::Infeasible(y) => {
                let off_k = m_norm;
                let off_p = off_k + active_k.len();
                let y_k = &y[off_k..off_p];
                let y_p = &y[off_p..];

                let raw_mu: Vec<f64> = active_k
                    .iter()
                    .enumerate()
                    .map(|(i, &(_, j))| y_k[i] / (binom[usize::from(j)] * nf))
                    .collect();
                let raw_alpha: Vec<f64> = y_p.to_vec();
                let max_val = raw_mu
                    .iter()
                    .chain(raw_alpha.iter())
                    .copied()
                    .fold(0.0f64, f64::max);
                if max_val <= 0.0 || !max_val.is_finite() {
                    return None;
                }
                for scale in [1024.0f64, 65_536.0, 1_048_576.0, (1u64 << 28) as f64, (1u64 << 36) as f64] {
                    let mut terms: Vec<DualTerm> = Vec::new();
                    for (i, &(v, j)) in active_k.iter().enumerate() {
                        let m = ((raw_mu[i] / max_val) * scale).round();
                        if m >= 1.0 && m <= (MAX_WEIGHT as f64) {
                            terms.push(DualTerm {
                                j,
                                v,
                                mu: m as u128,
                            });
                        }
                    }
                    terms.sort_unstable_by_key(|t| (t.j, t.v));
                    terms.truncate(MAX_DUAL_TERMS);

                    let mut p_terms: Vec<PencilTerm> = Vec::new();
                    for (i, &p_idx) in active_p.iter().enumerate() {
                        let a_val = ((raw_alpha[i] / max_val) * scale).round();
                        if a_val >= 1.0 && a_val <= (MAX_WEIGHT as f64) {
                            p_terms.push(PencilTerm {
                                alpha: a_val as u128,
                                cut: pencils[p_idx].cut.clone(),
                            });
                        }
                    }
                    p_terms.truncate(MAX_PENCILS);
                    if terms.is_empty() && p_terms.is_empty() {
                        continue;
                    }
                    for use_parity in [false, true] {
                        let wit = Box::new(Witness::AnisotropicDual {
                            use_parity,
                            terms: terms.clone(),
                            pencils: p_terms.clone(),
                        });
                        if wit.check_oriented(ot, r).is_ok() {
                            return Some(wit);
                        }
                    }
                }
                return None;
            }
            LpResult::Optimal(x) => {
                // Separate violated 2-slice pencils and violated B_j(v) via FWHT.
                let mut added = 0usize;
                let mut ew = vec![0.0f64; n_masks];
                let mut pr = vec![1.0f64; n_masks];
                for h in 1..n_masks {
                    let off = var_off[h];
                    let mut sum_p = 0.0f64;
                    let mut e = 0.0f64;
                    for w in ranks[h]..r {
                        let pw = x[off + (w - ranks[h])];
                        sum_p += pw;
                        e += (w as f64) * pw;
                    }
                    pr[h] = (1.0 - sum_p).max(0.0);
                    ew[h] = e + (r as f64) * pr[h];
                }

                let mut viol_p: Vec<(f64, usize)> = Vec::new();
                for (idx, p) in pencils.iter().enumerate() {
                    if seen_p.contains(&idx) {
                        continue;
                    }
                    let slack =
                        ew[p.u0 as usize] + ew[p.u1 as usize] + ew[p.u2 as usize] - 2.0 * p.lb as f64;
                    if slack < -1e-6 {
                        viol_p.push((slack, idx));
                    }
                }
                viol_p.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
                for &(_, idx) in viol_p.iter().take(40) {
                    active_p.push(idx);
                    seen_p.insert(idx);
                    added += 1;
                }

                let mut viol_k: Vec<(f64, u32, u16)> = Vec::new();
                let mut arr = vec![0.0f64; n_masks];
                for j in 2..=r {
                    arr.fill(0.0);
                    arr[0] = 1.0;
                    for h in 1..n_masks {
                        let off = var_off[h];
                        let mut val = k_norm[r][j] * pr[h];
                        for w in ranks[h]..r {
                            val += k_norm[w][j] * x[off + (w - ranks[h])];
                        }
                        arr[h] = val;
                    }
                    fwht_f64(&mut arr);
                    for (v, &bv) in arr.iter().enumerate() {
                        let key = (v as u32, j as u16);
                        if seen_k.contains(&key) {
                            continue;
                        }
                        let norm_b = bv / nf;
                        if norm_b < -1e-7 {
                            viol_k.push((norm_b, key.0, key.1));
                        }
                    }
                }
                viol_k.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
                for &(_, v, j) in viol_k.iter().take(40) {
                    active_k.push((v, j));
                    seen_k.insert((v, j));
                    added += 1;
                }
                if added == 0 {
                    return None;
                }
            }
        }
    }
    None
}

fn eligible_axis(dims: [usize; 3], a: usize, r: usize) -> bool {
    (2..=MAX_AXIS_DIM).contains(&dims[a]) && r >= 1 && r <= MAX_CAP
}

fn seek_axis(t: &TensorF2, axis: usize, r: usize, stop: &dyn Fn() -> bool) -> Option<Box<Witness>> {
    let ot = oriented(t, axis);
    let (ranks, max_d) = slice_ranks(&ot, stop)?;
    if max_d > r {
        return None;
    }
    // Stage A (`CutParity`): fast across all axes up to dim 12.
    if max_d < r
        && let Some(w) = seek_cut_parity(&ot, r, &ranks, max_d, stop)
    {
        return Some(w);
    }
    // Stage B (`AnisotropicDual`): cutting-plane ETG-AK for dim <= 6.
    if ot.dims[0] <= MAX_STAGE_B_DIM
        && r <= MAX_STAGE_B_CAP
        && let Some(w) = seek_anisotropic_dual(&ot, r, &ranks, max_d, stop)
    {
        return Some(w);
    }
    None
}

/// Try to exclude `cap` directly on `t`, returning a zero-trust verified step.
pub fn try_exclude(t: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() || cap == 0 || cap > MAX_CAP {
        return None;
    }
    let mut axes = [0usize, 1, 2];
    axes.sort_by_key(|&a| t.dims[a]);
    // Precompute ranks per eligible axis? Call Stage A first on all axes, then Stage B.
    let stop = || b.expired();
    let mut cached: Vec<(usize, TensorF2, Vec<usize>, usize)> = Vec::new();
    for a in axes {
        if stop() {
            return None;
        }
        if !eligible_axis(t.dims, a, cap) {
            continue;
        }
        let ot = oriented(t, a);
        let Some((ranks, max_d)) = slice_ranks(&ot, &stop) else {
            return None;
        };
        if max_d > cap {
            continue;
        }
        if max_d < cap
            && let Some(w) = seek_cut_parity(&ot, cap, &ranks, max_d, &stop)
        {
            let step = Step::AnisotropicKrawtchouk(a as u8, w);
            if sudriter_cert::verify(t, cap, &step).is_ok() {
                return Some(step);
            }
        }
        if ot.dims[0] <= MAX_STAGE_B_DIM && cap <= MAX_STAGE_B_CAP {
            cached.push((a, ot, ranks, max_d));
        }
    }
    for (a, ot, ranks, max_d) in cached {
        if stop() {
            break;
        }
        if let Some(w) = seek_anisotropic_dual(&ot, cap, &ranks, max_d, &stop) {
            let step = Step::AnisotropicKrawtchouk(a as u8, w);
            if sudriter_cert::verify(t, cap, &step).is_ok() {
                return Some(step);
            }
        }
    }
    None
}

/// Upward root probe: increments from `low` (within `low..=high`) while
/// `AnisotropicKrawtchouk` certifies UNSAT, returning the strongest bound found.
pub fn probe_lower(t: &TensorF2, low: usize, high: usize, b: &Budget) -> Option<(usize, Step)> {
    if b.frontier || b.expired() || low > high {
        return None;
    }
    let rem = b.until.saturating_duration_since(Instant::now());
    let slice = (rem / 4).min(MAX_PROBE_WALL);
    if slice.is_zero() {
        return None;
    }
    let mut pb = b.clone();
    pb.until = pb.until.min(Instant::now() + slice);
    let mut best: Option<(usize, Step)> = None;
    let mut cap = low;
    while cap <= high && cap <= MAX_CAP && !pb.expired() {
        if let Some(step) = try_exclude(t, cap, &pb) {
            best = Some((cap + 1, step));
            cap += 1;
        } else {
            break;
        }
    }
    best
}

/// Exact Stage-B-only helper (useful for benchmarks & tests comparing `ETG-AK` vs `WD`/`PD`).
pub fn exclude_anisotropic_only(t: &TensorF2, axis: usize, cap: usize) -> Option<Step> {
    let ot = oriented(t, axis);
    let (ranks, max_d) = slice_ranks(&ot, &|| false)?;
    let w = seek_anisotropic_dual(&ot, cap, &ranks, max_d, &|| false)?;
    let step = Step::AnisotropicKrawtchouk(axis as u8, w);
    sudriter_cert::verify(t, cap, &step).ok()?;
    Some(step)
}

/// Exact Stage-A-only helper (useful for benchmarks & tests comparing `CutParity` vs `WD`).
pub fn exclude_cut_parity_only(t: &TensorF2, axis: usize, cap: usize) -> Option<Step> {
    let ot = oriented(t, axis);
    let (ranks, max_d) = slice_ranks(&ot, &|| false)?;
    let w = seek_cut_parity(&ot, cap, &ranks, max_d, &|| false)?;
    let step = Step::AnisotropicKrawtchouk(axis as u8, w);
    sudriter_cert::verify(t, cap, &step).ok()?;
    Some(step)
}

/// Convenience wrapper for unit tests that checks both stages on one explicit axis.
pub fn exclude_axis(t: &TensorF2, axis: usize, cap: usize) -> Option<Step> {
    let w = seek_axis(t, axis, cap, &|| false)?;
    let step = Step::AnisotropicKrawtchouk(axis as u8, w);
    sudriter_cert::verify(t, cap, &step).ok()?;
    Some(step)
}

impl Rule for AnisotropicKrawtchouk {
    fn id(&self) -> RuleId {
        RuleId::AnisotropicKrawtchouk
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| eligible_axis(s.tensor().dims, a, s.cap())))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return Applicability::Skip;
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let rem = b.until.saturating_duration_since(Instant::now());
        let slice = (rem / 4).min(MAX_ROOT_WALL);
        if slice.is_zero() {
            return Open;
        }
        let mut sb = b;
        sb.until = sb.until.min(Instant::now() + slice);
        if let Some(step) = try_exclude(s.tensor(), s.cap(), &sb) {
            return Excluded(step);
        }
        Open
    }
}
