//! Zero-trust verifier and wire codec for `MovingProducts` (SDT v2 opcode 42).
//!
//! Universal multivariate moving-annihilator rule over `K = F_2(t_1, ..., t_v)`
//! with balanced Hasse jets, conductor quadrics, rectangular/square gluing,
//! residual three-map (`star`) bounds, output transfers, binary polarization,
//! and recursive SDT v2 child delegation on binary-plane restrictions.
//!
//! Reference: `ASTRA_MOVING_GEN_REPORT.md` §§2–8, plus audit hardenings:
//! - In §4 Step 3 (gluing), guard against `w_ord = |ords|` (with `w_ord > 0`)
//!   rather than total probe count `w`.
//! - In §6 (`floor = L`), explicitly require `dim > 0` for every row group.
//! - Every arithmetic step is overflow-checked and fail-closed.
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[42, perm: u8 (0..=5), meta_len: varint, meta_bytes..., child_0, ..., child_{k-1}]`
//! where each `child_i` is a standard recursive SDT v2 `Step` verified on the
//! exact canonical binary-plane restriction `P_G` at cap `l_g - 1`.
use crate::{
    Step, TensorF2, insert, ones,
    output_transfer::{perm_from_index, perm_index},
    rank,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_BYTES: usize = 131_072;
pub const MAX_CHILDREN: usize = 64;
pub const MAX_DIM: usize = 32;
pub const MIN_LIST: usize = 2;
pub const MAX_LIST: usize = 28;
pub const MIN_VARS: usize = 1;
pub const MAX_VARS: usize = 6;
pub const MIN_MONOS: usize = 2;
pub const MAX_MONOS: usize = 14;
pub const MAX_EXP: u8 = 8;
pub const MAX_TRANSFERS: usize = 8;
pub const MAX_FREE_B: usize = 12;
pub const MAX_CHILD_MONOS: usize = 7;
pub const MAX_CHILD_CAP: usize = 65_535;
const WIRE_SCHEMA: u8 = 1;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlaneBinding {
    pub l_g: u16,
    pub child_idx: u16,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ChildSpec {
    /// Single child `Step` shared across every binary `j`-plane after checking
    /// literal canonical equality of all restricted tensors.
    Shared { codim: u8, l_g: u16 },
    /// Explicit per-plane `(l_g, child_idx)` bindings in canonical RREF order.
    /// Planes sharing a `child_idx` must have identical canonical tensors and
    /// identical `l_g`, and every child proof must be referenced.
    Explicit {
        codim: u8,
        num_children: u16,
        bindings: Vec<PlaneBinding>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub v: u8,
    pub powers: Vec<Vec<u8>>,
    pub a_polys: Vec<Vec<u32>>,
    pub b_polys: Vec<Vec<u32>>,
    pub probes: Vec<u8>,
    pub transfers: Vec<Vec<u32>>,
    pub child: Option<ChildSpec>,
    pub children: Vec<Step>,
}

/// Decoded metadata header prior to reading `num_children` child `Step`s.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessMeta {
    pub perm: [u8; 3],
    pub v: u8,
    pub powers: Vec<Vec<u8>>,
    pub a_polys: Vec<Vec<u32>>,
    pub b_polys: Vec<Vec<u32>>,
    pub probes: Vec<u8>,
    pub transfers: Vec<Vec<u32>>,
    pub child: Option<ChildSpec>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Stats {
    pub n: usize,
    pub m: usize,
    pub b: usize,
    pub d: usize,
    pub g_rank: usize,
    pub row_rank: usize,
    pub ordinary: usize,
    pub w: usize,
    pub w_ord: usize,
    pub full: bool,
    pub nu: usize,
    pub iso: bool,
    pub width: usize,
    pub binary: bool,
    pub floor: usize,
    pub child_count: usize,
    pub loss: usize,
    pub points: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChartData {
    pub stats: Stats,
    pub mats: Vec<Vec<Vec<u32>>>,
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let idx = perm_index(perm)?;
    let _ = perm_from_index(idx)?;
    Ok(perm.map(usize::from))
}

#[inline]
fn within_bits(val: u32, dim: usize) -> bool {
    dim <= MAX_DIM && u64::from(val) < (1u64 << dim)
}

#[inline]
fn full_rank_u32(vecs: &[u32]) -> bool {
    let mut piv = [0u32; 32];
    for &(mut x) in vecs {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if piv[i] == 0 {
                piv[i] = x;
                break;
            }
            x ^= piv[i];
        }
        if x == 0 {
            return false;
        }
    }
    true
}

/// Exact `F_2` rank of bit-packed rows where each row has `nwords` `u32` words.
fn f2_rank_words(rows: &mut [Vec<u32>], nwords: usize) -> usize {
    let mut r = 0usize;
    let nrows = rows.len();
    for word in 0..nwords {
        for bit in 0..32u32 {
            let mask = 1u32 << bit;
            let Some(rel) = rows[r..].iter().position(|row| (row[word] & mask) != 0) else {
                continue;
            };
            rows.swap(r, r + rel);
            let (head, tail) = rows.split_at_mut(r + 1);
            let pivot = &head[r];
            for other in tail {
                if (other[word] & mask) != 0 {
                    for (dst, &src) in other[word..nwords].iter_mut().zip(&pivot[word..nwords]) {
                        *dst ^= src;
                    }
                }
            }
            r += 1;
            if r == nrows {
                return r;
            }
        }
    }
    r
}

/// Exact `F_2` rank of sparse rows indexed by `(slot, bit)` where each value fits in `u32`.
fn f2_rank_sparse(rows: &mut [BTreeMap<usize, u32>]) -> usize {
    let mut piv: BTreeMap<(usize, u32), BTreeMap<usize, u32>> = BTreeMap::new();
    let mut r = 0usize;
    for row in rows {
        row.retain(|_, v| *v != 0);
        loop {
            let Some((&slot, &val)) = row.iter().next() else {
                break;
            };
            let bit = val.trailing_zeros();
            let key = (slot, bit);
            if let Some(p) = piv.get(&key) {
                for (&ps, &pv) in p {
                    let entry = row.entry(ps).or_insert(0);
                    *entry ^= pv;
                    if *entry == 0 {
                        row.remove(&ps);
                    }
                }
            } else {
                piv.insert(key, std::mem::take(row));
                r += 1;
                break;
            }
        }
    }
    r
}

#[inline]
fn contract_left_row(bits: &[u32], b: usize, u: u32, out: &mut [u32]) {
    out.fill(0);
    for i in ones(u) {
        let src = &bits[i * b..(i + 1) * b];
        for (dst, &s) in out.iter_mut().zip(src) {
            *dst ^= s;
        }
    }
}

#[inline]
fn apply_row(row: &[u32], v: u32) -> u32 {
    let mut acc = 0u32;
    for j in ones(v) {
        acc ^= row[j];
    }
    acc
}

/// Lucas theorem in characteristic 2: `binom(e_d, eta_d) == 1 (mod 2)` iff `(e_d & eta_d) == eta_d`.
#[inline]
fn lucas_dominates(e: &[u8], eta: &[u8]) -> bool {
    e.iter().zip(eta).all(|(&a, &b)| (a & b) == b)
}

/// Count binary `k`-dimensional subspaces of `F_2^n` (Gaussian binomial `[n choose k]_2`).
pub fn subspace_count(n: usize, k: usize) -> Result<usize> {
    ensure!(k <= n && n <= 32, "subspace count parameters out of range");
    let k = k.min(n - k);
    let mut num = 1u128;
    let mut den = 1u128;
    for i in 0..k {
        let nf = (1u128 << (n - i)) - 1;
        let df = (1u128 << (k - i)) - 1;
        num = num.checked_mul(nf).context("gaussian binomial overflow")?;
        den = den.checked_mul(df).context("gaussian binomial overflow")?;
    }
    let val = num / den;
    usize::try_from(val).context("subspace count exceeds usize")
}

/// Enumerate all binary `k`-dimensional subspaces of `F_2^n` in canonical RREF order
/// (matching `linear.py:spaces(n, k)`).
pub fn rref_subspaces(n: usize, k: usize) -> Result<Vec<Vec<u32>>> {
    ensure!(k <= n && n <= 16, "rref subspace parameters out of range");
    let total = subspace_count(n, k)?;
    ensure!(total <= 4_096, "too many binary subspaces: {total}");
    let mut out = Vec::with_capacity(total);
    let mut piv = Vec::with_capacity(k);

    fn rec(
        n: usize,
        k: usize,
        start: usize,
        piv: &mut Vec<usize>,
        out: &mut Vec<Vec<u32>>,
    ) {
        if piv.len() == k {
            let mut free_slots: Vec<(usize, usize)> = Vec::new();
            for (i, &p) in piv.iter().enumerate() {
                for r in (p + 1)..n {
                    if !piv.contains(&r) {
                        free_slots.push((i, r));
                    }
                }
            }
            let nfree = free_slots.len();
            let count = 1usize << nfree;
            let base: Vec<u32> = piv.iter().map(|&p| 1u32 << p).collect();
            for mask in 0..count {
                let mut rows = base.clone();
                for a in ones(mask as u32) {
                    let (i, r) = free_slots[a];
                    rows[i] |= 1u32 << r;
                }
                out.push(rows);
            }
            return;
        }
        let rem = k - piv.len();
        for p in start..=(n - rem) {
            piv.push(p);
            rec(n, k, p + 1, piv, out);
            piv.pop();
        }
    }

    rec(n, k, 0, &mut piv, &mut out);
    debug_assert_eq!(out.len(), total);
    Ok(out)
}

/// First independent column indices of an `m_rows x b` matrix of `u32` entries (`c <= 32`).
fn basis_col_ids(rows: &[Vec<u32>], b: usize) -> Vec<usize> {
    let m_rows = rows.len();
    let mut piv: BTreeMap<(usize, u32), Vec<u32>> = BTreeMap::new();
    let mut keep = Vec::new();
    for j in 0..b {
        let mut col: Vec<u32> = (0..m_rows).map(|i| rows[i][j]).collect();
        let mut lead = 0usize;
        let mut indep = false;
        while lead < m_rows {
            if col[lead] == 0 {
                lead += 1;
                continue;
            }
            let bit = 31 - col[lead].leading_zeros();
            let key = (lead, bit);
            if let Some(p) = piv.get(&key) {
                for r in lead..m_rows {
                    col[r] ^= p[r];
                }
            } else {
                piv.insert(key, col);
                indep = true;
                break;
            }
        }
        if indep {
            keep.push(j);
        }
    }
    keep
}

/// Map output vectors into their first independent basis (highest set bit pivot,
/// matching `linear.py:compact`).
fn compact_outputs(vecs: impl Iterator<Item = u32>) -> (Vec<u32>, usize) {
    let mut piv: [(u32, u32); 32] = [(0, 0); 32];
    let mut dim = 0usize;
    let mut out = Vec::new();
    for mut x in vecs {
        let mut tag = 0u32;
        while x != 0 {
            let bit = (31 - x.leading_zeros()) as usize;
            let (pv, pc) = piv[bit];
            if pv == 0 {
                let u = 1u32 << dim;
                dim += 1;
                piv[bit] = (x, u ^ tag);
                tag = u;
                break;
            }
            x ^= pv;
            tag ^= pc;
        }
        out.push(tag);
    }
    (out, dim)
}

/// Build the canonical restriction tensor `P_G` for annihilator basis `ann_rows`
/// (size `n - j`), matching `chart.py:children` and `linear.py:canon`.
pub fn canonical_restriction(mats: &[Vec<Vec<u32>>], ann_rows: &[u32]) -> Result<TensorF2> {
    ensure!(!mats.is_empty() && !mats[0].is_empty(), "empty chart matrices");
    let num_monos = mats.len();
    let b = mats[0][0].len();
    let m_rows = ann_rows
        .len()
        .checked_mul(num_monos)
        .context("restriction row count overflow")?;
    ensure!(
        (1..=MAX_DIM).contains(&m_rows) && b > 0,
        "restriction row count {m_rows} out of bounds 1..={MAX_DIM}"
    );
    let mut mat = Vec::with_capacity(m_rows);
    for &v in ann_rows {
        for layer in mats {
            let mut row = vec![0u32; b];
            for i in ones(v) {
                for (dst, &src) in row.iter_mut().zip(&layer[i]) {
                    *dst ^= src;
                }
            }
            mat.push(row);
        }
    }
    let mut rank_copy = mat.clone();
    ensure!(
        f2_rank_words(&mut rank_copy, b) == m_rows,
        "moving products restriction rows not independent"
    );
    let keep = basis_col_ids(&mat, b);
    ensure!(
        !keep.is_empty() && keep.len() <= MAX_DIM,
        "restriction column count {} out of bounds",
        keep.len()
    );
    let (bits, c_out) = compact_outputs(
        mat.iter()
            .flat_map(|row| keep.iter().map(move |&j| row[j])),
    );
    ensure!(
        (1..=MAX_DIM).contains(&c_out),
        "restriction output dimension {c_out} out of bounds"
    );
    let tensor = TensorF2 {
        dims: [m_rows, keep.len(), c_out],
        bits,
    };
    tensor.validate()?;
    Ok(tensor)
}

fn tuples_of(layer: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n = layer.len();
    let b = layer[0].len();
    (0..b)
        .map(|j| (0..n).map(|i| layer[i][j]).collect())
        .collect()
}

fn flat_rank(layer: &[Vec<u32>]) -> usize {
    let mut piv = [0u32; 32];
    for row in layer {
        for &val in row {
            insert(&mut piv, val);
        }
    }
    piv.into_iter().filter(|&x| x != 0).count()
}

/// Validate the polynomial chart, balanced Hasse jets, freeness, transfers,
/// and row-group floor condition directly from `t` and `w`.
pub fn parse_chart(t: &TensorF2, w: &Witness) -> Result<ChartData> {
    t.validate()?;
    let perm = check_perm(w.perm)?;
    let r = t.permute(perm);
    let [a, b, c] = r.dims;
    ensure!(
        (MIN_LIST..=MAX_DIM).contains(&a)
            && (MIN_LIST..=MAX_DIM).contains(&b)
            && (MIN_LIST..=MAX_DIM).contains(&c),
        "moving products oriented shape {a}x{b}x{c} out of bounds"
    );
    let v = usize::from(w.v);
    ensure!(
        (MIN_VARS..=MAX_VARS).contains(&v),
        "moving products variable count {v} out of range {MIN_VARS}..={MAX_VARS}"
    );
    let num_monos = w.powers.len();
    ensure!(
        (MIN_MONOS..=MAX_MONOS).contains(&num_monos),
        "moving products monomial count {num_monos} out of range {MIN_MONOS}..={MAX_MONOS}"
    );
    let mut seen_powers = BTreeSet::new();
    for (idx, exp) in w.powers.iter().enumerate() {
        ensure!(exp.len() == v, "moving products monomial arity mismatch");
        ensure!(
            exp.iter().all(|&e| e <= MAX_EXP),
            "moving products exponent exceeds {MAX_EXP}"
        );
        if idx == 0 {
            ensure!(
                exp.iter().all(|&e| e == 0),
                "moving products first monomial must be zero"
            );
        }
        ensure!(
            seen_powers.insert(exp.clone()),
            "moving products duplicate monomial"
        );
    }

    let validate_polys = |polys: &[Vec<u32>], axis_dim: usize, label: &str| -> Result<()> {
        let count = polys.len();
        ensure!(
            (MIN_LIST..=MAX_LIST.min(axis_dim)).contains(&count),
            "moving products {label} length {count} out of bounds"
        );
        for poly in polys {
            ensure!(
                poly.len() == num_monos,
                "moving products {label} monomial length mismatch"
            );
            ensure!(
                poly.iter().all(|&x| within_bits(x, axis_dim)),
                "moving products {label} coefficient out of axis range"
            );
        }
        ensure!(
            rank(polys.iter().map(|row| row[0])) == count,
            "moving products {label} constant term not full rank"
        );
        Ok(())
    };
    validate_polys(&w.a_polys, a, "left")?;
    validate_polys(&w.b_polys, b, "right")?;
    let n = w.a_polys.len();
    let m = w.b_polys.len();

    let num_probes = w.probes.len();
    ensure!(
        num_probes >= 1 && num_probes < num_monos,
        "moving products probe count {num_probes} out of range 1..{}",
        num_monos
    );
    let mut seen_probes = BTreeSet::new();
    let mut ords = Vec::new();
    for (j, &pidx) in w.probes.iter().enumerate() {
        let pi = usize::from(pidx);
        ensure!(
            pi >= 1 && pi < num_monos && seen_probes.insert(pi),
            "moving products invalid or duplicate probe index {pi}"
        );
        let deg: usize = w.powers[pi].iter().map(|&e| usize::from(e)).sum();
        if deg == 1 {
            ords.push(j);
        }
    }

    let nu = w.transfers.len();
    ensure!(
        nu <= MAX_TRANSFERS,
        "moving products transfer count {nu} exceeds {MAX_TRANSFERS}"
    );
    for fam in &w.transfers {
        ensure!(fam.len() == n, "moving products transfer length mismatch");
        ensure!(
            fam.iter().all(|&x| within_bits(x, a)),
            "moving products transfer mask out of axis range"
        );
    }
    if nu == 0 {
        ensure!(
            w.child.is_none() && w.children.is_empty(),
            "moving products child requires transfers"
        );
    }

    // mats[l][i][j_b] = T(a_{i,l}, e_{j_b}).
    let mut mats = vec![vec![vec![0u32; b]; n]; num_monos];
    for i in 0..n {
        for l in 0..num_monos {
            contract_left_row(&r.bits, b, w.a_polys[i][l], &mut mats[l][i]);
        }
    }

    // Exponent sums and Lucas Hasse activity.
    let mut mono_id: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
    let mut plus = vec![vec![0usize; num_monos]; num_monos];
    let mut sum_buf = vec![0u8; v];
    for ri in 0..num_monos {
        for li in 0..num_monos {
            for d_idx in 0..v {
                sum_buf[d_idx] = w.powers[ri][d_idx] + w.powers[li][d_idx];
            }
            let next_id = mono_id.len();
            let id = *mono_id.entry(sum_buf.clone()).or_insert(next_id);
            plus[ri][li] = id;
        }
    }
    let num_sum_monos = mono_id.len();
    let act: Vec<Vec<bool>> = w
        .probes
        .iter()
        .map(|&pi| {
            let eta = &w.powers[usize::from(pi)];
            w.powers.iter().map(|e| lucas_dominates(e, eta)).collect()
        })
        .collect();

    let need_col_rank = num_probes < num_monos - 1;
    let mut col_rows: Vec<BTreeMap<usize, u32>> = if need_col_rank {
        vec![BTreeMap::new(); m]
    } else {
        Vec::new()
    };
    let mut init = vec![vec![0u32; n * m]; num_probes];
    let mut eq = vec![vec![0u32; num_sum_monos]; 1 + num_probes];

    for i in 0..n {
        for (colnum, bpoly) in w.b_polys.iter().enumerate() {
            for row in &mut eq {
                row.fill(0);
            }
            for ri in 0..num_monos {
                if w.a_polys[i][ri] == 0 {
                    continue;
                }
                let mat_row = &mats[ri][i];
                for (li, &y) in bpoly.iter().enumerate() {
                    if y == 0 {
                        continue;
                    }
                    let val = apply_row(mat_row, y);
                    if val == 0 {
                        continue;
                    }
                    let e_id = plus[ri][li];
                    eq[0][e_id] ^= val;
                    for (j, active) in act.iter().enumerate() {
                        if need_col_rank && active[ri] {
                            let slot = (i * num_probes + j) * num_sum_monos + e_id;
                            let entry = col_rows[colnum].entry(slot).or_insert(0);
                            *entry ^= val;
                            if *entry == 0 {
                                col_rows[colnum].remove(&slot);
                            }
                        }
                        if active[ri] != active[li] {
                            eq[j + 1][e_id] ^= val;
                        }
                    }
                }
            }
            for (ei, row) in eq.iter().enumerate() {
                if row.iter().any(|&val| val != 0) {
                    if ei == 0 {
                        bail!("moving products nonzero contraction at ({i}, {colnum})");
                    }
                    bail!("moving products unbalanced Hasse jet {ei} at ({i}, {colnum})");
                }
            }
            for (j, &pidx) in w.probes.iter().enumerate() {
                init[j][i * m + colnum] = apply_row(&mats[usize::from(pidx)][i], bpoly[0]);
            }
        }
    }

    let stacked_rank = |ids: &[usize]| -> usize {
        if ids.is_empty() {
            return 0;
        }
        let mut rows: Vec<Vec<u32>> = (0..(n * m))
            .map(|idx| ids.iter().map(|&j| init[j][idx]).collect())
            .collect();
        f2_rank_words(&mut rows, ids.len())
    };
    let all_ids: Vec<usize> = (0..num_probes).collect();
    let g_rank = stacked_rank(&all_ids);
    let ordinary = stacked_rank(&ords);
    let full = ordinary == n * m;
    let row_rank = if need_col_rank {
        f2_rank_sparse(&mut col_rows)
    } else {
        m
    };
    let d = r.support(2).len();

    let c0 = tuples_of(&mats[0]);
    let mut c0_copy = c0.clone();
    let t_dim = f2_rank_words(&mut c0_copy, n);
    let mut allc = Vec::with_capacity(num_monos * b);
    let layer_tuples: Vec<Vec<Vec<u32>>> = mats.iter().map(|layer| tuples_of(layer)).collect();
    for lt in &layer_tuples {
        allc.extend(lt.iter().cloned());
    }
    let allc_dim = f2_rank_words(&mut allc, n);
    let flat_c0 = flat_rank(&mats[0]);

    if !full {
        // Sufficient condition 1: constant common range with n*t independent entries
        // and trivial common binary kernel of all coefficient maps.
        let mut common_b_rows: Vec<Vec<u32>> = (0..b)
            .map(|j| {
                let mut row = Vec::with_capacity(num_monos * n);
                for lt in &layer_tuples {
                    row.extend_from_slice(&lt[j]);
                }
                row
            })
            .collect();
        let uniform = t_dim > 0
            && allc_dim == t_dim
            && flat_c0 == n * t_dim
            && f2_rank_words(&mut common_b_rows, num_monos * n) == b;
        if !uniform {
            // Sufficient condition 2: exhaustive binary freeness at t = 0 or the
            // lexicographically leading monomial.
            ensure!(
                b <= MAX_FREE_B,
                "moving products binary freeness check requires b <= {MAX_FREE_B} (got {b})"
            );
            let max_l = w
                .powers
                .iter()
                .enumerate()
                .max_by(|a, b| a.1.cmp(b.1))
                .map(|(idx, _)| idx)
                .unwrap_or(0);
            let mut tbl0 = vec![vec![0u32; n]; b];
            let mut tblm = vec![vec![0u32; n]; b];
            for j in 0..b {
                for i in 0..n {
                    tbl0[j][i] = mats[0][i][j];
                    tblm[j][i] = mats[max_l][i][j];
                }
            }
            let mut cur0 = vec![0u32; n];
            let mut curm = vec![0u32; n];
            let mut prev = 0u32;
            let total = 1u32 << b;
            for step in 1..total {
                let gray = step ^ (step >> 1);
                let bit = (gray ^ prev).trailing_zeros() as usize;
                prev = gray;
                for i in 0..n {
                    cur0[i] ^= tbl0[bit][i];
                    curm[i] ^= tblm[bit][i];
                }
                ensure!(
                    full_rank_u32(&cur0) || full_rank_u32(&curm),
                    "moving products binary freeness check failed"
                );
            }
        }
    }

    let mut iso = false;
    let mut width = 0usize;
    let mut binary = false;
    if nu > 0 {
        ensure!(d == c, "moving products transfers require d == c");
        ensure!(
            allc_dim == t_dim,
            "moving products transfers require constant range"
        );
        ensure!(
            b >= m && t_dim == b - m,
            "moving products transfers require t == b - m"
        );
        ensure!(
            flat_c0 == d,
            "moving products transfers require flat(c0) == d"
        );
        ensure!(
            rank(w.a_polys.iter().flat_map(|row| row.iter().copied())) == a,
            "moving products transfers require left coefficients to span A"
        );

        let mut blocks = Vec::with_capacity(1 + nu);
        blocks.push(mats[0].clone());
        for fam in &w.transfers {
            let mut mat = vec![vec![0u32; b]; n];
            for i in 0..n {
                contract_left_row(&r.bits, b, fam[i], &mut mat[i]);
            }
            let mut check_range = c0.clone();
            check_range.extend(tuples_of(&mat));
            ensure!(
                f2_rank_words(&mut check_range, n) == t_dim,
                "moving products transfer exits common range"
            );
            blocks.push(mat);
        }
        let nblocks = blocks.len();
        let expected_joint = d
            .checked_mul(nblocks)
            .context("moving products joint rank overflow")?;
        let mut concat_rows = Vec::with_capacity(n * b);
        for i in 0..n {
            for j in 0..b {
                let mut row = Vec::with_capacity(nblocks);
                for blk in &blocks {
                    row.push(blk[i][j]);
                }
                concat_rows.push(row);
            }
        }
        ensure!(
            f2_rank_words(&mut concat_rows, nblocks) == expected_joint,
            "moving products transfers not jointly injective"
        );
        iso = d == n.saturating_mul(t_dim) && b == nblocks.saturating_mul(t_dim);
        width = t_dim;
        binary = full
            && num_monos == 2
            && v == 1
            && w.powers[0].as_slice() == [0]
            && w.powers[1].as_slice() == [1]
            && nu == 1
            && w.transfers[0].len() == n
            && w.transfers[0]
                .iter()
                .zip(&w.a_polys)
                .all(|(&q, poly)| q == poly[1])
            && t_dim == m
            && d == n.saturating_mul(m);
    }

    let mut floor = 0usize;
    if let Some(ch) = &w.child {
        ensure!(nu > 0, "moving products child requires transfers");
        let codim = match ch {
            ChildSpec::Shared { codim, .. } | ChildSpec::Explicit { codim, .. } => usize::from(*codim),
        };
        ensure!(
            (1..=2).contains(&codim) && codim < n && n <= 7 && (n <= 6 || codim == 1),
            "moving products child codimension/n out of bounds"
        );
        ensure!(
            num_monos <= MAX_CHILD_MONOS,
            "moving products child requires monomial count <= {MAX_CHILD_MONOS}"
        );
        // Hardening (§6 / #153): require explicit dim > 0 for every row group,
        // and verify every nonzero binary combination achieves that full image rank.
        for i in 0..n {
            let mut all_slices = Vec::with_capacity(num_monos * b);
            for layer in &mats {
                all_slices.extend_from_slice(&layer[i]);
            }
            let dim = rank(all_slices);
            ensure!(dim > 0, "moving products empty row group {i}");
            let mut comb = vec![0u32; b];
            let total = 1u32 << num_monos;
            for mask in 1..total {
                comb.fill(0);
                for l in ones(mask) {
                    for (dst, &src) in comb.iter_mut().zip(&mats[l][i]) {
                        *dst ^= src;
                    }
                }
                ensure!(
                    rank(comb.iter().copied()) == dim,
                    "moving products row group {i} rank drop at mask {mask}"
                );
            }
        }
        floor = num_monos;
    }

    Ok(ChartData {
        stats: Stats {
            n,
            m,
            b,
            d,
            g_rank,
            row_rank,
            ordinary,
            w: num_probes,
            w_ord: ords.len(),
            full,
            nu,
            iso,
            width,
            binary,
            floor,
            child_count: 0,
            loss: 0,
            points: None,
        },
        mats,
    })
}

fn star(m: usize, q: usize, p: usize, rho: usize, z: usize) -> Result<bool> {
    let two_rho = rho.checked_mul(2).context("star 2*rho overflow")?;
    if p < two_rho {
        return Ok(false);
    }
    let qr = q.checked_sub(rho).context("star q-rho underflow")?;
    let t_lo = qr.div_ceil(2);
    let t_hi = rho.min(p - two_rho);
    let z_cap = z.min(3);
    for t in t_lo..=t_hi {
        let b0 = rho.checked_sub(t).context("star b0 underflow")?;
        if b0 < z_cap {
            continue;
        }
        let two_t = t.checked_mul(2).context("star 2*t overflow")?;
        let loss = two_t.checked_sub(qr).context("star loss underflow")?;
        let rem = m
            .checked_sub(z)
            .and_then(|v| v.checked_sub(rho))
            .context("star m-z-rho underflow")?;
        let rhs = two_rho
            .checked_add(t)
            .and_then(|v| v.checked_add(rem.div_ceil(2)))
            .context("star p bound overflow")?;
        if p < rhs {
            continue;
        }
        if z > 0 {
            let req = if z == 1 { 3usize } else { 5usize };
            let lhs = m
                .checked_add(loss.checked_mul(2).context("star 2*loss overflow")?)
                .context("star lhs overflow")?;
            let min_rhs = z
                .checked_add(t)
                .and_then(|v| v.checked_add(req))
                .context("star min_rhs overflow")?;
            if lhs < min_rhs {
                continue;
            }
            if loss == 0 {
                let common = 3usize.max(
                    9usize
                        .checked_add(z)
                        .context("star 9+z overflow")?
                        .saturating_sub(m),
                );
                let q_lim = q
                    .checked_add(common.checked_mul(2).context("star 2*common overflow")?)
                    .context("star q+2*common overflow")?;
                let three_rho = rho.checked_mul(3).context("star 3*rho overflow")?;
                if common > rho || q_lim > three_rho {
                    continue;
                }
            }
        }
        return Ok(true);
    }
    Ok(false)
}

/// Evaluate the universal integer relaxation and all geometric, transfer,
/// restriction, width, and binary polarization obstructions at `cap`.
/// Returns `Ok(true)` iff `tensorRank_2(T) > cap` is proved (`UNSAT`).
pub fn decide(s: &Stats, cap: usize) -> Result<bool> {
    let n = s.n;
    let m = s.m;
    let d = s.d;
    let w = s.w;
    let g = s.g_rank;
    ensure!(
        (MIN_LIST..=MAX_LIST).contains(&n) && (MIN_LIST..=MAX_LIST).contains(&m),
        "moving products stats n/m out of range"
    );
    ensure!(w >= 1, "moving products stats w must be positive");
    let nm = n.checked_mul(m).context("moving products n*m overflow")?;
    ensure!(
        s.ordinary <= nm,
        "moving products ordinary rank exceeds n*m"
    );
    let defect = nm - s.ordinary;
    let k = n - 1;
    let base = d.checked_add(m).context("moving products d+m overflow")?;
    if cap < base {
        return Ok(true);
    }
    let h = cap - base;
    let km = k.checked_mul(m).context("moving products k*m overflow")?;
    let kh = k.checked_mul(h).context("moving products k*h overflow")?;
    let k_choose_2_m = k
        .checked_mul(k - 1)
        .context("moving products k*(k-1) overflow")?
        / 2;
    let p_cap2 = k_choose_2_m
        .checked_mul(m)
        .context("moving products C(k,2)*m overflow")?;
    let c_n = n
        .checked_mul(n + 1)
        .context("moving products n*(n+1) overflow")?
        / 2;
    let extra = if s.b >= m {
        n.checked_mul(s.b - m)
            .context("moving products extra overflow")?
    } else {
        return Ok(false);
    };
    let q_hi = km.min(h);
    let rho_lo = k.min(m);

    for q in k..=q_hi {
        let g_excess = g.saturating_sub(s.row_rank).saturating_sub(q);
        let g_cost = g_excess.div_ceil(w);
        if kh < g_cost {
            continue;
        }
        let p_cap1 = k.checked_mul(q).context("moving products k*q overflow")?;
        let p_hi = p_cap1.min(p_cap2).min(kh - g_cost);
        let rho_hi = m.min(q);
        for rho in rho_lo..=rho_hi {
            if k == 1 && rho != q {
                continue;
            }
            let p_lo = if k >= 2 {
                let t1 = (k - 1)
                    .checked_mul(rho)
                    .context("moving products (k-1)*rho overflow")?;
                let t2 = (k - 2)
                    .checked_mul(q - rho)
                    .context("moving products (k-2)*(q-rho) overflow")?
                    .div_ceil(2);
                t1.checked_add(t2).context("moving products p_lo overflow")?
            } else {
                0
            };
            if p_lo > p_hi {
                continue;
            }
            for p in p_lo..=p_hi {
                if k == 2 {
                    let two_q = q.checked_mul(2).context("moving products 2*q overflow")?;
                    if p > m.min(two_q) {
                        continue;
                    }
                    let two_p = p.checked_mul(2).context("moving products 2*p overflow")?;
                    let rhs = q
                        .checked_add(2usize.min(m - p))
                        .context("moving products k=2 rhs overflow")?;
                    if two_p < rhs {
                        continue;
                    }
                }

                // §4 Rectangular gluing and square completion.
                // Hardening (#153): guard Step 3 by `w_ord > 0` and `m - 1 - defect > w_ord`.
                if n >= 3 && m >= n && rho == k {
                    if m > n && q != k {
                        continue;
                    }
                    let ord_thresh = 1usize
                        .checked_add(defect)
                        .and_then(|v| v.checked_add(s.w_ord))
                        .context("moving products gluing threshold overflow")?;
                    if s.w_ord > 0 && m > ord_thresh {
                        let two_def = defect
                            .checked_mul(2)
                            .context("moving products 2*defect overflow")?;
                        let rect_rhs = (n - 1)
                            .checked_mul(n - 2)
                            .context("moving products (n-1)*(n-2) overflow")?;
                        if m > n && two_def < rect_rhs {
                            continue;
                        }
                        let mq_def = m
                            .checked_add(q)
                            .and_then(|v| v.checked_add(defect))
                            .context("moving products m+q+defect overflow")?;
                        if m == n && mq_def < c_n {
                            continue;
                        }
                    }
                }

                let (z_lo, z_hi) = if k == 1 {
                    let z = m - rho;
                    (z, z)
                } else if k == 2 {
                    let z = m - p;
                    (z, z)
                } else {
                    let slack = p - p_lo;
                    let drop = (k - 1)
                        .checked_mul(slack)
                        .context("moving products (k-1)*slack overflow")?;
                    let hi = m - rho;
                    (hi.saturating_sub(drop), hi)
                };

                for z in z_lo..=z_hi {
                    if s.full {
                        if z > 0 {
                            let quad_lhs = c_n
                                .checked_add(z - 1)
                                .context("moving products quadric lhs overflow")?;
                            let mq = m.checked_add(q).context("moving products m+q overflow")?;
                            let need_u = if z == 1 { k } else { 2 * k - 1 };
                            if quad_lhs > mq || m - z < need_u {
                                continue;
                            }
                        }
                        if k == 2 && z >= 4 {
                            let two_p = p.checked_mul(2).context("moving products 2*p overflow")?;
                            let q3 = q.checked_add(3).context("moving products q+3 overflow")?;
                            if two_p < q3 {
                                continue;
                            }
                        }
                        if k == 3 && !star(m, q, p, rho, z)? {
                            continue;
                        }
                    }
                    if s.nu > 0 {
                        let f = d
                            .checked_add(p)
                            .context("moving products d+p overflow")?
                            .saturating_sub(kh);
                        let mq_extra = m
                            .checked_add(q)
                            .and_then(|v| v.checked_add(extra))
                            .context("moving products m+q+extra overflow")?;
                        if mq_extra < d {
                            continue;
                        }
                        let e = d.min((mq_extra - d) / s.nu);
                        if f > e {
                            continue;
                        }
                        if f > 0 && s.loss > 0 {
                            let fl = f
                                .checked_add(s.loss)
                                .context("moving products f+loss overflow")?;
                            if fl > e {
                                continue;
                            }
                        }
                        if f == e && s.points.is_some_and(|pts| pts < f) {
                            continue;
                        }
                        if s.full && z > 0 && s.iso {
                            let eff_f = if f > 0 {
                                f.checked_add(s.loss)
                                    .context("moving products eff_f overflow")?
                            } else {
                                0
                            };
                            let w_plus_1 = s
                                .width
                                .checked_add(1)
                                .context("moving products width+1 overflow")?;
                            let need_uz = if z == 1 { k } else { 2 * k - 1 };
                            let cond_z = (z as i128) > (s.nu as i128) * (s.width as i128 - 2);
                            let uz_lhs = z
                                .checked_add(need_uz)
                                .context("moving products z+need_uz overflow")?;
                            let uz_rhs = s
                                .nu
                                .checked_mul(s.width.saturating_sub(1))
                                .context("moving products nu*(width-1) overflow")?;
                            if eff_f > w_plus_1 && cond_z && uz_lhs > uz_rhs {
                                continue;
                            }
                        }
                        if s.binary && n == 3 && z > 0 {
                            let mq = m.checked_add(q).context("moving products m+q overflow")?;
                            let six_z = z.checked_mul(6).context("moving products 6*z overflow")?;
                            if f == mq && f < six_z {
                                continue;
                            }
                        }
                    }
                    // Surviving (q, rho, p, z) -> OPEN.
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// First OPEN cap starting from `stats.d` (no child restrictions applied).
pub fn lower_bound_from_stats(stats: &Stats) -> Result<usize> {
    let max_cap = stats
        .d
        .checked_add(stats.g_rank)
        .and_then(|v| v.checked_add(stats.n.checked_mul(stats.m)?))
        .and_then(|v| v.checked_add(stats.n.max(stats.m).checked_mul(2)?))
        .and_then(|v| v.checked_add(64))
        .context("moving products cap search limit overflow")?;
    for cap in stats.d..=max_cap {
        if !decide(stats, cap)? {
            return Ok(cap);
        }
    }
    bail!("moving products no open cap within limit")
}

/// Full zero-trust verification of a `MovingProducts` witness at `cap`,
/// recursively verifying every SDT v2 child proof via `check_child`.
pub fn verify(
    t: &TensorF2,
    cap: usize,
    w: &Witness,
    depth: usize,
    check_child: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    ensure!(depth <= crate::MAX_DEPTH, "moving products proof depth");
    let mut data = parse_chart(t, w)?;
    if let Some(ch) = &w.child {
        let nu = data.stats.nu;
        let floor = data.stats.floor;
        let d = data.stats.d;
        let n = data.stats.n;
        let iso = data.stats.iso;
        match ch {
            ChildSpec::Shared { codim, l_g } => {
                ensure!(
                    w.children.len() == 1,
                    "moving products shared child expects exactly 1 proof"
                );
                let l_g_u = usize::from(*l_g);
                ensure!(l_g_u >= 1, "moving products child lower bound must be positive");
                let planes = rref_subspaces(n, n - usize::from(*codim))?;
                ensure!(!planes.is_empty(), "moving products no binary planes");
                let mut sample: Option<TensorF2> = None;
                for ann in &planes {
                    let restricted = canonical_restriction(&data.mats, ann)?;
                    if let Some(first) = &sample {
                        ensure!(
                            first == &restricted,
                            "moving products shared child plane mismatch"
                        );
                    } else {
                        sample = Some(restricted);
                    }
                    data.stats.child_count += 1;
                }
                let sample = sample.context("moving products missing child sample")?;
                let child_cap = l_g_u - 1;
                ensure!(
                    child_cap < sample.bits.len(),
                    "moving products child cap out of range"
                );
                check_child(&sample, child_cap, &w.children[0], depth + 1)?;
                let s_g = d
                    .checked_sub(sample.dims[2])
                    .context("moving products child output rank exceeds parent")?;
                let base_g = l_g_u
                    .checked_add(s_g)
                    .context("moving products l_g + s_g overflow")?;
                let threshold = base_g
                    .checked_add(floor - 1)
                    .context("moving products threshold overflow")?;
                data.stats.loss = if cap < threshold {
                    usize::from(*codim)
                } else {
                    0
                };
                if *codim == 1 && iso {
                    let budget = cap.checked_sub(base_g).map_or(0, |v| v / nu);
                    data.stats.points = Some(
                        planes
                            .len()
                            .checked_mul(budget)
                            .context("moving products point count overflow")?,
                    );
                }
            }
            ChildSpec::Explicit {
                codim,
                num_children,
                bindings,
            } => {
                let nc = usize::from(*num_children);
                ensure!(
                    (1..=MAX_CHILDREN).contains(&nc) && w.children.len() == nc,
                    "moving products explicit child count mismatch"
                );
                let planes = rref_subspaces(n, n - usize::from(*codim))?;
                ensure!(
                    bindings.len() == planes.len(),
                    "moving products explicit plane binding count mismatch"
                );
                let mut verified: Vec<Option<(TensorF2, usize)>> = vec![None; nc];
                let mut all_below = true;
                let mut points_sum = 0usize;
                for (ann, bind) in planes.iter().zip(bindings) {
                    let l_g_u = usize::from(bind.l_g);
                    let cidx = usize::from(bind.child_idx);
                    ensure!(l_g_u >= 1, "moving products child lower bound must be positive");
                    ensure!(cidx < nc, "moving products child index out of range");
                    let restricted = canonical_restriction(&data.mats, ann)?;
                    if let Some((prev, prev_lg)) = &verified[cidx] {
                        ensure!(
                            prev == &restricted && *prev_lg == l_g_u,
                            "moving products shared explicit child mismatch"
                        );
                    } else {
                        let child_cap = l_g_u - 1;
                        ensure!(
                            child_cap < restricted.bits.len(),
                            "moving products child cap out of range"
                        );
                        check_child(&restricted, child_cap, &w.children[cidx], depth + 1)?;
                        verified[cidx] = Some((restricted, l_g_u));
                    }
                    let (sample, _) = verified[cidx].as_ref().unwrap();
                    let s_g = d
                        .checked_sub(sample.dims[2])
                        .context("moving products child output rank exceeds parent")?;
                    let base_g = l_g_u
                        .checked_add(s_g)
                        .context("moving products l_g + s_g overflow")?;
                    let threshold = base_g
                        .checked_add(floor - 1)
                        .context("moving products threshold overflow")?;
                    if cap >= threshold {
                        all_below = false;
                    }
                    if *codim == 1 && iso {
                        let budget = cap.checked_sub(base_g).map_or(0, |v| v / nu);
                        points_sum = points_sum
                            .checked_add(budget)
                            .context("moving products point count overflow")?;
                    }
                    data.stats.child_count += 1;
                }
                ensure!(
                    verified.iter().all(Option::is_some),
                    "moving products unreferenced child proof"
                );
                data.stats.loss = if all_below { usize::from(*codim) } else { 0 };
                if *codim == 1 && iso {
                    data.stats.points = Some(points_sum);
                }
            }
        }
    } else {
        ensure!(
            w.children.is_empty(),
            "moving products unexpected child proofs"
        );
    }

    ensure!(
        decide(&data.stats, cap)?,
        "moving products open at cap={cap} (n={}, m={}, d={}, G={}, ord={}, row={}, nu={})",
        data.stats.n,
        data.stats.m,
        data.stats.d,
        data.stats.g_rank,
        data.stats.ordinary,
        data.stats.row_rank,
        data.stats.nu
    );
    Ok(())
}

fn write_varint(out: &mut Vec<u8>, mut x: u32) -> Result<()> {
    let mut tmp = [0u8; 5];
    let mut k = 0usize;
    while x >= 128 {
        tmp[k] = (x as u8) | 128;
        k += 1;
        x >>= 7;
    }
    tmp[k] = x as u8;
    ensure!(out.len() + k + 1 <= MAX_BYTES, "moving products metadata exceeds limit");
    out.extend_from_slice(&tmp[..=k]);
    Ok(())
}

fn read_varint(buf: &mut &[u8], limit: u32) -> Result<u32> {
    let mut x = 0u64;
    for i in 0..5 {
        let (head, tail) = buf
            .split_at_checked(1)
            .context("truncated moving products varint")?;
        *buf = tail;
        let b = head[0];
        x |= ((b & 127) as u64) << (7 * i);
        if b < 128 {
            ensure!(
                (i == 0 || b != 0) && x <= u64::from(limit),
                "bad moving products varint"
            );
            return Ok(x as u32);
        }
    }
    bail!("oversized moving products varint")
}

fn take<'a>(buf: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = buf
        .split_at_checked(n)
        .context("truncated moving products metadata")?;
    *buf = tail;
    Ok(head)
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        let v = usize::from(self.v);
        ensure!(
            (MIN_VARS..=MAX_VARS).contains(&v),
            "moving products variable count out of range"
        );
        let num_monos = self.powers.len();
        ensure!(
            (MIN_MONOS..=MAX_MONOS).contains(&num_monos),
            "moving products monomial count out of range"
        );
        let n = self.a_polys.len();
        let m = self.b_polys.len();
        ensure!(
            (MIN_LIST..=MAX_LIST).contains(&n) && (MIN_LIST..=MAX_LIST).contains(&m),
            "moving products list length out of range"
        );
        let w = self.probes.len();
        ensure!(
            w >= 1 && w < num_monos,
            "moving products probe count out of range"
        );
        let nu = self.transfers.len();
        ensure!(
            nu <= MAX_TRANSFERS,
            "moving products transfer count out of range"
        );

        let mut out = Vec::with_capacity(64 + (n + m) * num_monos);
        let child_mode = match &self.child {
            None => {
                ensure!(self.children.is_empty(), "moving products unexpected children");
                0u8
            }
            Some(ChildSpec::Shared { .. }) => {
                ensure!(
                    self.children.len() == 1,
                    "moving products shared child count mismatch"
                );
                1u8
            }
            Some(ChildSpec::Explicit {
                num_children,
                bindings,
                ..
            }) => {
                let nc = usize::from(*num_children);
                ensure!(
                    (1..=MAX_CHILDREN).contains(&nc) && self.children.len() == nc,
                    "moving products explicit child count mismatch"
                );
                ensure!(
                    !bindings.is_empty(),
                    "moving products explicit bindings empty"
                );
                2u8
            }
        };
        out.extend_from_slice(&[
            WIRE_SCHEMA,
            self.v,
            n as u8,
            m as u8,
            num_monos as u8,
            w as u8,
            nu as u8,
            child_mode,
        ]);
        for exp in &self.powers {
            ensure!(
                exp.len() == v && exp.iter().all(|&e| e <= MAX_EXP),
                "moving products invalid monomial"
            );
            ensure!(out.len() + v <= MAX_BYTES, "moving products metadata exceeds limit");
            out.extend_from_slice(exp);
        }
        for poly in &self.a_polys {
            ensure!(poly.len() == num_monos, "moving products left length mismatch");
            for &mask in poly {
                write_varint(&mut out, mask)?;
            }
        }
        for poly in &self.b_polys {
            ensure!(poly.len() == num_monos, "moving products right length mismatch");
            for &mask in poly {
                write_varint(&mut out, mask)?;
            }
        }
        ensure!(out.len() + w <= MAX_BYTES, "moving products metadata exceeds limit");
        for &p in &self.probes {
            ensure!(
                usize::from(p) >= 1 && usize::from(p) < num_monos,
                "moving products probe index out of range"
            );
            out.push(p);
        }
        for fam in &self.transfers {
            ensure!(fam.len() == n, "moving products transfer length mismatch");
            for &mask in fam {
                write_varint(&mut out, mask)?;
            }
        }
        match &self.child {
            None => {}
            Some(ChildSpec::Shared { codim, l_g }) => {
                ensure!((1..=2).contains(codim), "moving products codim out of range");
                ensure!(
                    *l_g >= 1 && usize::from(*l_g) <= MAX_CHILD_CAP,
                    "moving products child cap out of range"
                );
                ensure!(out.len() + 1 <= MAX_BYTES, "moving products metadata exceeds limit");
                out.push(*codim);
                write_varint(&mut out, u32::from(*l_g))?;
            }
            Some(ChildSpec::Explicit {
                codim,
                num_children,
                bindings,
            }) => {
                ensure!((1..=2).contains(codim), "moving products codim out of range");
                ensure!(out.len() + 1 <= MAX_BYTES, "moving products metadata exceeds limit");
                out.push(*codim);
                write_varint(&mut out, bindings.len() as u32)?;
                write_varint(&mut out, u32::from(*num_children))?;
                for bind in bindings {
                    ensure!(
                        bind.l_g >= 1 && usize::from(bind.l_g) <= MAX_CHILD_CAP,
                        "moving products child cap out of range"
                    );
                    ensure!(
                        bind.child_idx < *num_children,
                        "moving products child idx out of range"
                    );
                    write_varint(&mut out, u32::from(bind.l_g))?;
                    write_varint(&mut out, u32::from(bind.child_idx))?;
                }
            }
        }
        ensure!(out.len() <= MAX_BYTES, "moving products metadata exceeds limit");
        Ok(out)
    }

    pub fn unpack_meta(perm: [u8; 3], mut buf: &[u8]) -> Result<(WitnessMeta, usize)> {
        let _ = check_perm(perm)?;
        ensure!(buf.len() <= MAX_BYTES, "oversized moving products metadata");
        let hdr = take(&mut buf, 8)?;
        ensure!(hdr[0] == WIRE_SCHEMA, "unsupported moving products schema");
        let v = hdr[1];
        let n = usize::from(hdr[2]);
        let m = usize::from(hdr[3]);
        let num_monos = usize::from(hdr[4]);
        let w = usize::from(hdr[5]);
        let nu = usize::from(hdr[6]);
        let child_mode = hdr[7];

        ensure!(
            (MIN_VARS..=MAX_VARS).contains(&usize::from(v)),
            "moving products variable count out of bounds"
        );
        ensure!(
            (MIN_LIST..=MAX_LIST).contains(&n) && (MIN_LIST..=MAX_LIST).contains(&m),
            "moving products list count out of bounds"
        );
        ensure!(
            (MIN_MONOS..=MAX_MONOS).contains(&num_monos),
            "moving products monomial count out of bounds"
        );
        ensure!(w >= 1 && w < num_monos, "moving products probe count out of bounds");
        ensure!(nu <= MAX_TRANSFERS, "moving products transfer count out of bounds");

        let mut powers = Vec::with_capacity(num_monos);
        for _ in 0..num_monos {
            let exp = take(&mut buf, usize::from(v))?.to_vec();
            ensure!(
                exp.iter().all(|&e| e <= MAX_EXP),
                "moving products exponent out of bounds"
            );
            powers.push(exp);
        }

        let mut a_polys = Vec::with_capacity(n);
        for _ in 0..n {
            let mut row = Vec::with_capacity(num_monos);
            for _ in 0..num_monos {
                row.push(read_varint(&mut buf, u32::MAX)?);
            }
            a_polys.push(row);
        }
        let mut b_polys = Vec::with_capacity(m);
        for _ in 0..m {
            let mut row = Vec::with_capacity(num_monos);
            for _ in 0..num_monos {
                row.push(read_varint(&mut buf, u32::MAX)?);
            }
            b_polys.push(row);
        }
        let probes = take(&mut buf, w)?.to_vec();
        let mut transfers = Vec::with_capacity(nu);
        for _ in 0..nu {
            let mut fam = Vec::with_capacity(n);
            for _ in 0..n {
                fam.push(read_varint(&mut buf, u32::MAX)?);
            }
            transfers.push(fam);
        }

        let (child, num_children) = match child_mode {
            0 => (None, 0usize),
            1 => {
                let codim = take(&mut buf, 1)?[0];
                ensure!((1..=2).contains(&codim), "moving products codim out of bounds");
                let l_g = read_varint(&mut buf, MAX_CHILD_CAP as u32)? as u16;
                ensure!(l_g >= 1, "moving products child lower bound must be positive");
                (Some(ChildSpec::Shared { codim, l_g }), 1usize)
            }
            2 => {
                let codim = take(&mut buf, 1)?[0];
                ensure!((1..=2).contains(&codim), "moving products codim out of bounds");
                let expected = subspace_count(n, n.saturating_sub(usize::from(codim)))?;
                let num_planes = read_varint(&mut buf, 4_096)? as usize;
                ensure!(
                    num_planes == expected,
                    "moving products explicit plane count mismatch"
                );
                let nc = read_varint(&mut buf, MAX_CHILDREN as u32)? as usize;
                ensure!(
                    (1..=MAX_CHILDREN).contains(&nc),
                    "moving products explicit child count out of bounds"
                );
                let mut bindings = Vec::with_capacity(num_planes);
                for _ in 0..num_planes {
                    let l_g = read_varint(&mut buf, MAX_CHILD_CAP as u32)? as u16;
                    ensure!(l_g >= 1, "moving products child lower bound must be positive");
                    let child_idx = read_varint(&mut buf, (nc - 1) as u32)? as u16;
                    bindings.push(PlaneBinding { l_g, child_idx });
                }
                (
                    Some(ChildSpec::Explicit {
                        codim,
                        num_children: nc as u16,
                        bindings,
                    }),
                    nc,
                )
            }
            _ => bail!("invalid moving products child mode"),
        };

        ensure!(buf.is_empty(), "trailing moving products metadata bytes");
        Ok((
            WitnessMeta {
                perm,
                v,
                powers,
                a_polys,
                b_polys,
                probes,
                transfers,
                child,
            },
            num_children,
        ))
    }
}
