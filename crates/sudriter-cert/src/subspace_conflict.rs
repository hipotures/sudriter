//! Zero-trust verifier and wire codec for `SubspaceConflict` (SDT v2 opcode 36).
//!
//! Matches `lean/Sudriter/SubspaceConflict.lean` and `SubspaceConflictBridge.lean`:
//! - Stage 1: Check symmetry generators via `orbit_transport::check_action`,
//!   verify each representative quotient exclusion `T / span(basis)` at `cap`,
//!   and perform deterministic BFS orbit closure (bounded by `MAX_SUBSPACES`)
//!   over canonical RREF subspace bases to produce `subspaces_on_axis` with
//!   lower bounds `L_S = cap + 1`, per-vector upper bounds `u[x] = min(r - L_S)`,
//!   and `u <= 1` conflict subspaces.
//! - Stage 2:
//!   - Mode A (`BoundedDual`): `u128` overflow-safe box bound over `PencilDual`
//!     and transported `Subspace` cuts with threshold `price >= 0`.
//!   - Mode B (`HighCostTree`): iterative explicit-stack preorder verifier over
//!     `Branch` / `CliqueCover` / `SubDual` nodes on `H_phi` with `F > r`.
use crate::{
    Step, TensorF2, image,
    inverse_triple::oriented,
    orbit_transport::{Action, check_action},
    parity,
    pencil_dual::{MAX_BLOCK_DIM, WeightedCut, block_flat_rank, eval_cut_oriented, pack_cut, unpack_cut},
    rank, valid,
};
use anyhow::{Context, Result, bail, ensure};
use rayon::prelude::*;
use std::collections::{HashMap, HashSet, VecDeque};

pub const MAX_BYTES: usize = 65_536;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_ACTIONS: usize = 64;
pub const MAX_REPS: usize = 256;
pub const MAX_SUBSPACES: usize = 4096;
pub const MAX_CUTS: usize = 512;
pub const MAX_TREE_NODES: usize = 16_384;
pub const MAX_CLIQUES: usize = 256;

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RepMeta {
    pub rep_axis: u8,
    /// `1 <= k < n` linearly independent vectors in canonical RREF (dim `k`).
    pub basis: Vec<u32>,
    /// Proven `Exclusion(T / span(basis), cap)`, giving `L_S = cap + 1`.
    pub cap: u16,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rep {
    pub meta: RepMeta,
    pub proof: Step,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DualCut {
    /// Reuses exact Opcode 35 cut kinds (Contraction, Pencil, Block, Inverse).
    Pencil(WeightedCut),
    /// Lower bound `sum_{x not in S_idx} m(x) >= L_{S_idx}` from transported table.
    Subspace { weight: u32, subspace_idx: u16 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundedDual {
    /// Threshold `P >= 0` (including `P == 0`).
    pub price: u64,
    pub cuts: Vec<DualCut>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockMap {
    pub p: u8,
    pub q: u8,
    /// Row-major `p * q` contraction masks on `axis` (0 denotes zero block).
    pub phi: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TreeNode {
    /// Preorder: `[Branch(v), with_v_subtree..., without_v_subtree...]`.
    Branch { v: u32 },
    /// Partition all remaining active (`lo == 0, hi > 0`) vertices of `H_phi` into `u <= 1` cliques.
    CliqueCover { cliques: Vec<Vec<u32>> },
    /// Close branch using Mode A `BoundedDual` under current `(lo, hi)` box bounds.
    SubDual(BoundedDual),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Conclusion {
    BoundedDual(BoundedDual),
    HighCostTree {
        phi: BlockMap,
        /// Preorder traversal; `1..=MAX_TREE_NODES`.
        nodes: Vec<TreeNode>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub actions: Vec<Action>,
    pub reps: Vec<Rep>,
    pub conclusion: Conclusion,
}

/// Canonical unique RREF basis of `span(vecs)` in `F2^n`, sorted by ascending
/// pivot bit (`trailing_zeros`). Two bases of the same subspace yield identical vectors.
pub fn rref_basis(n: usize, vecs: &[u32]) -> Vec<u32> {
    let mut piv = [0u32; 32];
    for &mut_v in vecs {
        let mut x = mut_v;
        while x != 0 {
            let p = x.trailing_zeros() as usize;
            if p >= n {
                break;
            }
            if piv[p] == 0 {
                piv[p] = x;
                break;
            }
            x ^= piv[p];
        }
    }
    for p in 0..n.min(32) {
        if piv[p] != 0 {
            let row = piv[p];
            for q in 0..p {
                if piv[q] != 0 && ((piv[q] >> p) & 1) != 0 {
                    piv[q] ^= row;
                }
            }
        }
    }
    piv[..n.min(32)].iter().copied().filter(|&v| v != 0).collect()
}

/// Deterministic annihilator basis of `span(basis)^perp` in `F2^n`.
/// For `k = 1`, `subspace_quotient_map(n, &[x]) == crate::quotient_map(n, x)`.
pub fn subspace_quotient_map(n: usize, basis: &[u32]) -> Vec<u32> {
    let rref = rref_basis(n, basis);
    let mut is_pivot = [false; 32];
    for &row in &rref {
        is_pivot[row.trailing_zeros() as usize] = true;
    }
    (0..n)
        .filter(|&i| !is_pivot[i])
        .map(|i| {
            let mut row = 1u32 << i;
            for &b in &rref {
                row |= ((b >> i) & 1) << b.trailing_zeros();
            }
            row
        })
        .collect()
}

/// Enumerate all nonzero vectors in `span(basis)` into `out` (reusing allocation).
pub(crate) fn mark_span_nonzero(basis: &[u32], out: &mut Vec<usize>) {
    out.clear();
    let k = basis.len();
    let total = 1usize << k;
    out.reserve(total - 1);
    for mask in 1..total {
        let mut x = 0u32;
        let mut m = mask;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            x ^= basis[i];
            m &= m - 1;
        }
        out.push(x as usize);
    }
}

fn check_bounded_dual_shape(d: &BoundedDual) -> Result<()> {
    ensure!(
        !d.cuts.is_empty() && d.cuts.len() <= MAX_CUTS,
        "subspace conflict cut count"
    );
    for cut in &d.cuts {
        match cut {
            DualCut::Pencil(wc) => crate::pencil_dual::check_cut_shape(wc)?,
            DualCut::Subspace { weight, .. } => {
                ensure!(*weight > 0, "subspace conflict zero cut weight");
            }
        }
    }
    Ok(())
}

fn pack_bounded_dual(d: &BoundedDual, out: &mut Vec<u8>) -> Result<()> {
    check_bounded_dual_shape(d)?;
    out.extend_from_slice(&d.price.to_le_bytes());
    out.extend_from_slice(&(d.cuts.len() as u16).to_le_bytes());
    for cut in &d.cuts {
        match cut {
            DualCut::Pencil(wc) => {
                out.push(0);
                pack_cut(wc, out)?;
            }
            DualCut::Subspace {
                weight,
                subspace_idx,
            } => {
                out.push(1);
                out.extend_from_slice(&weight.to_le_bytes());
                out.extend_from_slice(&subspace_idx.to_le_bytes());
            }
        }
        ensure!(out.len() <= MAX_BYTES, "subspace conflict metadata too large");
    }
    Ok(())
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = b
        .split_at_checked(n)
        .context("truncated subspace conflict metadata")?;
    *b = tail;
    Ok(head)
}

fn take_u16(b: &mut &[u8]) -> Result<u16> {
    Ok(u16::from_le_bytes(take(b, 2)?.try_into().unwrap()))
}

fn take_u32(b: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(take(b, 4)?.try_into().unwrap()))
}

fn take_u64(b: &mut &[u8]) -> Result<u64> {
    Ok(u64::from_le_bytes(take(b, 8)?.try_into().unwrap()))
}

fn unpack_bounded_dual(buf: &mut &[u8]) -> Result<BoundedDual> {
    let price = take_u64(buf)?;
    let count = take_u16(buf)? as usize;
    ensure!(
        (1..=MAX_CUTS).contains(&count),
        "subspace conflict cut count"
    );
    let mut cuts = Vec::with_capacity(count);
    for _ in 0..count {
        let tag = take(buf, 1)?[0];
        let cut = match tag {
            0 => DualCut::Pencil(unpack_cut(buf)?),
            1 => {
                let weight = take_u32(buf)?;
                ensure!(weight > 0, "subspace conflict zero cut weight");
                let subspace_idx = take_u16(buf)?;
                DualCut::Subspace {
                    weight,
                    subspace_idx,
                }
            }
            _ => bail!("unknown subspace conflict cut tag"),
        };
        cuts.push(cut);
    }
    let d = BoundedDual { price, cuts };
    check_bounded_dual_shape(&d)?;
    Ok(d)
}

pub fn pack_conclusion(c: &Conclusion) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    match c {
        Conclusion::BoundedDual(d) => {
            out.push(0);
            pack_bounded_dual(d, &mut out)?;
        }
        Conclusion::HighCostTree { phi, nodes } => {
            let (p, q) = (phi.p as usize, phi.q as usize);
            ensure!(
                (1..=MAX_BLOCK_DIM).contains(&p)
                    && (1..=MAX_BLOCK_DIM).contains(&q)
                    && phi.phi.len() == p * q,
                "subspace conflict block shape"
            );
            ensure!(
                !nodes.is_empty() && nodes.len() <= MAX_TREE_NODES,
                "subspace conflict tree size"
            );
            out.push(1);
            out.push(phi.p);
            out.push(phi.q);
            for &h in &phi.phi {
                out.extend_from_slice(&h.to_le_bytes());
            }
            out.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
            for node in nodes {
                match node {
                    TreeNode::Branch { v } => {
                        out.push(0);
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                    TreeNode::CliqueCover { cliques } => {
                        ensure!(
                            cliques.len() <= MAX_CLIQUES,
                            "subspace conflict too many cliques"
                        );
                        out.push(1);
                        out.extend_from_slice(&(cliques.len() as u16).to_le_bytes());
                        for clq in cliques {
                            ensure!(
                                !clq.is_empty() && clq.len() <= (1usize << MAX_AXIS_DIM),
                                "subspace conflict clique size"
                            );
                            out.extend_from_slice(&(clq.len() as u16).to_le_bytes());
                            for &v in clq {
                                out.extend_from_slice(&v.to_le_bytes());
                            }
                        }
                    }
                    TreeNode::SubDual(d) => {
                        out.push(2);
                        pack_bounded_dual(d, &mut out)?;
                    }
                }
                ensure!(out.len() <= MAX_BYTES, "subspace conflict metadata too large");
            }
        }
    }
    ensure!(out.len() <= MAX_BYTES, "subspace conflict metadata too large");
    Ok(out)
}

pub fn unpack_conclusion(mut buf: &[u8]) -> Result<Conclusion> {
    ensure!(buf.len() <= MAX_BYTES, "subspace conflict metadata too large");
    let c = unpack_conclusion_stream(&mut buf)?;
    ensure!(buf.is_empty(), "trailing subspace conflict conclusion");
    Ok(c)
}

fn unpack_conclusion_stream(buf: &mut &[u8]) -> Result<Conclusion> {
    let tag = take(buf, 1)?[0];
    match tag {
        0 => Ok(Conclusion::BoundedDual(unpack_bounded_dual(buf)?)),
        1 => {
            let p = take(buf, 1)?[0];
            let q = take(buf, 1)?[0];
            let (pu, qu) = (p as usize, q as usize);
            ensure!(
                (1..=MAX_BLOCK_DIM).contains(&pu) && (1..=MAX_BLOCK_DIM).contains(&qu),
                "subspace conflict block shape"
            );
            let mut phi = Vec::with_capacity(pu * qu);
            for _ in 0..pu * qu {
                phi.push(take_u32(buf)?);
            }
            let node_count = take_u32(buf)? as usize;
            ensure!(
                (1..=MAX_TREE_NODES).contains(&node_count),
                "subspace conflict tree size"
            );
            let mut nodes = Vec::with_capacity(node_count.min(4096));
            for _ in 0..node_count {
                let ntag = take(buf, 1)?[0];
                let node = match ntag {
                    0 => TreeNode::Branch { v: take_u32(buf)? },
                    1 => {
                        let ccount = take_u16(buf)? as usize;
                        ensure!(ccount <= MAX_CLIQUES, "subspace conflict too many cliques");
                        let mut cliques = Vec::with_capacity(ccount);
                        for _ in 0..ccount {
                            let len = take_u16(buf)? as usize;
                            ensure!(
                                (1..=(1usize << MAX_AXIS_DIM)).contains(&len),
                                "subspace conflict clique size"
                            );
                            let mut verts = Vec::with_capacity(len);
                            for _ in 0..len {
                                verts.push(take_u32(buf)?);
                            }
                            cliques.push(verts);
                        }
                        TreeNode::CliqueCover { cliques }
                    }
                    2 => TreeNode::SubDual(unpack_bounded_dual(buf)?),
                    _ => bail!("unknown subspace conflict tree node tag"),
                };
                nodes.push(node);
            }
            Ok(Conclusion::HighCostTree {
                phi: BlockMap { p, q, phi },
                nodes,
            })
        }
        _ => bail!("unknown subspace conflict conclusion tag"),
    }
}

pub fn meta_bytes_len(actions: &[Action], reps: &[RepMeta], conclusion_bytes: usize) -> usize {
    1 + actions
        .iter()
        .map(|a| 3 + a.rows.iter().map(|r| 1 + 4 * r.len()).sum::<usize>())
        .sum::<usize>()
        + 2
        + reps.iter().map(|r| 4 + 4 * r.basis.len()).sum::<usize>()
        + conclusion_bytes
}

pub fn meta_bytes(actions: &[Action], reps: &[RepMeta], conclusion: &Conclusion) -> Result<usize> {
    let cb = pack_conclusion(conclusion)?;
    let len = meta_bytes_len(actions, reps, cb.len());
    ensure!(len <= MAX_BYTES, "subspace conflict metadata too large");
    Ok(len)
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        ensure!(self.actions.len() <= MAX_ACTIONS, "too many orbit actions");
        ensure!(
            !self.reps.is_empty() && self.reps.len() <= MAX_REPS,
            "invalid subspace representative count"
        );
        let mut out = Vec::new();
        out.push(self.actions.len() as u8);
        for action in &self.actions {
            out.extend_from_slice(&action.perm);
            for mode in &action.rows {
                ensure!((1..=32).contains(&mode.len()), "invalid orbit action rows");
                out.push(mode.len() as u8);
                for &row in mode {
                    out.extend_from_slice(&row.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.reps.len() as u16).to_le_bytes());
        for rep in &self.reps {
            ensure!(
                (1..32).contains(&rep.meta.basis.len()),
                "invalid subspace basis length"
            );
            out.push(rep.meta.rep_axis);
            out.push(rep.meta.basis.len() as u8);
            for &v in &rep.meta.basis {
                out.extend_from_slice(&v.to_le_bytes());
            }
            out.extend_from_slice(&rep.meta.cap.to_le_bytes());
        }
        out.extend_from_slice(&pack_conclusion(&self.conclusion)?);
        ensure!(out.len() <= MAX_BYTES, "subspace conflict metadata too large");
        Ok(out)
    }

    pub fn unpack_meta(mut buf: &[u8]) -> Result<(Vec<Action>, Vec<RepMeta>, Conclusion)> {
        ensure!(buf.len() <= MAX_BYTES, "subspace conflict metadata too large");
        let action_count = take(&mut buf, 1)?[0] as usize;
        ensure!(action_count <= MAX_ACTIONS, "too many orbit actions");
        let mut actions = Vec::with_capacity(action_count);
        for _ in 0..action_count {
            let perm: [u8; 3] = take(&mut buf, 3)?.try_into().unwrap();
            let mut rows: [Vec<u32>; 3] = Default::default();
            for mode in &mut rows {
                let len = take(&mut buf, 1)?[0] as usize;
                ensure!((1..=32).contains(&len), "invalid orbit action rows");
                let mut v = Vec::with_capacity(len);
                for _ in 0..len {
                    v.push(take_u32(&mut buf)?);
                }
                *mode = v;
            }
            actions.push(Action { perm, rows });
        }
        let rep_count = take_u16(&mut buf)? as usize;
        ensure!(
            (1..=MAX_REPS).contains(&rep_count),
            "invalid subspace representative count"
        );
        let mut reps = Vec::with_capacity(rep_count);
        for _ in 0..rep_count {
            let rep_axis = take(&mut buf, 1)?[0];
            let k = take(&mut buf, 1)?[0] as usize;
            ensure!((1..32).contains(&k), "invalid subspace basis length");
            let mut basis = Vec::with_capacity(k);
            for _ in 0..k {
                basis.push(take_u32(&mut buf)?);
            }
            let cap = take_u16(&mut buf)?;
            reps.push(RepMeta {
                rep_axis,
                basis,
                cap,
            });
        }
        let conclusion = unpack_conclusion_stream(&mut buf)?;
        ensure!(buf.is_empty(), "trailing subspace conflict metadata");
        Ok((actions, reps, conclusion))
    }
}

/// Validate `actions` and `reps` metadata and run deterministic BFS orbit
/// closure (bounded at `MAX_SUBSPACES = 4096`), returning `(rref_basis, best_L)`
/// for every reached subspace on `axis` in first-discovery order.
///
/// Does not recurse into `rep.proof`; safe for fast `Snapshot::validate`.
pub fn verify_subspace_closure(
    t: &TensorF2,
    axis: usize,
    actions: &[Action],
    reps: &[RepMeta],
) -> Result<Vec<(Vec<u32>, usize)>> {
    verify_subspace_closure_with_limit(t, axis, actions, reps, MAX_SUBSPACES)
}

pub(crate) fn verify_subspace_closure_with_limit(
    t: &TensorF2,
    axis: usize,
    actions: &[Action],
    reps: &[RepMeta],
    max_subspaces: usize,
) -> Result<Vec<(Vec<u32>, usize)>> {
    ensure!(axis < 3, "invalid subspace conflict axis");
    let n = t.dims[axis];
    ensure!(
        (2..=MAX_AXIS_DIM).contains(&n),
        "subspace conflict axis dimension"
    );
    ensure!(actions.len() <= MAX_ACTIONS, "too many orbit actions");
    ensure!(
        (1..=MAX_REPS).contains(&reps.len()),
        "invalid subspace representative count"
    );
    for action in actions {
        check_action(t, action)?;
    }

    let mut seen_reps = HashSet::with_capacity(reps.len());
    let mut order: Vec<usize> = (0..reps.len()).collect();
    for (idx, rep) in reps.iter().enumerate() {
        let ra = rep.rep_axis as usize;
        ensure!(ra < 3, "invalid subspace representative axis");
        ensure!(t.dims[ra] == n, "subspace representative dimension mismatch");
        let k = rep.basis.len();
        ensure!(k >= 1 && k < n, "invalid subspace dimension");
        ensure!(
            rep.basis.iter().all(|&v| valid(v, n)),
            "invalid subspace basis vector"
        );
        ensure!(
            rank(rep.basis.iter().copied()) == k,
            "dependent subspace basis"
        );
        let canon = rref_basis(n, &rep.basis);
        ensure!(canon == rep.basis, "subspace basis must be canonical RREF");
        ensure!(
            seen_reps.insert((ra, canon)),
            "duplicate subspace representative"
        );
        let _ = idx;
    }

    // Seed BFS by descending cap (tie-break by original rep index) so each
    // orbit is first discovered with its maximal lower bound `L_S = cap + 1`.
    order.sort_by(|&a, &b| reps[b].cap.cmp(&reps[a].cap).then(a.cmp(&b)));

    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if t.dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }

    let mut visited: HashMap<(usize, Vec<u32>), usize> = HashMap::new();
    let mut queue: VecDeque<(usize, Vec<u32>, usize)> = VecDeque::new();
    let mut subspaces_on_axis: Vec<(Vec<u32>, usize)> = Vec::new();
    let mut mapped = Vec::with_capacity(n);

    for idx in order {
        let rep = &reps[idx];
        let ra = rep.rep_axis as usize;
        let l_s = usize::from(rep.cap) + 1;
        let key = (ra, rep.basis.clone());
        if visited.contains_key(&key) {
            continue;
        }
        ensure!(
            visited.len() < max_subspaces,
            "subspace orbit closure exceeded MAX_SUBSPACES"
        );
        visited.insert(key.clone(), l_s);
        if ra == axis {
            subspaces_on_axis.push((rep.basis.clone(), l_s));
        }
        queue.push_back((ra, rep.basis.clone(), l_s));

        while let Some((cur_axis, cur_basis, cur_l)) = queue.pop_front() {
            for &(dst, rows) in &transitions[cur_axis] {
                mapped.clear();
                for &v in &cur_basis {
                    mapped.push(image(rows, v));
                }
                let next_basis = rref_basis(n, &mapped);
                let next_key = (dst, next_basis);
                if visited.contains_key(&next_key) {
                    continue;
                }
                ensure!(
                    visited.len() < max_subspaces,
                    "subspace orbit closure exceeded MAX_SUBSPACES"
                );
                visited.insert(next_key.clone(), cur_l);
                if dst == axis {
                    subspaces_on_axis.push((next_key.1.clone(), cur_l));
                }
                queue.push_back((dst, next_key.1, cur_l));
            }
        }
    }
    Ok(subspaces_on_axis)
}

fn verify_bounded_dual(
    ot: &TensorF2,
    r: usize,
    lo: &[u16],
    hi: &[u16],
    subspaces: &[(Vec<u32>, usize)],
    dual: &BoundedDual,
) -> Result<()> {
    check_bounded_dual_shape(dual)?;
    let n = ot.dims[0];
    let v_len = 1usize << n;
    debug_assert_eq!(lo.len(), v_len);
    debug_assert_eq!(hi.len(), v_len);

    let mut weights = vec![0u128; v_len];
    let mut demand = 0u128;
    let mut in_span = vec![false; v_len];
    let mut span_buf = Vec::new();

    for cut in &dual.cuts {
        match cut {
            DualCut::Pencil(wc) => {
                let inc = eval_cut_oriented(ot, wc, &mut weights)?;
                demand = demand
                    .checked_add(inc)
                    .context("subspace conflict overflow")?;
            }
            DualCut::Subspace {
                weight,
                subspace_idx,
            } => {
                ensure!(*weight > 0, "subspace conflict zero cut weight");
                let (basis, l_s) = subspaces
                    .get(*subspace_idx as usize)
                    .context("subspace conflict subspace index out of range")?;
                let wu = u128::from(*weight);
                let inc = wu
                    .checked_mul(*l_s as u128)
                    .context("subspace conflict overflow")?;
                demand = demand
                    .checked_add(inc)
                    .context("subspace conflict overflow")?;
                mark_span_nonzero(basis, &mut span_buf);
                for &x in &span_buf {
                    in_span[x] = true;
                }
                for (x, slot) in weights.iter_mut().enumerate().skip(1) {
                    if !in_span[x] {
                        *slot = slot
                            .checked_add(wu)
                            .context("subspace conflict overflow")?;
                    }
                }
                for &x in &span_buf {
                    in_span[x] = false;
                }
            }
        }
    }

    let mut lo_sum = 0u128;
    for x in 1..v_len {
        ensure!(lo[x] <= hi[x], "inconsistent box");
        lo_sum += u128::from(lo[x]);
    }
    if lo_sum > r as u128 {
        return Ok(());
    }

    let p = u128::from(dual.price);
    let mut rhs = (r as u128 - lo_sum)
        .checked_mul(p)
        .context("subspace conflict overflow")?;
    for x in 1..v_len {
        let lx = u128::from(lo[x]);
        let hx = u128::from(hi[x]);
        let wx = weights[x];
        let base = lx.checked_mul(wx).context("subspace conflict overflow")?;
        let excess = (hx - lx)
            .checked_mul(wx.saturating_sub(p))
            .context("subspace conflict overflow")?;
        rhs = rhs
            .checked_add(base)
            .and_then(|v| v.checked_add(excess))
            .context("subspace conflict overflow")?;
    }
    ensure!(demand > rhs, "bounded dual has no gap");
    Ok(())
}

pub(crate) fn block_cost(p: usize, q: usize, phi: &[u32], x: u32) -> u16 {
    let mut rows = [0u32; MAX_BLOCK_DIM];
    for (i, slot) in rows[..p].iter_mut().enumerate() {
        let mut rm = 0u32;
        for j in 0..q {
            rm |= parity(phi[i * q + j], x) << j;
        }
        *slot = rm;
    }
    rank(rows[..p].iter().copied()) as u16
}

fn verify_conclusion(
    t: &TensorF2,
    axis: usize,
    r: usize,
    subspaces: &[(Vec<u32>, usize)],
    conclusion: &Conclusion,
) -> Result<()> {
    let ot = oriented(t, axis);
    let n = ot.dims[0];
    let v_len = 1usize << n;
    let r_u16 = u16::try_from(r).context("cap exceeds u16")?;

    let mut u = vec![r_u16; v_len];
    u[0] = 0;
    let mut unit_subspaces: Vec<&[u32]> = Vec::new();
    let mut span_buf = Vec::new();
    for (basis, l_s) in subspaces {
        let cap_s = r.saturating_sub(*l_s) as u16;
        mark_span_nonzero(basis, &mut span_buf);
        for &x in &span_buf {
            u[x] = u[x].min(cap_s);
        }
        if cap_s <= 1 {
            unit_subspaces.push(basis.as_slice());
        }
    }

    match conclusion {
        Conclusion::BoundedDual(dual) => {
            let lo = vec![0u16; v_len];
            verify_bounded_dual(&ot, r, &lo, &u, subspaces, dual)
        }
        Conclusion::HighCostTree { phi, nodes } => {
            let (p, q) = (phi.p as usize, phi.q as usize);
            let f = block_flat_rank(&ot, p, q, &phi.phi)?;
            ensure!(f > r, "high-cost tree block rank does not exceed cap");
            ensure!(
                !nodes.is_empty() && nodes.len() <= MAX_TREE_NODES,
                "subspace conflict tree size"
            );
            let deficit = (f - r) as u128;

            let mut exc = vec![0u16; v_len];
            for (x, slot) in exc.iter_mut().enumerate().skip(1) {
                *slot = block_cost(p, q, &phi.phi, x as u32).saturating_sub(1);
            }

            // Build per-vertex incidence into `unit_subspaces` lazily via a small lookup table.
            let mut inc_unit: Vec<Vec<usize>> = vec![Vec::new(); v_len];
            for (s_idx, basis) in unit_subspaces.iter().enumerate() {
                mark_span_nonzero(basis, &mut span_buf);
                for &x in &span_buf {
                    inc_unit[x].push(s_idx);
                }
            }
            let mut nbr_cache: HashMap<usize, Vec<usize>> = HashMap::new();
            let mut stamp = vec![0u32; v_len];
            let mut cur_stamp = 0u32;
            fn get_nbrs<'a>(
                x: usize,
                inc_unit: &[Vec<usize>],
                unit_subspaces: &[&[u32]],
                nbr_cache: &'a mut HashMap<usize, Vec<usize>>,
                stamp: &mut [u32],
                cur_stamp: &mut u32,
            ) -> &'a [usize] {
                nbr_cache
                    .entry(x)
                    .or_insert_with(|| {
                        if inc_unit[x].is_empty() {
                            return Vec::new();
                        }
                        *cur_stamp = cur_stamp.wrapping_add(1);
                        if *cur_stamp == 0 {
                            stamp.fill(0);
                            *cur_stamp = 1;
                        }
                        let mut out = Vec::new();
                        let mut buf = Vec::new();
                        for &s_idx in &inc_unit[x] {
                            mark_span_nonzero(unit_subspaces[s_idx], &mut buf);
                            for &y in &buf {
                                if stamp[y] != *cur_stamp {
                                    stamp[y] = *cur_stamp;
                                    out.push(y);
                                }
                            }
                        }
                        out.sort_unstable();
                        out
                    })
                    .as_slice()
            }

            enum StackOp {
                Enter,
                SwitchToWithout {
                    v: usize,
                    old_hi_v: u16,
                    zeroed: Vec<(usize, u16)>,
                },
                RestoreWithout {
                    v: usize,
                    old_hi_v: u16,
                },
            }

            let mut lo = vec![0u16; v_len];
            let mut hi = u;
            let mut stack = vec![StackOp::Enter];
            let mut cursor = 0usize;
            let mut covered = vec![0u32; v_len];
            let mut cov_stamp = 0u32;
            let mut clq_seen = vec![0u32; v_len];
            let mut clq_stamp = 0u32;

            while let Some(op) = stack.pop() {
                match op {
                    StackOp::RestoreWithout { v, old_hi_v } => {
                        hi[v] = old_hi_v;
                    }
                    StackOp::SwitchToWithout {
                        v,
                        old_hi_v,
                        zeroed,
                    } => {
                        lo[v] = 0;
                        hi[v] = old_hi_v;
                        for (y, old_hy) in zeroed {
                            hi[y] = old_hy;
                        }
                        hi[v] = 0;
                        stack.push(StackOp::RestoreWithout { v, old_hi_v });
                        stack.push(StackOp::Enter);
                    }
                    StackOp::Enter => {
                        ensure!(cursor < nodes.len(), "truncated high-cost tree");
                        let node = &nodes[cursor];
                        cursor += 1;
                        match node {
                            TreeNode::Branch { v } => {
                                ensure!(valid(*v, n), "invalid branch vertex");
                                let vi = *v as usize;
                                ensure!(exc[vi] > 0, "branch vertex not in H_phi");
                                ensure!(lo[vi] == 0 && hi[vi] >= 1, "invalid branch box state");
                                let old_hi_v = hi[vi];
                                let mut zeroed = Vec::new();
                                lo[vi] = 1;
                                if !inc_unit[vi].is_empty() {
                                    hi[vi] = hi[vi].min(1);
                                    for &y in get_nbrs(
                                        vi,
                                        &inc_unit,
                                        &unit_subspaces,
                                        &mut nbr_cache,
                                        &mut stamp,
                                        &mut cur_stamp,
                                    ) {
                                        if y != vi && hi[y] != 0 {
                                            ensure!(
                                                lo[y] == 0,
                                                "branch conflict with picked vertex"
                                            );
                                            zeroed.push((y, hi[y]));
                                            hi[y] = 0;
                                        }
                                    }
                                }
                                stack.push(StackOp::SwitchToWithout {
                                    v: vi,
                                    old_hi_v,
                                    zeroed,
                                });
                                stack.push(StackOp::Enter);
                            }
                            TreeNode::CliqueCover { cliques } => {
                                ensure!(
                                    cliques.len() <= MAX_CLIQUES,
                                    "subspace conflict too many cliques"
                                );
                                cov_stamp = cov_stamp.wrapping_add(1);
                                if cov_stamp == 0 {
                                    covered.fill(0);
                                    cov_stamp = 1;
                                }
                                let mut ub = 0u128;
                                for clq in cliques {
                                    ensure!(!clq.is_empty(), "empty clique");
                                    clq_stamp = clq_stamp.wrapping_add(1);
                                    if clq_stamp == 0 {
                                        clq_seen.fill(0);
                                        clq_stamp = 1;
                                    }
                                    let mut max_exc = 0u128;
                                    for (i, &xv) in clq.iter().enumerate() {
                                        ensure!(valid(xv, n), "invalid clique vertex");
                                        let x = xv as usize;
                                        ensure!(exc[x] > 0, "clique vertex not in H_phi");
                                        ensure!(
                                            hi[x] <= 1 || !inc_unit[x].is_empty(),
                                            "clique vertex not unit-bounded"
                                        );
                                        ensure!(
                                            clq_seen[x] != clq_stamp,
                                            "duplicate clique vertex"
                                        );
                                        clq_seen[x] = clq_stamp;
                                        covered[x] = cov_stamp;
                                        max_exc = max_exc.max(u128::from(exc[x]));
                                        if i > 0 {
                                            let nbrs = get_nbrs(
                                                x,
                                                &inc_unit,
                                                &unit_subspaces,
                                                &mut nbr_cache,
                                                &mut stamp,
                                                &mut cur_stamp,
                                            );
                                            for &yv in &clq[..i] {
                                                ensure!(
                                                    nbrs.binary_search(&(yv as usize)).is_ok(),
                                                    "clique pair lacks u<=1 conflict"
                                                );
                                            }
                                        }
                                    }
                                    ub = ub
                                        .checked_add(max_exc)
                                        .context("subspace conflict overflow")?;
                                }
                                for x in 1..v_len {
                                    if exc[x] == 0 {
                                        continue;
                                    }
                                    if lo[x] > 0 {
                                        let inc = u128::from(hi[x])
                                            .checked_mul(u128::from(exc[x]))
                                            .context("subspace conflict overflow")?;
                                        ub = ub
                                            .checked_add(inc)
                                            .context("subspace conflict overflow")?;
                                    } else if hi[x] > 0 {
                                        ensure!(
                                            covered[x] == cov_stamp,
                                            "uncovered active vertex in H_phi"
                                        );
                                    }
                                }
                                ensure!(ub < deficit, "clique cover does not beat deficit");
                            }
                            TreeNode::SubDual(dual) => {
                                verify_bounded_dual(&ot, r, &lo, &hi, subspaces, dual)?;
                            }
                        }
                    }
                }
            }
            ensure!(cursor == nodes.len(), "trailing high-cost tree nodes");
            Ok(())
        }
    }
}

/// Fast metadata-only verifier for `Snapshot::validate` (Phase 2B.2 Part B).
/// Checks `actions`, `reps` metadata, BFS closure, and conclusion validity
/// without recursing into `rep.proof`.
pub fn verify_meta(
    t: &TensorF2,
    axis: usize,
    r: usize,
    actions: &[Action],
    reps: &[RepMeta],
    conclusion_bytes: &[u8],
) -> Result<()> {
    t.validate()?;
    ensure!(axis < 3 && r < t.bits.len(), "invalid subspace conflict target");
    ensure!(
        meta_bytes_len(actions, reps, conclusion_bytes.len()) <= MAX_BYTES,
        "subspace conflict metadata too large"
    );
    let conclusion = unpack_conclusion(conclusion_bytes)?;
    let subspaces = verify_subspace_closure(t, axis, actions, reps)?;
    verify_conclusion(t, axis, r, &subspaces, &conclusion)
}

pub(crate) fn verify(
    t: &TensorF2,
    axis: usize,
    r: usize,
    w: &Witness,
    depth: usize,
    check_child: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    ensure!(axis < 3, "invalid subspace conflict axis");
    let n = t.dims[axis];
    let headers: Vec<RepMeta> = w.reps.iter().map(|rep| rep.meta.clone()).collect();
    let subspaces = verify_subspace_closure(t, axis, &w.actions, &headers)?;
    ensure!(
        meta_bytes(&w.actions, &headers, &w.conclusion)? <= MAX_BYTES,
        "subspace conflict metadata too large"
    );

    let validate_rep = |rep: &Rep| -> Result<()> {
        let ra = rep.meta.rep_axis as usize;
        let qmap = subspace_quotient_map(n, &rep.meta.basis);
        check_child(&t.map(ra, &qmap), rep.meta.cap as usize, &rep.proof, depth + 1)
    };
    if depth == 0 && w.reps.len() > 1 {
        w.reps.par_iter().try_for_each(validate_rep)?;
    } else {
        w.reps.iter().try_for_each(validate_rep)?;
    }

    verify_conclusion(t, axis, r, &subspaces, &w.conclusion)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode, pencil_dual::Cut, quotient_map, verify_bytes};

    fn mm(m: usize, n: usize, p: usize) -> TensorF2 {
        let mut t = TensorF2::zero([m * n, n * p, m * p]);
        for i in 0..m {
            for j in 0..n {
                for k in 0..p {
                    t.add([1 << (i * n + j), 1 << (j * p + k), 1 << (i * p + k)]);
                }
            }
        }
        t
    }

    #[test]
    fn rref_and_quotient_map_match_1d_and_canonicalize() {
        assert_eq!(rref_basis(6, &[0b0011, 0b0110]), vec![0b0101, 0b0110]);
        assert_eq!(rref_basis(6, &[0b0110, 0b0011]), vec![0b0101, 0b0110]);
        assert_eq!(rref_basis(6, &[0b0101, 0b0110]), vec![0b0101, 0b0110]);
        for x in 1u32..16 {
            assert_eq!(subspace_quotient_map(4, &[x]), quotient_map(4, x));
        }
        // Annihilator rows must kill every vector in the basis.
        let basis = rref_basis(6, &[0b10101, 0b01110]);
        let qmap = subspace_quotient_map(6, &basis);
        assert_eq!(qmap.len(), 4);
        assert_eq!(rank(qmap.iter().copied()), 4);
        for &b in &basis {
            for &row in &qmap {
                assert_eq!(parity(row, b), 0);
            }
        }
    }

    #[test]
    fn bounded_dual_mode_a_round_trips_and_rejects_tampering() {
        // Diagonal 3x3x3 tensor at cap = 2.
        // Action: cycle coordinates 0 -> 1 -> 2 -> 0 on all three modes.
        let mut t = TensorF2::zero([3, 3, 3]);
        for i in 0..3 {
            t.add([1 << i; 3]);
        }
        let cycle = vec![0b100, 0b001, 0b010];
        let action = Action {
            perm: [0, 1, 2],
            rows: [cycle.clone(), cycle.clone(), cycle],
        };
        // Rep 0: span(0b001) -> {001,010,100} (L = 2, u = 0).
        // Rep 1: span(0b011) -> {011,101,110} (L = 2, u = 0).
        // Rep 2: span(0b111) -> {111} (L = 2, u = 0).
        // Contraction(h = 0b111) + Subspace(0) has demand = 3 + 4 = 7 > 0 (price = 0!).
        let w = Witness {
            actions: vec![action],
            reps: vec![
                Rep {
                    meta: RepMeta {
                        rep_axis: 0,
                        basis: vec![0b001],
                        cap: 1,
                    },
                    proof: Step::Flat(0),
                },
                Rep {
                    meta: RepMeta {
                        rep_axis: 0,
                        basis: vec![0b011],
                        cap: 1,
                    },
                    proof: Step::Flat(0),
                },
                Rep {
                    meta: RepMeta {
                        rep_axis: 0,
                        basis: vec![0b111],
                        cap: 1,
                    },
                    proof: Step::Flat(0),
                },
            ],
            conclusion: Conclusion::BoundedDual(BoundedDual {
                price: 0,
                cuts: vec![
                    DualCut::Pencil(WeightedCut {
                        weight: 1,
                        cut: Cut::Contraction { h: 0b111 },
                    }),
                    DualCut::Subspace {
                        weight: 2,
                        subspace_idx: 0,
                    },
                ],
            }),
        };
        let step = Step::SubspaceConflict(0, Box::new(w.clone()));
        let (bytes, _) = encode(&t, 2, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 2, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded.name(), "SubspaceConflict");
        assert_eq!(decoded.cells(), 3);

        let raw = crate::checkpoint_steps(&step).unwrap();
        assert_eq!(&raw[..2], &[36, 0]);

        let cb = pack_conclusion(&w.conclusion).unwrap();
        let headers: Vec<RepMeta> = w.reps.iter().map(|r| r.meta.clone()).collect();
        verify_meta(&t, 0, 2, &w.actions, &headers, &cb).unwrap();
        assert_eq!(
            meta_bytes(&w.actions, &headers, &w.conclusion).unwrap(),
            w.pack_meta().unwrap().len()
        );

        // Negative: bad axis.
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(3, Box::new(w.clone()))).is_err());

        // Negative: non-canonical basis (dependent / out of order).
        let mut bad_basis = w.clone();
        bad_basis.reps[0].meta.basis = vec![0b001, 0b010];
        let mut non_canon = w.clone();
        non_canon.reps[0].meta.basis = vec![0b011, 0b001];
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(non_canon))).is_err());
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(bad_basis))).is_err());

        // Negative: subspace_idx out of range.
        let mut bad_idx = w.clone();
        if let Conclusion::BoundedDual(d) = &mut bad_idx.conclusion {
            d.cuts[1] = DualCut::Subspace {
                weight: 2,
                subspace_idx: 99,
            };
        }
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(bad_idx))).is_err());

        // Negative: tampered action.
        let mut bad_act = w.clone();
        bad_act.actions[0].rows[0] = vec![0b011, 0b001, 0b010];
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(bad_act))).is_err());

        // Negative: duplicate rep.
        let mut dup = w.clone();
        dup.reps.push(dup.reps[0].clone());
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(dup))).is_err());

        // Negative: price too high (no gap).
        let mut no_gap = w.clone();
        if let Conclusion::BoundedDual(d) = &mut no_gap.conclusion {
            d.price = 100;
        }
        assert!(crate::verify(&t, 2, &Step::SubspaceConflict(0, Box::new(no_gap))).is_err());

        // Negative: trailing byte in meta.
        let mut trailing = w.pack_meta().unwrap();
        trailing.push(0);
        assert!(Witness::unpack_meta(&trailing).is_err());

        // Negative: tampered compressed certificate.
        let mut tampered = bytes;
        tampered[8] ^= 1;
        assert!(verify_bytes(&t, 2, &tampered).is_err());
    }

    #[test]
    fn high_cost_tree_mode_b_round_trips_and_rejects_tampering() {
        // MM 2x2x2 ([4,4,4]) at cap = 6 (exact rank 7):
        // Block map 2x2 has F = 8, deficit = 8 - 6 = 2.
        // H_phi = the 6 rank-2 matrices (exc = 1 each).
        // Under GL_2 x GL_2? Wait: on axis 0 of MM 2x2x2, 1D quotient by any rk-2
        // matrix has dims [3, 4, 4] and rank 5 -> cap = 4 gives L = 5 (u = 2).
        // Instead use a tiny synthetic test with Branch + CliqueCover + SubDual:
        // On diag3 ([3,3,3]), block map 1x3 is invalid for exc >= 1; on MM 2x2x2,
        // use Koszul 1x2? No, take MM 2x2x2 at cap = 5 (deficit = 3) with ALL
        // 1D rk-2 quotients certified at cap = 3 (L = 4 => u = 1!):
        // Wait: check rk(MM 2x2x2 / rk2) = 5, so cap = 4 gives u = 1 on cap = 6?
        // Actually for cap = 6, 6 - 5 = 1! Even simpler: 1D quotient by rk-2 has
        // flat rank 4, and at cap = 5? Wait: let's check MM 2x2x2 quotient by 0b1001!
        let t = mm(2, 2, 2);
        // Check a single rk-2 vector x = 0b1001 (identity matrix):
        // T / x has dims [3, 4, 4]. Verify with PencilDual/Flat?
        // Wait: just build 2-vec basis [0b1001, 0b0110] -> dim 2, quotient [2, 4, 4] (rk 4),
        // so cap = 3 => L = 4. On MM 2x2x2 at cap = 5: cap_S = 5 - 4 = 1 (u = 1 clique!),
        // and block 2x2 has F = 8, deficit = 3!
        let basis = rref_basis(4, &[0b1001, 0b0110]);
        let q = t.map(0, &subspace_quotient_map(4, &basis));
        assert_eq!(q.ranks()[1], 4);
        // With NO actions, rep [0b1001, 0b0110] gives u=1 clique {0b0110, 0b1001, 0b1111}.
        // All 3 rk-2 pairs in span(0b1001, 0b0110) are {0b0110, 0b1001, 0b1111}.
        // Wait: other 3 rk-2 matrices are {0b0111, 0b1011, 0b1101, 0b1110...}:
        // specifically 6 rk-2 matrices in 2x2 are det=1:
        // [1,0;0,1]=9, [0,1;1,0]=6, [1,1;0,1]=11, [1,0;1,1]=13, [1,1;1,0]=7, [0,1;1,1]=14.
        // Partition into two 2D subspaces:
        //   S1 = span(9, 6) = {6, 9, 15} (rk2: 6, 9, 15) — wait 15=[1,1;1,1] has det=0 (rk1!).
        // Check: 9=(1001), 6=(0110), 15=(1111)=[1,1;1,1] det=0!
        // Use all three 2D subspaces (9,6), (11,13), (7,14):
        // Wait: for [1,0;0,1]=9, [1,1;0,1]=11, 9^11=2 (rk1).
        // For [1,0;0,1]=9, [0,1;1,0]=6: quotient has dims [2,4,4], flat rank 4 -> L=4.
        // For cap = 5, deficit = 8 - 5 = 3, and cover {6,9}, {7,14}, {11,13} has ub = 3 (not < 3).
        // So test HighCostTree at cap = 4 (deficit = 8 - 4 = 4, ub = 3 < 4!) with a Branch on 6
        // and SubDual on one branch!
        let make_rep = |x: u32, y: u32| {
            let b = rref_basis(4, &[x, y]);
            let q = t.map(0, &subspace_quotient_map(4, &b));
            assert!(q.ranks()[1] > 2);
            Rep {
                meta: RepMeta {
                    rep_axis: 0,
                    basis: b,
                    cap: 2,
                },
                proof: Step::Flat(1),
            }
        };
        let w = Witness {
            actions: vec![],
            reps: vec![make_rep(6, 9), make_rep(7, 14), make_rep(11, 13)],
            conclusion: Conclusion::HighCostTree {
                phi: BlockMap {
                    p: 2,
                    q: 2,
                    phi: vec![1, 2, 4, 8],
                },
                nodes: vec![
                    TreeNode::Branch { v: 6 },
                    // with_6: lo[6]=1, hi[6]=1, hi[9]=0; remaining H_phi = {7,11,13,14}.
                    // Close with SubDual? Even simpler: CliqueCover [{7,14}, {11,13}] => ub = 1 + 2 = 3 < 4!
                    TreeNode::CliqueCover {
                        cliques: vec![vec![7, 14], vec![11, 13]],
                    },
                    // without_6: hi[6]=0; remaining H_phi = {7,9,11,13,14}.
                    // Use SubDual with Block(2x2) (demand=8, loads=1 on rk1, 2 on rk2; price=1 => rhs = 4 + 5 = 9 no).
                    // Use CliqueCover [{9}, {7,14}, {11,13}] => ub = 3 < 4!
                    TreeNode::CliqueCover {
                        cliques: vec![vec![9], vec![7, 14], vec![11, 13]],
                    },
                ],
            },
        };
        let step = Step::SubspaceConflict(0, Box::new(w.clone()));
        let (bytes, _) = encode(&t, 4, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 4, &bytes).unwrap();
        assert_eq!(decoded, step);

        // Also test SubDual leaf inside HighCostTree (using Block 2x2 at cap=4 with price=0:
        // Wait: 8 > 0*4 + sum_rk1(9*4) no; with Subspace(0) cut demand=4, hi[6]=0 =>
        // test cap=3 where S1 gives u=0 and Contraction? Use cap=4, SubDual with Contraction
        // Wait: just check SubDual works with cap=4 and lo[6]=1: take MM 2x2x2 at cap=4 with
        // Subspace cut? If we add 1-dim reps with cap=3 => u=0 on rk2, then Block(2x2) has
        // demand=8, price=1, rhs=4 => 8 > 4 passes!).
        let w_subdual = Witness {
            actions: vec![],
            reps: vec![make_rep(6, 9), make_rep(7, 14), make_rep(11, 13)],
            conclusion: Conclusion::HighCostTree {
                phi: BlockMap {
                    p: 2,
                    q: 2,
                    phi: vec![1, 2, 4, 8],
                },
                nodes: vec![
                    TreeNode::Branch { v: 6 },
                    TreeNode::SubDual(BoundedDual {
                        price: 0,
                        cuts: vec![DualCut::Subspace {
                            weight: 1,
                            subspace_idx: 0, // L=4, loads=0 on {6,9,15}, 1 on other 12 vectors. Wait hi sum=12.
                        }],
                    }),
                    TreeNode::CliqueCover {
                        cliques: vec![vec![9], vec![7, 14], vec![11, 13]],
                    },
                ],
            },
        };
        // Expect failure since SubDual rhs = 12 >= 4.
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(w_subdual))).is_err());

        // Negative: non-clique pair {6, 7} rejected.
        let mut bad_clq = w.clone();
        if let Conclusion::HighCostTree { nodes, .. } = &mut bad_clq.conclusion {
            nodes[1] = TreeNode::CliqueCover {
                cliques: vec![vec![7, 11], vec![13, 14]],
            };
        }
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(bad_clq))).is_err());

        // Negative: uncovered vertex 14 rejected.
        let mut uncov = w.clone();
        if let Conclusion::HighCostTree { nodes, .. } = &mut uncov.conclusion {
            nodes[1] = TreeNode::CliqueCover {
                cliques: vec![vec![7], vec![11, 13]],
            };
        }
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(uncov))).is_err());

        // Negative: weak ub (at cap = 5, deficit = 3, ub = 3 not < 3).
        assert!(crate::verify(&t, 5, &Step::SubspaceConflict(0, Box::new(w.clone()))).is_err());

        // Negative: truncated tree.
        let mut trunc = w.clone();
        if let Conclusion::HighCostTree { nodes, .. } = &mut trunc.conclusion {
            nodes.pop();
        }
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(trunc))).is_err());

        // Negative: trailing node.
        let mut extra = w.clone();
        if let Conclusion::HighCostTree { nodes, .. } = &mut extra.conclusion {
            nodes.push(TreeNode::CliqueCover {
                cliques: vec![vec![9], vec![7, 14], vec![11, 13]],
            });
        }
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(extra))).is_err());

        // Negative: weak block rank (F = 8 <= r = 8).
        assert!(crate::verify(&t, 8, &Step::SubspaceConflict(0, Box::new(w.clone()))).is_err());

        // Negative: duplicate vertex in clique.
        let mut dup_v = w;
        if let Conclusion::HighCostTree { nodes, .. } = &mut dup_v.conclusion {
            nodes[1] = TreeNode::CliqueCover {
                cliques: vec![vec![7, 7, 14], vec![11, 13]],
            };
        }
        assert!(crate::verify(&t, 4, &Step::SubspaceConflict(0, Box::new(dup_v))).is_err());
    }
}
