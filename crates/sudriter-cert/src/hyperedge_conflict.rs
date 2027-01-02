//! Zero-trust verifier and wire codec for `HyperedgeConflict` (SDT v2 opcode 38).
//!
//! Matches `lean/Sudriter/HyperedgeConflict.lean` and `HyperedgeConflictBridge.lean`:
//! - Stage 1: Check symmetry generators via `orbit_transport::check_action`,
//!   verify each representative quotient exclusion `T / span(basis)` at `cap`
//!   (parallel at `depth == 0`, supporting arbitrary subspace dim `k >= 1`),
//!   and run deterministic BFS orbit closure (up to `MAX_SUBSPACES = 8192`) to
//!   obtain subspaces `(S_j, L_j)` with `u_j = r.saturating_sub(L_j)` and
//!   per-vector upper bounds `u[x] = min({r} U {u_j : x in S_j})`.
//! - Stage 2: Given a `BlockMap` `phi` with `F = rk(block_flat(T, phi)) > r`,
//!   verify either `Root::Plain(tree)` or `Root::OrbitSymmetry { v_reps, subtrees }`
//!   (checking via verified `actions` that every `x in H_phi` with `u[x] > 0` lies
//!   in the orbit of `v_reps`).
//! - Preorder explicit-stack `HyperedgeTree`:
//!   - Sound hyperedge capacity fixpoint propagation (`hi[x] = min(hi[x], lo[x] + rem_j)`),
//!   - `Branch { v, k }` (`m(v) <= k` left, `m(v) >= k + 1` right),
//!   - `HyperedgeCover` (`U1Clique`, general `Hyperedge`, `Singleton`),
//!   - `CgProof` (checked `i128` Chvátal–Gomory cutting-plane chain using exact
//!     Euclidean floor division `div_euclid`, ending with `coeff >= 0, rhs < 0`),
//!   - `Infeasible` (`sum lo > r`, `hi[x] < lo[x]`, or `sum_{x in S_j} lo[x] + L_j > r`).
use crate::{
    Step, TensorF2, image,
    inverse_triple::oriented,
    orbit_transport::Action,
    pencil_dual::{
        MAX_BLOCK_DIM, WeightedCut, block_flat_rank, check_cut_shape, eval_cut_oriented, pack_cut,
        unpack_cut,
    },
    subspace_conflict::{
        BlockMap, Rep, RepMeta, block_cost, mark_span_nonzero, subspace_quotient_map,
        verify_subspace_closure_with_limit,
    },
    valid,
};
use anyhow::{Context, Result, bail, ensure};
use rayon::prelude::*;
use std::collections::{HashMap, VecDeque};

pub const MAX_BYTES: usize = 65_536;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_ACTIONS: usize = 64;
pub const MAX_REPS: usize = 256;
pub const MAX_SUBSPACES: usize = 8_192;
pub const MAX_TREE_NODES: usize = 16_384;
pub const MAX_COVER_ITEMS: usize = 512;
pub const MAX_CG_BASE: usize = 512;
pub const MAX_CG_STEPS: usize = 512;
pub const MAX_CG_DEPS: usize = 512;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoverItem {
    /// Pairwise-conflicting `u <= 1` clique with `lo[x] == 0` on all vertices.
    U1Clique { verts: Vec<u32> },
    /// General `u_S >= 0` transported subspace `S_sub_idx` covering its active vertices in `H_phi`.
    Hyperedge { sub_idx: u16 },
    /// Single active vertex `v in H_phi` bounded by `(hi[v] - lo[v]) * exc[v]`.
    Singleton { v: u32 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BaseCut {
    /// `sum_x m(x) <= r`.
    Total,
    /// `-sum_x c.load(x) m(x) <= -c.demand(T)` (reuses Opcode 35 cuts, incl. `Block`).
    PencilDual(WeightedCut),
    /// `sum_{x in S_sub_idx} m(x) <= r.saturating_sub(L_sub_idx)`.
    SubspaceUb { sub_idx: u16 },
    /// `-sum_{x not in S_sub_idx} m(x) <= -L_sub_idx`.
    SubspaceLb { sub_idx: u16 },
    /// `-m(v) <= -lo[v]`.
    Lo { v: u32 },
    /// `m(v) <= hi[v]`.
    Hi { v: u32 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CgStep {
    /// `(row_idx, multiplier)` with `multiplier > 0`.
    pub deps: Vec<(u16, u32)>,
    /// Positive integer divisor (`divisor > 0`).
    pub divisor: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CgProof {
    pub base_cuts: Vec<BaseCut>,
    pub steps: Vec<CgStep>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TreeNode {
    /// Preorder: `[Branch(v, k), child_le_k..., child_ge_k1...]`.
    Branch { v: u32, k: u16 },
    /// Cover all active `x in H_phi` (`hi[x] > lo[x]`) with total excess `< F - r`.
    HyperedgeCover { items: Vec<CoverItem> },
    /// Exact integer Chvátal–Gomory cutting-plane refutation ending in `0 >= 1`.
    CgProof(CgProof),
    /// Direct box infeasibility: `sum lo > r`, `hi[x] < lo[x]`, or `sum_{x in S_j} lo[x] + L_j > r`.
    Infeasible,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Root {
    Plain(Vec<TreeNode>),
    OrbitSymmetry {
        v_reps: Vec<u32>,
        subtrees: Vec<Vec<TreeNode>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub actions: Vec<Action>,
    pub reps: Vec<Rep>,
    pub phi: BlockMap,
    pub root: Root,
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = b
        .split_at_checked(n)
        .context("truncated hyperedge conflict metadata")?;
    *b = tail;
    Ok(head)
}

fn take_u16(b: &mut &[u8]) -> Result<u16> {
    Ok(u16::from_le_bytes(take(b, 2)?.try_into().unwrap()))
}

fn take_u32(b: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(take(b, 4)?.try_into().unwrap()))
}

fn pack_base_cut(cut: &BaseCut, out: &mut Vec<u8>) -> Result<()> {
    match cut {
        BaseCut::Total => out.push(0),
        BaseCut::PencilDual(wc) => {
            ensure!(wc.weight == 1, "CG base PencilDual cut weight must be 1");
            check_cut_shape(wc)?;
            out.push(1);
            pack_cut(wc, out)?;
        }
        BaseCut::SubspaceUb { sub_idx } => {
            out.push(2);
            out.extend_from_slice(&sub_idx.to_le_bytes());
        }
        BaseCut::SubspaceLb { sub_idx } => {
            out.push(3);
            out.extend_from_slice(&sub_idx.to_le_bytes());
        }
        BaseCut::Lo { v } => {
            out.push(4);
            out.extend_from_slice(&v.to_le_bytes());
        }
        BaseCut::Hi { v } => {
            out.push(5);
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    Ok(())
}

fn unpack_base_cut(buf: &mut &[u8]) -> Result<BaseCut> {
    match take(buf, 1)?[0] {
        0 => Ok(BaseCut::Total),
        1 => {
            let wc = unpack_cut(buf)?;
            ensure!(wc.weight == 1, "CG base PencilDual cut weight must be 1");
            Ok(BaseCut::PencilDual(wc))
        }
        2 => Ok(BaseCut::SubspaceUb {
            sub_idx: take_u16(buf)?,
        }),
        3 => Ok(BaseCut::SubspaceLb {
            sub_idx: take_u16(buf)?,
        }),
        4 => Ok(BaseCut::Lo { v: take_u32(buf)? }),
        5 => Ok(BaseCut::Hi { v: take_u32(buf)? }),
        _ => bail!("unknown hyperedge conflict CG base cut tag"),
    }
}

fn pack_tree(nodes: &[TreeNode], out: &mut Vec<u8>) -> Result<()> {
    ensure!(
        !nodes.is_empty() && nodes.len() <= MAX_TREE_NODES,
        "hyperedge conflict tree size"
    );
    out.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    for node in nodes {
        match node {
            TreeNode::Branch { v, k } => {
                out.push(0);
                out.extend_from_slice(&v.to_le_bytes());
                out.extend_from_slice(&k.to_le_bytes());
            }
            TreeNode::HyperedgeCover { items } => {
                ensure!(
                    items.len() <= MAX_COVER_ITEMS,
                    "hyperedge conflict too many cover items"
                );
                out.push(1);
                out.extend_from_slice(&(items.len() as u16).to_le_bytes());
                for item in items {
                    match item {
                        CoverItem::U1Clique { verts } => {
                            ensure!(
                                !verts.is_empty() && verts.len() <= (1usize << MAX_AXIS_DIM),
                                "hyperedge conflict clique size"
                            );
                            out.push(0);
                            out.extend_from_slice(&(verts.len() as u16).to_le_bytes());
                            for &v in verts {
                                out.extend_from_slice(&v.to_le_bytes());
                            }
                        }
                        CoverItem::Hyperedge { sub_idx } => {
                            out.push(1);
                            out.extend_from_slice(&sub_idx.to_le_bytes());
                        }
                        CoverItem::Singleton { v } => {
                            out.push(2);
                            out.extend_from_slice(&v.to_le_bytes());
                        }
                    }
                    ensure!(out.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
                }
            }
            TreeNode::CgProof(cg) => {
                ensure!(
                    !cg.base_cuts.is_empty() && cg.base_cuts.len() <= MAX_CG_BASE,
                    "hyperedge conflict CG base count"
                );
                ensure!(
                    cg.steps.len() <= MAX_CG_STEPS,
                    "hyperedge conflict CG step count"
                );
                out.push(2);
                out.extend_from_slice(&(cg.base_cuts.len() as u16).to_le_bytes());
                for cut in &cg.base_cuts {
                    pack_base_cut(cut, out)?;
                    ensure!(out.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
                }
                out.extend_from_slice(&(cg.steps.len() as u16).to_le_bytes());
                for st in &cg.steps {
                    ensure!(st.divisor > 0, "hyperedge conflict CG zero divisor");
                    ensure!(
                        !st.deps.is_empty() && st.deps.len() <= MAX_CG_DEPS,
                        "hyperedge conflict CG dep count"
                    );
                    out.extend_from_slice(&(st.deps.len() as u16).to_le_bytes());
                    for &(idx, lam) in &st.deps {
                        ensure!(lam > 0, "hyperedge conflict CG zero multiplier");
                        out.extend_from_slice(&idx.to_le_bytes());
                        out.extend_from_slice(&lam.to_le_bytes());
                    }
                    out.extend_from_slice(&st.divisor.to_le_bytes());
                    ensure!(out.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
                }
            }
            TreeNode::Infeasible => {
                out.push(3);
            }
        }
        ensure!(out.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
    }
    Ok(())
}

fn unpack_tree(buf: &mut &[u8], remaining_nodes: &mut usize) -> Result<Vec<TreeNode>> {
    let node_count = take_u32(buf)? as usize;
    ensure!(
        node_count >= 1 && node_count <= *remaining_nodes,
        "hyperedge conflict tree size"
    );
    *remaining_nodes -= node_count;
    let mut nodes = Vec::with_capacity(node_count.min(4096));
    for _ in 0..node_count {
        let node = match take(buf, 1)?[0] {
            0 => TreeNode::Branch {
                v: take_u32(buf)?,
                k: take_u16(buf)?,
            },
            1 => {
                let item_count = take_u16(buf)? as usize;
                ensure!(
                    item_count <= MAX_COVER_ITEMS,
                    "hyperedge conflict too many cover items"
                );
                let mut items = Vec::with_capacity(item_count);
                for _ in 0..item_count {
                    let item = match take(buf, 1)?[0] {
                        0 => {
                            let len = take_u16(buf)? as usize;
                            ensure!(
                                (1..=(1usize << MAX_AXIS_DIM)).contains(&len),
                                "hyperedge conflict clique size"
                            );
                            let mut verts = Vec::with_capacity(len);
                            for _ in 0..len {
                                verts.push(take_u32(buf)?);
                            }
                            CoverItem::U1Clique { verts }
                        }
                        1 => CoverItem::Hyperedge {
                            sub_idx: take_u16(buf)?,
                        },
                        2 => CoverItem::Singleton { v: take_u32(buf)? },
                        _ => bail!("unknown hyperedge conflict cover item tag"),
                    };
                    items.push(item);
                }
                TreeNode::HyperedgeCover { items }
            }
            2 => {
                let base_count = take_u16(buf)? as usize;
                ensure!(
                    (1..=MAX_CG_BASE).contains(&base_count),
                    "hyperedge conflict CG base count"
                );
                let mut base_cuts = Vec::with_capacity(base_count);
                for _ in 0..base_count {
                    base_cuts.push(unpack_base_cut(buf)?);
                }
                let step_count = take_u16(buf)? as usize;
                ensure!(
                    step_count <= MAX_CG_STEPS,
                    "hyperedge conflict CG step count"
                );
                let mut steps = Vec::with_capacity(step_count);
                for _ in 0..step_count {
                    let dep_count = take_u16(buf)? as usize;
                    ensure!(
                        (1..=MAX_CG_DEPS).contains(&dep_count),
                        "hyperedge conflict CG dep count"
                    );
                    let mut deps = Vec::with_capacity(dep_count);
                    for _ in 0..dep_count {
                        let idx = take_u16(buf)?;
                        let lam = take_u32(buf)?;
                        ensure!(lam > 0, "hyperedge conflict CG zero multiplier");
                        deps.push((idx, lam));
                    }
                    let divisor = take_u32(buf)?;
                    ensure!(divisor > 0, "hyperedge conflict CG zero divisor");
                    steps.push(CgStep { deps, divisor });
                }
                TreeNode::CgProof(CgProof { base_cuts, steps })
            }
            3 => TreeNode::Infeasible,
            _ => bail!("unknown hyperedge conflict tree node tag"),
        };
        nodes.push(node);
    }
    Ok(nodes)
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        ensure!(self.actions.len() <= MAX_ACTIONS, "too many orbit actions");
        ensure!(
            !self.reps.is_empty() && self.reps.len() <= MAX_REPS,
            "invalid hyperedge representative count"
        );
        let (p, q) = (self.phi.p as usize, self.phi.q as usize);
        ensure!(
            (1..=MAX_BLOCK_DIM).contains(&p)
                && (1..=MAX_BLOCK_DIM).contains(&q)
                && self.phi.phi.len() == p * q,
            "hyperedge conflict block shape"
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
        out.push(self.phi.p);
        out.push(self.phi.q);
        for &h in &self.phi.phi {
            out.extend_from_slice(&h.to_le_bytes());
        }
        match &self.root {
            Root::Plain(nodes) => {
                out.push(0);
                pack_tree(nodes, &mut out)?;
            }
            Root::OrbitSymmetry { v_reps, subtrees } => {
                ensure!(
                    !v_reps.is_empty()
                        && v_reps.len() <= MAX_REPS
                        && subtrees.len() == v_reps.len(),
                    "hyperedge conflict orbit symmetry shape"
                );
                let total_nodes: usize = subtrees.iter().map(Vec::len).sum();
                ensure!(total_nodes <= MAX_TREE_NODES, "hyperedge conflict tree size");
                out.push(1);
                out.extend_from_slice(&(v_reps.len() as u16).to_le_bytes());
                for &v in v_reps {
                    out.extend_from_slice(&v.to_le_bytes());
                }
                for tree in subtrees {
                    pack_tree(tree, &mut out)?;
                }
            }
        }
        ensure!(out.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
        Ok(out)
    }

    pub fn unpack_meta(mut buf: &[u8]) -> Result<(Vec<Action>, Vec<RepMeta>, BlockMap, Root)> {
        ensure!(buf.len() <= MAX_BYTES, "hyperedge conflict metadata too large");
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
            "invalid hyperedge representative count"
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
        let p = take(&mut buf, 1)?[0];
        let q = take(&mut buf, 1)?[0];
        let (pu, qu) = (p as usize, q as usize);
        ensure!(
            (1..=MAX_BLOCK_DIM).contains(&pu) && (1..=MAX_BLOCK_DIM).contains(&qu),
            "hyperedge conflict block shape"
        );
        let mut phi = Vec::with_capacity(pu * qu);
        for _ in 0..pu * qu {
            phi.push(take_u32(&mut buf)?);
        }
        let mut remaining_nodes = MAX_TREE_NODES;
        let root = match take(&mut buf, 1)?[0] {
            0 => Root::Plain(unpack_tree(&mut buf, &mut remaining_nodes)?),
            1 => {
                let v_count = take_u16(&mut buf)? as usize;
                ensure!(
                    (1..=MAX_REPS).contains(&v_count),
                    "hyperedge conflict orbit symmetry shape"
                );
                let mut v_reps = Vec::with_capacity(v_count);
                for _ in 0..v_count {
                    v_reps.push(take_u32(&mut buf)?);
                }
                let mut subtrees = Vec::with_capacity(v_count);
                for _ in 0..v_count {
                    subtrees.push(unpack_tree(&mut buf, &mut remaining_nodes)?);
                }
                Root::OrbitSymmetry { v_reps, subtrees }
            }
            _ => bail!("unknown hyperedge conflict root tag"),
        };
        ensure!(buf.is_empty(), "trailing hyperedge conflict metadata");
        Ok((actions, reps, BlockMap { p, q, phi }, root))
    }
}

struct SubspaceTable {
    spans: Vec<Vec<usize>>,
    l_s: Vec<usize>,
    u_s: Vec<u16>,
    /// Per-vector list of subspace indices containing `x`.
    inc_sub: Vec<Vec<usize>>,
    /// Per-vector list of `u <= 1` subspace indices containing `x`.
    inc_unit: Vec<Vec<usize>>,
    unit_spans: Vec<usize>,
}

impl SubspaceTable {
    fn build(v_len: usize, r: usize, subspaces: &[(Vec<u32>, usize)]) -> Self {
        let mut spans = Vec::with_capacity(subspaces.len());
        let mut l_s = Vec::with_capacity(subspaces.len());
        let mut u_s = Vec::with_capacity(subspaces.len());
        let mut inc_sub = vec![Vec::new(); v_len];
        let mut inc_unit = vec![Vec::new(); v_len];
        let mut unit_spans = Vec::new();
        for (j, (basis, ls)) in subspaces.iter().enumerate() {
            let mut sp = Vec::new();
            mark_span_nonzero(basis, &mut sp);
            let cap_u = r.saturating_sub(*ls) as u16;
            for &x in &sp {
                inc_sub[x].push(j);
            }
            if cap_u <= 1 {
                let ui = unit_spans.len();
                unit_spans.push(j);
                for &x in &sp {
                    inc_unit[x].push(ui);
                }
            }
            spans.push(sp);
            l_s.push(*ls);
            u_s.push(cap_u);
        }
        Self {
            spans,
            l_s,
            u_s,
            inc_sub,
            inc_unit,
            unit_spans,
        }
    }

    fn initial_upper(&self, v_len: usize, r_u16: u16) -> Vec<u16> {
        let mut u = vec![r_u16; v_len];
        u[0] = 0;
        for (j, sp) in self.spans.iter().enumerate() {
            let cap_u = self.u_s[j];
            for &x in sp {
                u[x] = u[x].min(cap_u);
            }
        }
        u
    }
}

fn verify_orbit_symmetry_cover(
    t: &TensorF2,
    axis: usize,
    n: usize,
    actions: &[Action],
    v_reps: &[u32],
    exc: &[u16],
    u: &[u16],
) -> Result<()> {
    ensure!(
        !v_reps.is_empty() && v_reps.len() <= MAX_REPS,
        "hyperedge conflict orbit symmetry rep count"
    );
    let v_len = 1usize << n;
    let words = v_len.div_ceil(64);
    let mut visited = [vec![0u64; words], vec![0u64; words], vec![0u64; words]];
    let mut queue = VecDeque::with_capacity(v_reps.len());
    for &v in v_reps {
        ensure!(valid(v, n), "invalid orbit symmetry representative");
        let idx = v as usize;
        let bit = 1u64 << (idx & 63);
        ensure!(
            visited[axis][idx >> 6] & bit == 0,
            "duplicate orbit symmetry representative"
        );
        visited[axis][idx >> 6] |= bit;
        queue.push_back((axis, v));
    }

    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if t.dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }
    while let Some((cur_a, cur_x)) = queue.pop_front() {
        for &(dst, rows) in &transitions[cur_a] {
            let next_x = image(rows, cur_x);
            let idx = next_x as usize;
            let bit = 1u64 << (idx & 63);
            if visited[dst][idx >> 6] & bit == 0 {
                visited[dst][idx >> 6] |= bit;
                queue.push_back((dst, next_x));
            }
        }
    }
    for x in 1..v_len {
        if exc[x] > 0 && u[x] > 0 {
            ensure!(
                visited[axis][x >> 6] & (1u64 << (x & 63)) != 0,
                "uncovered active high-cost vector in OrbitSymmetry"
            );
        }
    }
    Ok(())
}

/// Check exact `i128` Chvátal–Gomory cutting-plane refutation matching
/// `HyperedgeConflict.lean::cgProof_sound` (using Euclidean floor division `div_euclid`).
fn verify_cg_proof(
    ot: &TensorF2,
    r: usize,
    lo: &[u16],
    hi: &[u16],
    table: &SubspaceTable,
    cg: &CgProof,
) -> Result<()> {
    let n = ot.dims[0];
    let v_len = 1usize << n;
    ensure!(
        !cg.base_cuts.is_empty() && cg.base_cuts.len() <= MAX_CG_BASE,
        "hyperedge conflict CG base count"
    );
    ensure!(
        cg.steps.len() <= MAX_CG_STEPS,
        "hyperedge conflict CG step count"
    );

    let mut rows: Vec<(Vec<i128>, i128)> = Vec::with_capacity(cg.base_cuts.len() + cg.steps.len());
    let mut loads_buf = vec![0u128; v_len];
    for cut in &cg.base_cuts {
        let row = match cut {
            BaseCut::Total => (vec![1i128; v_len], r as i128),
            BaseCut::PencilDual(wc) => {
                ensure!(wc.weight == 1, "CG base PencilDual cut weight must be 1");
                loads_buf.fill(0);
                let demand = eval_cut_oriented(ot, wc, &mut loads_buf)?;
                let mut coeff = vec![0i128; v_len];
                for x in 0..v_len {
                    let v = i128::try_from(loads_buf[x]).context("CG load overflow")?;
                    coeff[x] = v.checked_neg().context("CG load overflow")?;
                }
                let rhs = i128::try_from(demand)
                    .context("CG demand overflow")?
                    .checked_neg()
                    .context("CG demand overflow")?;
                (coeff, rhs)
            }
            BaseCut::SubspaceUb { sub_idx } => {
                let j = *sub_idx as usize;
                ensure!(j < table.spans.len(), "CG subspace index out of range");
                let mut coeff = vec![0i128; v_len];
                // 0 belongs to every subspace S_j (matches Lean `BaseCut.toCgRow`).
                coeff[0] = 1;
                for &x in &table.spans[j] {
                    coeff[x] = 1;
                }
                (coeff, i128::from(table.u_s[j]))
            }
            BaseCut::SubspaceLb { sub_idx } => {
                let j = *sub_idx as usize;
                ensure!(j < table.spans.len(), "CG subspace index out of range");
                let mut coeff = vec![-1i128; v_len];
                coeff[0] = 0;
                for &x in &table.spans[j] {
                    coeff[x] = 0;
                }
                (coeff, -(table.l_s[j] as i128))
            }
            BaseCut::Lo { v } => {
                ensure!(valid(*v, n), "CG Lo vector out of range");
                let mut coeff = vec![0i128; v_len];
                coeff[*v as usize] = -1;
                (coeff, -i128::from(lo[*v as usize]))
            }
            BaseCut::Hi { v } => {
                ensure!(valid(*v, n), "CG Hi vector out of range");
                let mut coeff = vec![0i128; v_len];
                coeff[*v as usize] = 1;
                (coeff, i128::from(hi[*v as usize]))
            }
        };
        rows.push(row);
    }

    for st in &cg.steps {
        ensure!(st.divisor > 0, "hyperedge conflict CG zero divisor");
        ensure!(
            !st.deps.is_empty() && st.deps.len() <= MAX_CG_DEPS,
            "hyperedge conflict CG dep count"
        );
        let d = i128::from(st.divisor);
        let mut comb = vec![0i128; v_len];
        let mut rhs_comb = 0i128;
        for &(idx, lam) in &st.deps {
            ensure!(lam > 0, "hyperedge conflict CG zero multiplier");
            let (src_c, src_r) = rows
                .get(idx as usize)
                .context("hyperedge conflict CG row index out of range")?;
            let l = i128::from(lam);
            for x in 0..v_len {
                if src_c[x] != 0 {
                    let prod = l.checked_mul(src_c[x]).context("CG arithmetic overflow")?;
                    comb[x] = comb[x]
                        .checked_add(prod)
                        .context("CG arithmetic overflow")?;
                }
            }
            let rprod = l.checked_mul(*src_r).context("CG arithmetic overflow")?;
            rhs_comb = rhs_comb
                .checked_add(rprod)
                .context("CG arithmetic overflow")?;
        }
        // Exact Euclidean floor division matches Lean `Int.ediv` for `d > 0`.
        for c in &mut comb {
            *c = c.div_euclid(d);
        }
        let rhs_div = rhs_comb.div_euclid(d);
        rows.push((comb, rhs_div));
    }

    let (final_c, final_r) = rows.last().context("empty CG proof")?;
    ensure!(
        final_c.iter().all(|&c| c >= 0) && *final_r < 0,
        "CG proof final row is not a contradiction"
    );
    Ok(())
}

fn verify_tree(
    ot: &TensorF2,
    r: usize,
    deficit: u128,
    exc: &[u16],
    table: &SubspaceTable,
    init_lo: &[u16],
    init_hi: &[u16],
    nodes: &[TreeNode],
    nbr_cache: &mut HashMap<usize, Vec<usize>>,
    stamp: &mut [u32],
    cur_stamp: &mut u32,
) -> Result<()> {
    let n = ot.dims[0];
    let v_len = 1usize << n;
    ensure!(
        !nodes.is_empty() && nodes.len() <= MAX_TREE_NODES,
        "hyperedge conflict tree size"
    );

    fn get_nbrs<'a>(
        x: usize,
        table: &SubspaceTable,
        nbr_cache: &'a mut HashMap<usize, Vec<usize>>,
        stamp: &mut [u32],
        cur_stamp: &mut u32,
    ) -> &'a [usize] {
        nbr_cache
            .entry(x)
            .or_insert_with(|| {
                if table.inc_unit[x].is_empty() {
                    return Vec::new();
                }
                *cur_stamp = cur_stamp.wrapping_add(1);
                if *cur_stamp == 0 {
                    stamp.fill(0);
                    *cur_stamp = 1;
                }
                let mut out = Vec::new();
                for &ui in &table.inc_unit[x] {
                    let j = table.unit_spans[ui];
                    for &y in &table.spans[j] {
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

    fn propagate(
        lo: &[u16],
        hi: &mut [u16],
        sub_lo: &[u128],
        table: &SubspaceTable,
        undo: &mut Vec<(usize, u16)>,
    ) {
        for j in 0..table.spans.len() {
            let u_j = u128::from(table.u_s[j]);
            if sub_lo[j] > u_j {
                continue;
            }
            let rem_j = (u_j - sub_lo[j]) as u16;
            for &x in &table.spans[j] {
                let bound = lo[x].saturating_add(rem_j);
                if bound < hi[x] {
                    undo.push((x, hi[x]));
                    hi[x] = bound;
                }
            }
        }
    }

    let is_infeasible = |lo: &[u16], hi: &[u16], lo_sum: u128, sub_lo: &[u128]| -> bool {
        if lo_sum > r as u128 {
            return true;
        }
        if (1..v_len).any(|x| hi[x] < lo[x]) {
            return true;
        }
        table
            .l_s
            .iter()
            .enumerate()
            .any(|(j, &ls)| sub_lo[j].saturating_add(ls as u128) > r as u128)
    };

    enum StackOp {
        Enter,
        SwitchToRight {
            v: usize,
            k: u16,
            old_lo_v: u16,
            old_hi_v: u16,
            undo: Vec<(usize, u16)>,
        },
        RestoreRight {
            v: usize,
            old_lo_v: u16,
            undo: Vec<(usize, u16)>,
        },
    }

    let mut lo = init_lo.to_vec();
    let mut hi = init_hi.to_vec();
    let mut lo_sum: u128 = lo[1..].iter().map(|&v| u128::from(v)).sum();
    let mut sub_lo: Vec<u128> = table
        .spans
        .iter()
        .map(|sp| sp.iter().map(|&x| u128::from(lo[x])).sum())
        .collect();
    let mut root_undo = Vec::new();
    propagate(&lo, &mut hi, &sub_lo, table, &mut root_undo);

    let mut stack = vec![StackOp::Enter];
    let mut cursor = 0usize;
    let mut covered = vec![0u32; v_len];
    let mut cov_stamp = 0u32;
    let mut clq_seen = vec![0u32; v_len];
    let mut clq_stamp = 0u32;

    while let Some(op) = stack.pop() {
        match op {
            StackOp::RestoreRight { v, old_lo_v, undo } => {
                for (x, old_hx) in undo.into_iter().rev() {
                    hi[x] = old_hx;
                }
                let delta = u128::from(lo[v] - old_lo_v);
                lo[v] = old_lo_v;
                lo_sum -= delta;
                for &j in &table.inc_sub[v] {
                    sub_lo[j] -= delta;
                }
            }
            StackOp::SwitchToRight {
                v,
                k,
                old_lo_v,
                old_hi_v,
                undo,
            } => {
                for (x, old_hx) in undo.into_iter().rev() {
                    hi[x] = old_hx;
                }
                hi[v] = old_hi_v;
                let new_lo = old_lo_v.max(k.checked_add(1).context("branch bound overflow")?);
                let delta = u128::from(new_lo - old_lo_v);
                lo[v] = new_lo;
                lo_sum += delta;
                for &j in &table.inc_sub[v] {
                    sub_lo[j] += delta;
                }
                let mut r_undo = Vec::new();
                propagate(&lo, &mut hi, &sub_lo, table, &mut r_undo);
                stack.push(StackOp::RestoreRight {
                    v,
                    old_lo_v,
                    undo: r_undo,
                });
                stack.push(StackOp::Enter);
            }
            StackOp::Enter => {
                ensure!(cursor < nodes.len(), "truncated hyperedge conflict tree");
                let node = &nodes[cursor];
                cursor += 1;
                match node {
                    TreeNode::Infeasible => {
                        ensure!(
                            is_infeasible(&lo, &hi, lo_sum, &sub_lo),
                            "hyperedge conflict node is not infeasible"
                        );
                    }
                    TreeNode::Branch { v, k } => {
                        ensure!(valid(*v, n), "invalid branch vertex");
                        let vi = *v as usize;
                        let old_lo_v = lo[vi];
                        let old_hi_v = hi[vi];
                        hi[vi] = old_hi_v.min(*k);
                        let mut l_undo = Vec::new();
                        propagate(&lo, &mut hi, &sub_lo, table, &mut l_undo);
                        stack.push(StackOp::SwitchToRight {
                            v: vi,
                            k: *k,
                            old_lo_v,
                            old_hi_v,
                            undo: l_undo,
                        });
                        stack.push(StackOp::Enter);
                    }
                    TreeNode::HyperedgeCover { items } => {
                        ensure!(
                            items.len() <= MAX_COVER_ITEMS,
                            "hyperedge conflict too many cover items"
                        );
                        ensure!(
                            (1..v_len).all(|x| lo[x] <= hi[x]),
                            "inconsistent box at HyperedgeCover"
                        );
                        cov_stamp = cov_stamp.wrapping_add(1);
                        if cov_stamp == 0 {
                            covered.fill(0);
                            cov_stamp = 1;
                        }
                        let mut ub = 0u128;
                        for x in 1..v_len {
                            if exc[x] > 0 && lo[x] > 0 {
                                let inc = u128::from(lo[x])
                                    .checked_mul(u128::from(exc[x]))
                                    .context("hyperedge conflict overflow")?;
                                ub = ub
                                    .checked_add(inc)
                                    .context("hyperedge conflict overflow")?;
                            }
                        }
                        for item in items {
                            let item_ub = match item {
                                CoverItem::U1Clique { verts } => {
                                    ensure!(!verts.is_empty(), "empty U1Clique");
                                    clq_stamp = clq_stamp.wrapping_add(1);
                                    if clq_stamp == 0 {
                                        clq_seen.fill(0);
                                        clq_stamp = 1;
                                    }
                                    let mut max_exc = 0u128;
                                    for (i, &xv) in verts.iter().enumerate() {
                                        ensure!(valid(xv, n), "invalid clique vertex");
                                        let x = xv as usize;
                                        ensure!(exc[x] > 0, "clique vertex not in H_phi");
                                        ensure!(
                                            lo[x] == 0,
                                            "U1Clique vertex has nonzero lower bound"
                                        );
                                        ensure!(
                                            hi[x] <= 1 || !table.inc_unit[x].is_empty(),
                                            "U1Clique vertex not unit-bounded"
                                        );
                                        ensure!(
                                            clq_seen[x] != clq_stamp,
                                            "duplicate U1Clique vertex"
                                        );
                                        clq_seen[x] = clq_stamp;
                                        covered[x] = cov_stamp;
                                        max_exc = max_exc.max(u128::from(exc[x]));
                                        if i > 0 {
                                            let nbrs = get_nbrs(
                                                x,
                                                table,
                                                nbr_cache,
                                                stamp,
                                                cur_stamp,
                                            );
                                            for &yv in &verts[..i] {
                                                ensure!(
                                                    nbrs.binary_search(&(yv as usize)).is_ok(),
                                                    "U1Clique pair lacks u<=1 conflict"
                                                );
                                            }
                                        }
                                    }
                                    max_exc
                                }
                                CoverItem::Hyperedge { sub_idx } => {
                                    let j = *sub_idx as usize;
                                    ensure!(
                                        j < table.spans.len(),
                                        "Hyperedge cover subspace index out of range"
                                    );
                                    let u_j = u128::from(table.u_s[j]);
                                    let rem_j = u_j.saturating_sub(sub_lo[j]);
                                    let mut max_exc = 0u128;
                                    for &x in &table.spans[j] {
                                        if exc[x] > 0 && hi[x] > lo[x] {
                                            covered[x] = cov_stamp;
                                            max_exc = max_exc.max(u128::from(exc[x]));
                                        }
                                    }
                                    rem_j
                                        .checked_mul(max_exc)
                                        .context("hyperedge conflict overflow")?
                                }
                                CoverItem::Singleton { v } => {
                                    ensure!(valid(*v, n), "invalid singleton vertex");
                                    let x = *v as usize;
                                    ensure!(exc[x] > 0, "singleton vertex not in H_phi");
                                    covered[x] = cov_stamp;
                                    u128::from(hi[x] - lo[x])
                                        .checked_mul(u128::from(exc[x]))
                                        .context("hyperedge conflict overflow")?
                                }
                            };
                            ub = ub
                                .checked_add(item_ub)
                                .context("hyperedge conflict overflow")?;
                        }
                        for x in 1..v_len {
                            if exc[x] > 0 && hi[x] > lo[x] {
                                ensure!(
                                    covered[x] == cov_stamp,
                                    "uncovered active vertex in HyperedgeCover"
                                );
                            }
                        }
                        ensure!(ub < deficit, "hyperedge cover does not beat deficit");
                    }
                    TreeNode::CgProof(cg) => {
                        ensure!(
                            (1..v_len).all(|x| lo[x] <= hi[x]),
                            "inconsistent box at CgProof"
                        );
                        verify_cg_proof(ot, r, &lo, &hi, table, cg)?;
                    }
                }
            }
        }
    }
    ensure!(cursor == nodes.len(), "trailing hyperedge conflict tree nodes");
    Ok(())
}

fn verify_root(
    t: &TensorF2,
    axis: usize,
    r: usize,
    actions: &[Action],
    subspaces: &[(Vec<u32>, usize)],
    phi: &BlockMap,
    root: &Root,
) -> Result<()> {
    let ot = oriented(t, axis);
    let n = ot.dims[0];
    let v_len = 1usize << n;
    let r_u16 = u16::try_from(r).context("cap exceeds u16")?;
    let (p, q) = (phi.p as usize, phi.q as usize);
    let f = block_flat_rank(&ot, p, q, &phi.phi)?;
    ensure!(f > r, "hyperedge conflict block rank does not exceed cap");
    let deficit = (f - r) as u128;

    let mut exc = vec![0u16; v_len];
    for (x, slot) in exc.iter_mut().enumerate().skip(1) {
        *slot = block_cost(p, q, &phi.phi, x as u32).saturating_sub(1);
    }

    let table = SubspaceTable::build(v_len, r, subspaces);
    let u = table.initial_upper(v_len, r_u16);
    let mut nbr_cache = HashMap::new();
    let mut stamp = vec![0u32; v_len];
    let mut cur_stamp = 0u32;

    match root {
        Root::Plain(nodes) => {
            let init_lo = vec![0u16; v_len];
            verify_tree(
                &ot,
                r,
                deficit,
                &exc,
                &table,
                &init_lo,
                &u,
                nodes,
                &mut nbr_cache,
                &mut stamp,
                &mut cur_stamp,
            )
        }
        Root::OrbitSymmetry { v_reps, subtrees } => {
            ensure!(
                v_reps.len() == subtrees.len(),
                "hyperedge conflict orbit symmetry shape"
            );
            let total_nodes: usize = subtrees.iter().map(Vec::len).sum();
            ensure!(total_nodes <= MAX_TREE_NODES, "hyperedge conflict tree size");
            verify_orbit_symmetry_cover(t, axis, n, actions, v_reps, &exc, &u)?;
            let mut init_lo = vec![0u16; v_len];
            for (&v_rep, nodes) in v_reps.iter().zip(subtrees.iter()) {
                let vi = v_rep as usize;
                init_lo[vi] = 1;
                verify_tree(
                    &ot,
                    r,
                    deficit,
                    &exc,
                    &table,
                    &init_lo,
                    &u,
                    nodes,
                    &mut nbr_cache,
                    &mut stamp,
                    &mut cur_stamp,
                )?;
                init_lo[vi] = 0;
            }
            Ok(())
        }
    }
}

pub(crate) fn verify(
    t: &TensorF2,
    axis: usize,
    r: usize,
    w: &Witness,
    depth: usize,
    check_child: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    ensure!(axis < 3, "invalid hyperedge conflict axis");
    let n = t.dims[axis];
    ensure!(
        (2..=MAX_AXIS_DIM).contains(&n),
        "hyperedge conflict axis dimension"
    );
    let headers: Vec<RepMeta> = w.reps.iter().map(|rep| rep.meta.clone()).collect();
    let subspaces = verify_subspace_closure_with_limit(t, axis, &w.actions, &headers, MAX_SUBSPACES)?;
    ensure!(w.pack_meta()?.len() <= MAX_BYTES, "hyperedge conflict metadata too large");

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

    verify_root(t, axis, r, &w.actions, &subspaces, &w.phi, &w.root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode, pencil_dual::Cut, subspace_conflict::rref_basis, verify_bytes};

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

    fn make_rep_2d(t: &TensorF2, x: u32, y: u32, cap: u16) -> Rep {
        let b = rref_basis(4, &[x, y]);
        let q = t.map(0, &subspace_quotient_map(4, &b));
        assert!(q.ranks()[1] > usize::from(cap));
        Rep {
            meta: RepMeta {
                rep_axis: 0,
                basis: b,
                cap,
            },
            proof: Step::Flat(1),
        }
    }

    #[test]
    fn plain_branch_hyperedge_cover_and_infeasible_round_trip_and_tamper() {
        // MM 2x2x2 ([4,4,4]) at cap = 4: 2x2 block map has F = 8, deficit = 4.
        // H_phi = {6, 7, 9, 11, 13, 14} (exc = 1 each).
        // 2D subspaces (6,9), (7,14), (11,13) each have L = 4 => u = 0!
        // At cap = 5 (deficit = 3): L = 4 => u = 1 cliques.
        // Test at cap = 4 using Branch(v=6, k=0), HyperedgeCover (Hyperedge + U1Clique + Singleton),
        // and Infeasible when lo[6] >= 1 exceeds u_S = 0.
        let t = mm(2, 2, 2);
        let w = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 3),
                make_rep_2d(&t, 7, 14, 3),
                make_rep_2d(&t, 11, 13, 3),
            ],
            phi: BlockMap {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
            root: Root::Plain(vec![
                TreeNode::Branch { v: 6, k: 0 },
                // Left (m[6] <= 0): cover {7,14} via Hyperedge(1), {11,13} via Hyperedge(2), {9} via Singleton.
                // u_S = 0 for all three => ub = 0 < 4!
                TreeNode::HyperedgeCover {
                    items: vec![
                        CoverItem::Hyperedge { sub_idx: 1 },
                        CoverItem::Hyperedge { sub_idx: 2 },
                        CoverItem::Singleton { v: 9 },
                    ],
                },
                // Right (m[6] >= 1): violates sub_0 (u_0 = 0).
                TreeNode::Infeasible,
            ]),
        };
        let step = Step::HyperedgeConflict(0, Box::new(w.clone()));
        let (bytes, _) = encode(&t, 4, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 4, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded.name(), "HyperedgeConflict");
        assert_eq!(decoded.cells(), 3);
        assert_eq!(&crate::checkpoint_steps(&step).unwrap()[..2], &[38, 0]);

        // Tamper 1: wrong cap (at cap=5, u_S = 1, m[6]>=1 is NOT infeasible and ub=2? wait at cap=6 F=8 def=2).
        assert!(verify_bytes(&t, 5, &encode(&t, 5, &step).unwrap().0).is_err());

        // Tamper 2: claim Infeasible on left branch (actually feasible box).
        let mut bad_inf = w.clone();
        bad_inf.root = Root::Plain(vec![
            TreeNode::Branch { v: 6, k: 0 },
            TreeNode::Infeasible,
            TreeNode::Infeasible,
        ]);
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(bad_inf))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Tamper 3: drop Singleton {9} from cover -> wait, hi[9] == 0 by u_0 == 0 propagation!
        // Use cap = 2 on reps (L=3 => u_S = 1) at cap = 4 (deficit = 4, ub = 3 < 4) so 9 IS active.
        let w_u1 = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 2),
                make_rep_2d(&t, 7, 14, 2),
                make_rep_2d(&t, 11, 13, 2),
            ],
            phi: w.phi.clone(),
            root: Root::Plain(vec![
                TreeNode::Branch { v: 6, k: 0 },
                TreeNode::HyperedgeCover {
                    items: vec![
                        CoverItem::U1Clique { verts: vec![7, 14] },
                        CoverItem::Hyperedge { sub_idx: 2 },
                        CoverItem::Singleton { v: 9 },
                    ],
                },
                TreeNode::HyperedgeCover {
                    items: vec![
                        CoverItem::U1Clique { verts: vec![7, 14] },
                        CoverItem::Hyperedge { sub_idx: 2 },
                    ],
                },
            ]),
        };
        let (ok_bytes, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(w_u1.clone()))).unwrap();
        verify_bytes(&t, 4, &ok_bytes).unwrap();

        // Dropping Singleton(9) on left branch leaves 9 uncovered (since hi[9]=1, lo[9]=0).
        let mut uncov = w_u1.clone();
        if let Root::Plain(nodes) = &mut uncov.root {
            nodes[1] = TreeNode::HyperedgeCover {
                items: vec![
                    CoverItem::U1Clique { verts: vec![7, 14] },
                    CoverItem::Hyperedge { sub_idx: 2 },
                ],
            };
        }
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(uncov))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Weakening rep cap (cap = 1 => L = 2 => u = 2) invalidates U1Clique and exceeds deficit.
        let mut weak_rep = w_u1;
        weak_rep.reps[1].meta.cap = 1;
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(weak_rep))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());
    }

    #[test]
    fn cg_proof_floor_division_round_trips_and_rejects_tampering() {
        // MM 2x2x2 at cap = 4:
        // Block(2x2): -sum_{rk1} m - 2 sum_{rk2} m <= -8
        // Total: sum m <= 4
        // Combine: 1 * Total + 1 * Block => -sum_{rk2} m <= -4.
        // Add 3 * SubspaceUb(0..2) with cap=2 (L=3 => u_j = 1):
        //   sum_{rk2} m <= 3  (Wait: subspaces cover disjoint rk2 + 1 rk1 each).
        // Better: with cap=2 (u_j = 1) on (6,9), (7,14), (11,13):
        //   Row 0: Total        (sum m <= 4)
        //   Row 1: Block(2x2)   (-sum_{rk1} m - 2 sum_{rk2} m <= -8)
        //   Row 2..4: SubUb 0,1,2 (sum_{S_j} m <= 1)
        //   Combine row 0 + row 1 => -sum_{rk2} m <= -4.
        //   Add rows 2, 3, 4 => (3 rk1 with coeff +1) <= -1.
        //   Use divisor = 2 on (SubUb(0) + SubUb(1) + SubUb(2) + 2*Total + 2*Block):
        //   Specifically:
        //     S0={6,9,15}, S1={7,14,9? No 7^14=9!}.
        //     Check exact spans: 6^9=15, 7^14=9, 11^13=6!
        //     Even simpler! Use Lo/Hi + floor division directly:
        //     Row 0: Total (sum m <= 4)
        //     Row 1: Block(2x2) (-sum_{rk1} m - 2 sum_{rk2} m <= -8)
        //     Row 2: SubUb(0): m6+m9+m15 <= 1
        //     Row 3: SubUb(1): m7+m14+m9 <= 1
        //     Row 4: SubUb(2): m11+m13+m6 <= 1
        //     Even cleaner: add Hi(x) <= 1 for x in {6,7,9,11,13,14}?! Wait sum <= 6.
        //     With cap = 3 (u_j = 0) on all 3:
        //       Row 0: Total (sum m <= 4)
        //       Row 1: Block (-sum_{rk1} m - 2 sum_{rk2} m <= -8)
        //       Row 2: SubUb(0) (m6+m9+m15 <= 0)
        //       Row 3: SubUb(1) (m7+m14+m9 <= 0)
        //       Row 4: SubUb(2) (m11+m13+m6 <= 0)
        //       Step 5: 1*Row0 + 1*Row1 + 1*Row2 + 1*Row3 + 1*Row4, div = 2:
        //         coeff(rk1) = floor(0/2)=0, coeff(15)=floor(1/2)=0, coeff(6)=floor(1/2)=0,
        //         coeff(9)=floor(1/2)=0, coeff(7,11,13,14)=floor(0/2)=0,
        //         rhs = floor((4 - 8 + 0)/2) = -2 < 0!
        //     Also test NEGATIVE rounding explicitly: 2*Row0 + 2*Row1 + 3*Row2 + 2*Row3 + 2*Row4, div=3!
        //       At div=3: rhs = floor(-8 / 3) = -3 (truncate toward 0 would give -2).
        //     Better test exact negative floor tightness with Hi(6)+Hi(9)+... => rhs = -1 / 2 -> -1!
        let t = mm(2, 2, 2);
        let w = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 3),
                make_rep_2d(&t, 7, 14, 3),
                make_rep_2d(&t, 11, 13, 3),
            ],
            phi: BlockMap {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
            root: Root::Plain(vec![TreeNode::CgProof(CgProof {
                base_cuts: vec![
                    BaseCut::Total,
                    BaseCut::PencilDual(WeightedCut {
                        weight: 1,
                        cut: Cut::Block {
                            p: 2,
                            q: 2,
                            phi: vec![1, 2, 4, 8],
                        },
                    }),
                    BaseCut::SubspaceUb { sub_idx: 0 },
                    BaseCut::SubspaceUb { sub_idx: 1 },
                    BaseCut::SubspaceUb { sub_idx: 2 },
                ],
                steps: vec![CgStep {
                    deps: vec![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)],
                    divisor: 2,
                }],
            })]),
        };
        let step = Step::HyperedgeConflict(0, Box::new(w.clone()));
        let (bytes, _) = encode(&t, 4, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 4, &bytes).unwrap();
        assert_eq!(decoded, step);

        // Tamper 1: non-zero negative final coeff (dropping SubUb(2) leaves m11,m13 at -1 -> floor(-1/2) = -1 < 0).
        let mut neg_coeff = w.clone();
        if let Root::Plain(nodes) = &mut neg_coeff.root {
            if let TreeNode::CgProof(cg) = &mut nodes[0] {
                cg.steps[0].deps.pop();
            }
        }
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(neg_coeff))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Tamper 2: divisor = 0 rejected at decode AND verify.
        let mut div0 = w.clone();
        if let Root::Plain(nodes) = &mut div0.root {
            if let TreeNode::CgProof(cg) = &mut nodes[0] {
                cg.steps[0].divisor = 0;
            }
        }
        assert!(encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(div0.clone()))).is_err());
        assert!(crate::verify(&t, 4, &Step::HyperedgeConflict(0, Box::new(div0))).is_err());

        // Tamper 3: non-negative rhs (Total alone gives 0 <= 4).
        let mut no_contra = w.clone();
        if let Root::Plain(nodes) = &mut no_contra.root {
            if let TreeNode::CgProof(cg) = &mut nodes[0] {
                cg.steps = vec![CgStep {
                    deps: vec![(0, 1)],
                    divisor: 1,
                }];
            }
        }
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(no_contra))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Tamper 4: out-of-range dep row index rejected.
        let mut bad_dep = w.clone();
        if let Root::Plain(nodes) = &mut bad_dep.root {
            if let TreeNode::CgProof(cg) = &mut nodes[0] {
                cg.steps[0].deps.push((99, 1));
            }
        }
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(bad_dep))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Test genuine floor-division tightening where `trunc` fails and `div_euclid` succeeds:
        // On cap=4, 1*SubUb(0) + 1*Lo(6) + 1*Hi(6) is trivial; instead take
        // `2*Total + 1*Block + 2*SubUb(0) + 2*SubUb(1) + 2*SubUb(2)` (Wait:
        //  coeff(rk1) = 2 - 1 = 1, coeff(rk2) = 2 - 2 + (>=2) >= 2, rhs = 8 - 8 = 0).
        // Take `1*SubUb(0) (u=1) + 1*Lo(6)` => `m9 + m15 <= 0`, then verify `div_euclid(-1, 2) == -1`:
        assert_eq!((-1i128).div_euclid(2), -1);
        assert_eq!((-3i128).div_euclid(2), -2);
        // Construct a 1-step CG proof using `Lo(6)` (`-m6 <= -1`) + `SubUb(0)` (`m6+m9+m15 <= 1`)
        // Wait: at `u=0` (cap=3 on rep 0), `-2*m6 <= -2`... build a branch where `lo[6]=1` and `hi[6]=1`:
        // Actually `Hi(6)` (`m6 <= 1`) + `Total` + `Block`:
        //   Take `1*SubUb(0) (u=0 -> m6+m9+m15<=0)` + `1*Lo(6) (-m6 <= -1)` => `m9+m15 <= -1`,
        //   then div=2 gives `0*m9 + 0*m15 <= -1` (div_euclid(-1, 2) == -1, whereas `-1 / 2 == 0` would NOT contradict!).
        let w_floor = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 2),
                make_rep_2d(&t, 7, 14, 2),
                make_rep_2d(&t, 11, 13, 2),
            ],
            phi: w.phi.clone(),
            root: Root::Plain(vec![TreeNode::CgProof(CgProof {
                base_cuts: vec![
                    BaseCut::Total, // sum m <= 4
                    BaseCut::PencilDual(WeightedCut {
                        weight: 1,
                        cut: Cut::Block {
                            p: 2,
                            q: 2,
                            phi: vec![1, 2, 4, 8],
                        },
                    }), // -sum_rk1 - 2 sum_rk2 <= -8
                    BaseCut::SubspaceUb { sub_idx: 0 }, // m0 + m6 + m9 + m15 <= 1
                    BaseCut::SubspaceUb { sub_idx: 1 }, // m0 + m7 + m14 + m9 <= 1
                    BaseCut::SubspaceUb { sub_idx: 2 }, // m0 + m11 + m13 + m6 <= 1
                ],
                // Sum = 3m0 + m6 + m9 + m15 <= -1; div_euclid(4) gives 0 <= -1!
                // (Truncating division -1 / 4 == 0 would fail to contradict.)
                steps: vec![CgStep {
                    deps: vec![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)],
                    divisor: 4,
                }],
            })]),
        };
        let (fb, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(w_floor))).unwrap();
        verify_bytes(&t, 4, &fb).unwrap();

        // Verify `SubspaceLb`, `Lo`, and `Hi` base cuts together in one CG proof.
        let w_hi_lo = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 2),
                make_rep_2d(&t, 7, 14, 2),
                make_rep_2d(&t, 11, 13, 2),
            ],
            phi: BlockMap {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
            root: Root::Plain(vec![
                TreeNode::Branch { v: 6, k: 0 },
                TreeNode::HyperedgeCover {
                    items: vec![
                        CoverItem::Hyperedge { sub_idx: 1 },
                        CoverItem::Hyperedge { sub_idx: 2 },
                        CoverItem::Singleton { v: 9 },
                    ],
                },
                TreeNode::CgProof(CgProof {
                    base_cuts: vec![
                        BaseCut::Total,
                        BaseCut::PencilDual(WeightedCut {
                            weight: 1,
                            cut: Cut::Block {
                                p: 2,
                                q: 2,
                                phi: vec![1, 2, 4, 8],
                            },
                        }),
                        BaseCut::SubspaceUb { sub_idx: 1 }, // m0 + m7 + m14 + m9 <= 1
                        BaseCut::SubspaceUb { sub_idx: 2 }, // m0 + m11 + m13 + m6 <= 1
                        BaseCut::SubspaceLb { sub_idx: 0 }, // -sum_{not in S0} m <= -3
                        BaseCut::Lo { v: 6 },               // -m6 <= -1
                        BaseCut::Hi { v: 6 },               // m6 <= 1
                    ],
                    // 2*Total + Block + SubUb1 + SubUb2 + SubLb0 + Lo6 + Hi6:
                    // = 3m0 + m6 + m9 + m15 <= -1; div_euclid(4) => 0 <= -1!
                    steps: vec![CgStep {
                        deps: vec![(0, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)],
                        divisor: 4,
                    }],
                }),
            ]),
        };
        let (hl_b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(w_hi_lo))).unwrap();
        verify_bytes(&t, 4, &hl_b).unwrap();

        // Valid `Hi` base cut in a contradiction (`Total + Block + SubUb(1,2) + Hi(6) + Hi(9) + Hi(15)`):
        let w_hi = Witness {
            actions: vec![],
            reps: vec![
                make_rep_2d(&t, 6, 9, 3),
                make_rep_2d(&t, 7, 14, 3),
                make_rep_2d(&t, 11, 13, 3),
            ],
            phi: BlockMap {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
            root: Root::Plain(vec![TreeNode::CgProof(CgProof {
                base_cuts: vec![
                    BaseCut::Total,
                    BaseCut::PencilDual(WeightedCut {
                        weight: 1,
                        cut: Cut::Block {
                            p: 2,
                            q: 2,
                            phi: vec![1, 2, 4, 8],
                        },
                    }),
                    BaseCut::SubspaceUb { sub_idx: 1 },
                    BaseCut::SubspaceUb { sub_idx: 2 },
                    BaseCut::Hi { v: 6 },
                    BaseCut::Hi { v: 9 },
                ],
                // Row0+Row1: -sum_{rk2} m <= -4; add SubUb1(m7+m14+m9<=0)+SubUb2(m11+m13+m6<=0)
                // => -m6 -m9 + (m9+m6) <= -4 => 0 <= -4!
                steps: vec![CgStep {
                    deps: vec![(0, 1), (1, 1), (2, 1), (3, 1)],
                    divisor: 1,
                }],
            })]),
        };
        let (hi_b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(w_hi))).unwrap();
        verify_bytes(&t, 4, &hi_b).unwrap();
    }

    #[test]
    fn orbit_symmetry_round_trips_and_rejects_uncovered_rep() {
        // Diagonal 3x3x3 tensor? Needs block rank > r. Use MM 2x2x2 at cap=4 with swap action!
        // On MM 2x2x2, transpose swaps (0,1,2) -> (0,1,2) with rows swapping off-diagonal bits 1<->2!
        let t = mm(2, 2, 2);
        // Swap row indices i=0 <-> i=1 on modes 0 and 2: maps 6<->9, 7<->13, 11<->14 on axis 0.
        let swap_row = vec![0b0100, 0b1000, 0b0001, 0b0010];
        let id = vec![0b0001, 0b0010, 0b0100, 0b1000];
        let act_row = Action {
            perm: [0, 1, 2],
            rows: [swap_row.clone(), id, swap_row],
        };
        let w = Witness {
            actions: vec![act_row],
            reps: vec![
                make_rep_2d(&t, 6, 9, 2),
                make_rep_2d(&t, 7, 14, 2),
                make_rep_2d(&t, 11, 13, 2),
            ],
            phi: BlockMap {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
            // Orbits on H_phi: {6, 9}, {7, 13}, {11, 14}.
            root: Root::OrbitSymmetry {
                v_reps: vec![6, 7, 11],
                subtrees: vec![
                    vec![TreeNode::HyperedgeCover {
                        items: vec![
                            CoverItem::U1Clique { verts: vec![7, 14] },
                            CoverItem::Hyperedge { sub_idx: 2 },
                        ],
                    }],
                    vec![TreeNode::HyperedgeCover {
                        items: vec![
                            CoverItem::U1Clique { verts: vec![6, 9] },
                            CoverItem::Hyperedge { sub_idx: 2 },
                        ],
                    }],
                    vec![TreeNode::HyperedgeCover {
                        items: vec![
                            CoverItem::U1Clique { verts: vec![6, 9] },
                            CoverItem::U1Clique { verts: vec![7, 14] },
                        ],
                    }],
                ],
            },
        };
        let w_u1 = w;
        let step = Step::HyperedgeConflict(0, Box::new(w_u1.clone()));
        let (bytes, _) = encode(&t, 4, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 4, &bytes).unwrap();
        assert_eq!(decoded, step);

        // Tamper: drop rep 13 -> leaves orbit {13, 14} uncovered!
        let mut uncov = w_u1.clone();
        if let Root::OrbitSymmetry { v_reps, subtrees } = &mut uncov.root {
            v_reps.pop();
            subtrees.pop();
        }
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(uncov))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());

        // Tamper: break action symmetry.
        let mut bad_act = w_u1;
        bad_act.actions[0].rows[0][0] ^= 0b0010;
        let (b, _) = encode(&t, 4, &Step::HyperedgeConflict(0, Box::new(bad_act))).unwrap();
        assert!(verify_bytes(&t, 4, &b).is_err());
    }
}
