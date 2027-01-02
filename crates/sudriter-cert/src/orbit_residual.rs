//! Zero-trust verifier and wire codec for `OrbitResidual` (SDT v2 opcode 46).
//!
//! Pure-leaf universal lower-bound rule over `F_2` for concise binary 3-tensors
//! with oriented dimensions `a, b, c in 1..=9` across all 6 `S_3` axis
//! permutations, invariant under `GL(a) x GL(b) x GL(c)` (the optional
//! invertible `split_basis` transports the root crossed-flattening split).
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[46, perm: u8 (0..=5), payload_len: varint, payload_bytes...]`
//! where `payload_bytes` encodes:
//!   `[schema=1, a, b, c, split_p, split_basis[a], gens[3], node_count, targets[node_count]]`
//! using canonical varints, strict bounds before allocation, and exact EOF.
//!
//! No graph tables, orbit claims, branch outcomes, or solver hints are trusted:
//! everything is recomputed from the oriented tensor entries and verified
//! generators in increasing subspace dimension up to `targets[0] == cap + 1`.
use crate::{TensorF2, output_transfer::{perm_from_index, perm_index}};
use anyhow::{Context, Result, bail, ensure};
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

pub const WIRE_SCHEMA: u8 = 1;
pub const MAX_BYTES: usize = 65_536;
pub const MAX_DIM: usize = 9;
pub const MAX_CAP: usize = 40;
pub const MAX_GENS_PER_LIST: usize = 32;
pub const MAX_GROUP_SIZE: usize = 1_024;
pub const MAX_NODES: usize = 10_000;
pub const MAX_INDEX_ENTRIES: usize = 2_000_000;
pub const MAX_STAB: usize = 512;
pub const MAX_FIRST_PAIRS: usize = 4_096;
pub const MAX_LIVE_SLOTS: usize = 63;
pub const MAX_INCIDENCE_MASKS: usize = 600_000;
pub const MAX_QUEUE_LEN: usize = 5_000_000;
pub const DEFAULT_PREFIX_BUDGET: usize = 4_000_000_000;
pub const DEFAULT_RESIDUAL_BUDGET: usize = 1_200_000_000;
const FLUSH_STRIDE: usize = 4_096;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Gen {
    pub swap: bool,
    pub maps: [Vec<u16>; 3],
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub dims: [u8; 3],
    pub split_p: u8,
    pub split_basis: Vec<u16>,
    pub gens: [Vec<Gen>; 3],
    pub targets: Vec<u8>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Budgets {
    pub prefix: usize,
    pub residual: usize,
    pub incidence: usize,
    pub queue: usize,
}

impl Default for Budgets {
    fn default() -> Self {
        Self {
            prefix: DEFAULT_PREFIX_BUDGET,
            residual: DEFAULT_RESIDUAL_BUDGET,
            incidence: MAX_INCIDENCE_MASKS,
            queue: MAX_QUEUE_LEN,
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub linear: usize,
    pub inconsistent: usize,
    pub prefixes: usize,
    pub full: usize,
    pub lift: usize,
    pub nodes: usize,
    pub updates: usize,
    pub pairs: usize,
    pub distinct: usize,
    pub rows: usize,
    pub slots: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum State {
    Cut,
    Open,
    Unknown,
}

#[derive(Clone, Debug)]
pub struct Action {
    pub a: Vec<usize>,
    pub b: Vec<usize>,
    pub c: Vec<usize>,
    pub swap: bool,
}

pub struct Hints {
    pub groups: [Vec<Action>; 3],
    pub split_p: usize,
    pub split_basis: Vec<usize>,
}

pub struct Edge {
    pub swap: bool,
    pub to: usize,
    pub pull: Vec<usize>,
}

pub struct Node {
    pub base: Vec<usize>,
    pub edges: Vec<Edge>,
    pub stab: Vec<Vec<usize>>,
    pub mat: Vec<u128>,
    pub rk: Vec<usize>,
    pub flat: [usize; 3],
}

pub struct Graph {
    pub nodes: Vec<Node>,
    pub hints: Hints,
    pub b: usize,
    pub c: usize,
}

pub struct Solver {
    b: usize,
    c: usize,
    pairs: Vec<[usize; 2]>,
    masks: Vec<Vec<u64>>,
    len: usize,
    image: Vec<u128>,
    desired: Vec<u128>,
    width: usize,
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let idx = perm_index(perm)?;
    let _ = perm_from_index(idx)?;
    Ok(perm.map(usize::from))
}

#[inline]
fn bits_usize(mut x: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros() as usize;
            x &= x - 1;
            Some(i)
        }
    })
}

#[inline]
fn bits_u64(mut x: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros() as usize;
            x &= x - 1;
            Some(i)
        }
    })
}

#[inline]
pub fn ident(d: usize) -> Vec<usize> {
    (0..d).map(|i| 1usize << i).collect()
}

#[inline]
pub fn mat_rank(xs: impl IntoIterator<Item = usize>) -> usize {
    let mut piv = [0usize; 32];
    let mut r = 0usize;
    for mut x in xs {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if i >= 32 {
                break;
            }
            if piv[i] == 0 {
                piv[i] = x;
                r += 1;
                break;
            }
            x ^= piv[i];
        }
    }
    r
}

#[inline]
fn rank128(xs: impl IntoIterator<Item = u128>) -> usize {
    let mut piv = [0u128; 128];
    let mut r = 0usize;
    for mut x in xs {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if piv[i] == 0 {
                piv[i] = x;
                r += 1;
                break;
            }
            x ^= piv[i];
        }
    }
    r
}

#[inline]
fn dot(a: usize, b: usize) -> usize {
    ((a & b).count_ones() & 1) as usize
}

#[inline]
pub fn restriction(basis: &[usize], x: usize) -> usize {
    basis
        .iter()
        .enumerate()
        .fold(0usize, |v, (i, &b)| v | (dot(b, x) << i))
}

#[inline]
fn comb<T: Copy + std::ops::BitXorAssign + Default>(basis: &[T]) -> Vec<T> {
    let mut a = vec![T::default(); 1usize << basis.len()];
    for i in 1..a.len() {
        let mut x = a[i & (i - 1)];
        x ^= basis[i.trailing_zeros() as usize];
        a[i] = x;
    }
    a
}

#[inline]
fn matrows(x: u128, b: usize, c: usize) -> impl Iterator<Item = usize> {
    let mask = (1usize << c) - 1;
    (0..b).map(move |i| ((x >> (i * c)) as usize) & mask)
}

#[inline]
pub fn mrk(x: u128, b: usize, c: usize) -> usize {
    mat_rank(matrows(x, b, c))
}

#[inline]
fn trans(x: u128, b: usize, c: usize) -> u128 {
    let mut y = 0u128;
    for (i, w) in matrows(x, b, c).enumerate() {
        for j in bits_usize(w) {
            y |= 1u128 << (j * b + i);
        }
    }
    y
}

#[inline]
fn simple(b: usize, c: usize, width: usize) -> u128 {
    bits_usize(b).fold(0u128, |m, i| m | ((c as u128) << (i * width)))
}

fn packed_slices(t: &TensorF2) -> Result<Vec<u128>> {
    let [a, b, c] = t.dims;
    ensure!(
        t.dims.iter().all(|&d| (1..=MAX_DIM).contains(&d)) && b * c <= 128,
        "orbit residual dims {a}x{b}x{c} out of bounds (1..={MAX_DIM})"
    );
    t.validate()?;
    Ok((0..a)
        .map(|i| {
            (0..b).fold(0u128, |acc, j| {
                acc | ((t.bits[i * b + j] as u128) << (j * c))
            })
        })
        .collect())
}

impl Action {
    fn id(d: [usize; 3]) -> Self {
        Self {
            a: comb(&ident(d[0])),
            b: comb(&ident(d[1])),
            c: comb(&ident(d[2])),
            swap: false,
        }
    }

    pub fn from_gen(t: &TensorF2, packed: &[u128], g: &Gen, fix_a: bool) -> Result<Self> {
        let [a, b, c] = t.dims;
        if g.swap {
            ensure!(!fix_a, "orbit residual pointwise subgroup cannot swap");
            ensure!(b == c, "orbit residual swap requires b == c");
        }
        let mut basis = [Vec::new(), Vec::new(), Vec::new()];
        for mode in 0..3 {
            let n = t.dims[mode];
            ensure!(
                g.maps[mode].len() == n,
                "orbit residual generator map length mismatch on mode {mode}"
            );
            let limit = 1usize << n;
            let mut row = Vec::with_capacity(n);
            for &val in &g.maps[mode] {
                let v = usize::from(val);
                ensure!(
                    v != 0 && v < limit,
                    "orbit residual generator entry out of bounds on mode {mode}"
                );
                row.push(v);
            }
            ensure!(
                mat_rank(row.iter().copied()) == n,
                "orbit residual generator map not invertible on mode {mode}"
            );
            basis[mode] = row;
        }
        if fix_a {
            ensure!(
                basis[0] == ident(a),
                "orbit residual pointwise subgroup must fix mode 0"
            );
        }
        let a_map = comb(&basis[0]);
        let b_map = comb(&basis[1]);
        let c_map = comb(&basis[2]);
        let all = comb(packed);
        for i in 0..a {
            let mut m = all[1usize << i];
            if g.swap {
                m = trans(m, b, c);
            }
            let mut image = 0u128;
            for (j, w) in matrows(m, b, c).enumerate() {
                image ^= simple(b_map[1usize << j], c_map[w], c);
            }
            ensure!(
                all[a_map[1usize << i]] == image,
                "orbit residual invalid tensor automorphism"
            );
        }
        Ok(Self {
            a: a_map,
            b: b_map,
            c: c_map,
            swap: g.swap,
        })
    }

    fn then(&self, g: &Self) -> Self {
        let compose = |v: &[usize], w: &[usize]| v.iter().map(|&x| w[x]).collect();
        let (b, c) = if g.swap {
            (&self.c, &self.b)
        } else {
            (&self.b, &self.c)
        };
        Self {
            a: compose(&self.a, &g.a),
            b: compose(b, &g.b),
            c: compose(c, &g.c),
            swap: self.swap ^ g.swap,
        }
    }
}

impl Hints {
    pub fn build(
        t: &TensorF2,
        split_p: usize,
        split_basis: Vec<usize>,
        gens: &[Vec<Gen>; 3],
    ) -> Result<Self> {
        let [a, b, c] = t.dims;
        ensure!(
            t.dims.iter().all(|&d| (1..=MAX_DIM).contains(&d)),
            "orbit residual dims {a}x{b}x{c} out of bounds (1..={MAX_DIM})"
        );
        ensure!(
            split_p >= 1 && split_p <= a && a % split_p == 0,
            "orbit residual split_p={split_p} must be a positive divisor of a={a}"
        );
        ensure!(
            split_basis.len() == a
                && split_basis.iter().all(|&v| v != 0 && v < (1usize << a))
                && mat_rank(split_basis.iter().copied()) == a,
            "orbit residual invalid split_basis"
        );
        let packed = packed_slices(t)?;
        let mut groups: [Vec<Action>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        for g_idx in 0..3 {
            ensure!(
                gens[g_idx].len() <= MAX_GENS_PER_LIST,
                "orbit residual too many generators in list {g_idx}"
            );
            let mut checked = Vec::with_capacity(gens[g_idx].len());
            for raw_gen in &gens[g_idx] {
                checked.push(Action::from_gen(t, &packed, raw_gen, g_idx == 2)?);
            }
            let mut list = vec![Action::id(t.dims)];
            let mut seen: HashSet<(bool, Vec<usize>, Vec<usize>)> = HashSet::new();
            let make_key = |act: &Action| {
                if g_idx == 2 {
                    (false, act.b.clone(), act.c.clone())
                } else {
                    (act.swap, act.a.clone(), Vec::new())
                }
            };
            seen.insert(make_key(&list[0]));
            let mut i = 0usize;
            while i < list.len() {
                for genr in checked.iter().filter(|x| !x.swap) {
                    let h = list[i].then(genr);
                    if seen.insert(make_key(&h)) {
                        ensure!(
                            list.len() < MAX_GROUP_SIZE,
                            "orbit residual group {g_idx} exceeds {MAX_GROUP_SIZE}"
                        );
                        list.push(h);
                    }
                }
                i += 1;
            }
            let base_len = list.len();
            for s in checked.iter().filter(|x| x.swap) {
                for j in 0..base_len {
                    let h = s.then(&list[j]);
                    if seen.insert(make_key(&h)) {
                        ensure!(
                            list.len() < MAX_GROUP_SIZE,
                            "orbit residual group {g_idx} exceeds {MAX_GROUP_SIZE}"
                        );
                        list.push(h);
                    }
                }
            }
            groups[g_idx] = list;
        }
        Ok(Self {
            groups,
            split_p,
            split_basis,
        })
    }

    pub fn from_witness(t: &TensorF2, w: &Witness) -> Result<Self> {
        let split_basis = w.split_basis.iter().map(|&v| usize::from(v)).collect();
        Self::build(t, usize::from(w.split_p), split_basis, &w.gens)
    }
}

fn subspace_key(basis: impl Iterator<Item = usize>) -> u128 {
    let mut p = [0usize; MAX_DIM];
    for mut x in basis {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if i >= MAX_DIM {
                break;
            }
            if p[i] == 0 {
                p[i] = x;
                break;
            }
            x ^= p[i];
        }
    }
    for i in (0..MAX_DIM).rev() {
        if p[i] != 0 {
            for j in 0..i {
                if (p[j] >> i) & 1 != 0 {
                    p[j] ^= p[i];
                }
            }
        }
    }
    p.iter().fold(0u128, |k, &x| (k << MAX_DIM) | x as u128)
}

impl Graph {
    pub fn build(t: &TensorF2, hints: Hints) -> Result<Self> {
        let [a, b, c] = t.dims;
        let whole = comb(&packed_slices(t)?);
        let left = &hints.groups[0];
        let right = &hints.groups[1];
        let mut inv = Vec::with_capacity(right.len());
        let space_len = 1usize << a;
        for g in right {
            let mut x = vec![usize::MAX; space_len];
            for (i, &j) in g.a.iter().enumerate() {
                ensure!(
                    j < space_len && x[j] == usize::MAX,
                    "orbit residual right action not bijective"
                );
                x[j] = i;
            }
            inv.push(x);
        }
        let mut index: HashMap<u128, Vec<(usize, usize)>> = HashMap::new();
        let mut index_entries = 0usize;
        let mut bases: Vec<Vec<usize>> = Vec::new();
        let mut nodes: Vec<Node> = Vec::new();

        let add_node = |base: Vec<usize>,
                        bases: &mut Vec<Vec<usize>>,
                        idx: &mut HashMap<u128, Vec<(usize, usize)>>,
                        entries: &mut usize|
         -> Result<usize> {
            ensure!(
                bases.len() + 1 < MAX_NODES,
                "orbit residual restriction graph exceeds {MAX_NODES} nodes"
            );
            let id = bases.len();
            *entries = entries
                .checked_add(left.len())
                .context("orbit residual index entry overflow")?;
            ensure!(
                *entries <= MAX_INDEX_ENTRIES,
                "orbit residual index entries exceed {MAX_INDEX_ENTRIES}"
            );
            for (j, h) in left.iter().enumerate() {
                let k = subspace_key(base.iter().map(|&x| h.a[x]));
                idx.entry(k).or_default().push((id, j));
            }
            bases.push(base);
            Ok(id)
        };

        add_node(ident(a), &mut bases, &mut index, &mut index_entries)?;
        let mut i = 0usize;
        while i < bases.len() {
            let base = bases[i].clone();
            let d = base.len();
            let span = comb(&base);
            let mut coord = vec![usize::MAX; space_len];
            for (j, &x) in span.iter().enumerate() {
                coord[x] = j;
            }
            let pull = |v: &[usize], l: usize, r: usize| -> Result<Vec<usize>> {
                let mut basis = Vec::with_capacity(v.len());
                for &x in v {
                    let mapped = inv[r][left[l].a[x]];
                    let idx_c = coord[mapped];
                    ensure!(
                        idx_c < (1usize << d),
                        "orbit residual pulled vector outside parent span"
                    );
                    basis.push(idx_c);
                }
                ensure!(
                    mat_rank(basis.iter().copied()) == v.len(),
                    "orbit residual embedding rank mismatch"
                );
                Ok((0..1usize << d)
                    .map(|x| restriction(&basis, x))
                    .collect())
            };

            let mut stab = Vec::new();
            if d >= 3 && d < a {
                let mut seen_stab: HashSet<Vec<usize>> = HashSet::new();
                'stab_loop: for (r, h) in right.iter().enumerate() {
                    let k = subspace_key(base.iter().map(|&x| h.a[x]));
                    if let Some(matches) = index.get(&k) {
                        for &(to, l) in matches {
                            ensure!(to == i, "orbit residual stabilizer node mismatch");
                            let p = pull(&base, l, r)?;
                            if seen_stab.insert(p.clone()) {
                                stab.push(p);
                                if stab.len() >= MAX_STAB {
                                    break 'stab_loop;
                                }
                            }
                        }
                    }
                }
            }

            let mut edges = Vec::with_capacity(1usize << d);
            edges.push(Edge {
                swap: false,
                to: i,
                pull: Vec::new(),
            });
            for x in 1..1usize << d {
                let pivot = x.trailing_zeros() as usize;
                let sub: Vec<usize> = (0..d)
                    .filter(|&j| j != pivot)
                    .map(|j| base[j] ^ (base[pivot] * ((x >> j) & 1)))
                    .collect();
                let found = right.iter().enumerate().find_map(|(r, h)| {
                    index
                        .get(&subspace_key(sub.iter().map(|&v| h.a[v])))
                        .map(|m| (m[0].0, m[0].1, r))
                });
                let (to, l, r) = match found {
                    Some(hit) => hit,
                    None => (
                        add_node(sub, &mut bases, &mut index, &mut index_entries)?,
                        0,
                        0,
                    ),
                };
                ensure!(
                    bases[to].len() + 1 == d,
                    "orbit residual edge dimension drop != 1"
                );
                let p = pull(&bases[to], l, r)?;
                ensure!(p[x] == 0, "orbit residual edge fails to annihilate label");
                edges.push(Edge {
                    swap: left[l].swap ^ right[r].swap,
                    to,
                    pull: p,
                });
            }

            let mat: Vec<u128> = span.iter().map(|&v| whole[v]).collect();
            let rk: Vec<usize> = mat.iter().map(|&m| mrk(m, b, c)).collect();
            let slices: Vec<u128> = base.iter().map(|&v| whole[v]).collect();
            let flat = [
                rank128(slices.iter().copied()),
                mat_rank(slices.iter().flat_map(|&m| matrows(trans(m, b, c), c, b))),
                mat_rank(slices.iter().flat_map(|&m| matrows(m, b, c))),
            ];
            nodes.push(Node {
                base,
                edges,
                stab,
                mat,
                rk,
                flat,
            });
            i += 1;
        }
        Ok(Self { nodes, hints, b, c })
    }

    pub fn elementary(&self, i: usize, low: &[usize]) -> Result<usize> {
        let n = &self.nodes[i];
        let mut z = n.flat[0].max(n.flat[1]).max(n.flat[2]);
        for e in &n.edges[1..] {
            let mut f = self.nodes[e.to].flat;
            if e.swap {
                f.swap(1, 2);
            }
            let d1 = n.flat[1]
                .checked_sub(f[1])
                .context("orbit residual child support exceeds parent (mode 1)")?;
            let d2 = n.flat[2]
                .checked_sub(f[2])
                .context("orbit residual child support exceeds parent (mode 2)")?;
            z = z.max(low[e.to].saturating_add(d1.max(d2)));
        }
        if n.base.len() == 2 {
            // Shared outputs in two singular pencil slices.
            let shared = |a: u128, b: u128, k: usize, w: usize| {
                let image = |m: u128| comb(&matrows(m, k, w).collect::<Vec<_>>());
                let (m, v) = (image(a), image(b));
                let p: Vec<usize> = (1..1usize << k).filter(|&j| m[j] == 0).map(|j| v[j]).collect();
                let q: Vec<usize> = (1..1usize << k).filter(|&j| v[j] == 0).map(|j| m[j]).collect();
                let rp = mat_rank(p.iter().copied());
                let rq = mat_rank(q.iter().copied());
                let ru = mat_rank(p.into_iter().chain(q));
                rp + rq - ru
            };
            let (a, b) = (n.mat[1], n.mat[2]);
            let h = shared(a, b, self.b, self.c)
                + shared(
                    trans(a, self.b, self.c),
                    trans(b, self.b, self.c),
                    self.c,
                    self.b,
                );
            let sum: usize = n.rk.iter().sum();
            z = z.max(sum.saturating_add(h).div_ceil(2));
        }
        if n.base.len() == 2 && self.b == self.c {
            for j in 1..4 {
                if n.rk[j] == self.b {
                    let m = n.mat[j];
                    let mut p = [0usize; MAX_DIM];
                    let mut q = [0usize; MAX_DIM];
                    for (k, mut x) in matrows(m, self.b, self.c).enumerate() {
                        let mut y = 1usize << k;
                        while x != 0 {
                            let h = x.trailing_zeros() as usize;
                            ensure!(h < MAX_DIM, "orbit residual pivot overflow");
                            if p[h] == 0 {
                                p[h] = x;
                                q[h] = y;
                                break;
                            }
                            x ^= p[h];
                            y ^= q[h];
                        }
                    }
                    for k in 1..4 {
                        if k != j {
                            let v = comb(&matrows(n.mat[k], self.b, self.c).collect::<Vec<_>>());
                            let mut rows_sq = Vec::with_capacity(self.b);
                            for mut x in matrows(n.mat[k], self.b, self.c) {
                                let mut y = 0usize;
                                while x != 0 {
                                    let h = x.trailing_zeros() as usize;
                                    ensure!(
                                        h < MAX_DIM && p[h] != 0,
                                        "orbit residual singular invertible slice"
                                    );
                                    x ^= p[h];
                                    y ^= q[h];
                                }
                                rows_sq.push(v[y]);
                            }
                            let square = mat_rank(rows_sq);
                            z = z.max((self.b + n.rk[k]).saturating_sub(square));
                        }
                    }
                }
            }
        }
        Ok(z)
    }

    pub fn split_test(&self, r: usize, low: &[usize]) -> (usize, usize) {
        let n = &self.nodes[0];
        let p = self.hints.split_p;
        let q = n.base.len() / p;
        let sb = &self.hints.split_basis;
        let mut weights = Vec::new();
        for x in 1..n.edges.len() {
            let cnt = r.saturating_sub(low[n.edges[x].to]);
            if cnt > 0 {
                let x_mapped = restriction(sb, x);
                let w = mrk(x_mapped as u128, p, q);
                weights.extend(std::iter::repeat_n(w, cnt));
            }
        }
        weights.sort_unstable_by(|a, b| b.cmp(a));
        let transformed: Vec<u128> = sb
            .iter()
            .map(|&mask| {
                bits_usize(mask).fold(0u128, |acc, idx| acc ^ n.mat[1usize << idx])
            })
            .collect();
        let c_mask = (1u128 << self.c) - 1;
        let sr = rank128((0..p * self.b).map(|k| {
            let mut row = 0u128;
            let u = k / self.b;
            let v = k % self.b;
            for j in 0..q {
                row |= ((transformed[u * q + j] >> (v * self.c)) & c_mask) << (j * self.c);
            }
            row
        }));
        (sr, weights.iter().take(r).sum())
    }

    pub fn cheap(&self, i: usize, r: usize, low: &[usize]) -> bool {
        let n = &self.nodes[i];
        let counts: Vec<usize> = n
            .edges
            .iter()
            .map(|e| r.saturating_sub(low[e.to]))
            .collect();
        if counts[1..].iter().sum::<usize>() < r {
            return true;
        }
        for y in 1..n.mat.len() {
            let active: usize = (1..counts.len())
                .filter(|&x| dot(x, y) != 0)
                .map(|x| counts[x])
                .sum();
            if active < n.rk[y] {
                return true;
            }
        }
        i == 0 && {
            let (required, available) = self.split_test(r, low);
            required > available
        }
    }
}

impl Solver {
    pub fn shape(&self) -> (usize, usize) {
        (self.pairs.len(), self.width)
    }

    pub fn build(g: &Graph) -> Result<Self> {
        let (b, c) = (g.b, g.c);
        let mut pairs = Vec::new();
        for x in 1..1usize << b {
            for y in 1..1usize << c {
                if g.hints.groups[2]
                    .iter()
                    .all(|h| (x, y) <= (h.b[x], h.c[y]))
                {
                    ensure!(
                        pairs.len() < MAX_FIRST_PAIRS,
                        "orbit residual first-pair representatives exceed {MAX_FIRST_PAIRS}"
                    );
                    pairs.push([x, y]);
                }
            }
        }
        ensure!(
            !pairs.is_empty(),
            "orbit residual empty first-pair representative table"
        );
        let len = pairs.len().div_ceil(64);
        let a_dim = g.nodes[0].base.len();
        let mut masks = vec![vec![0u64; len]; (1usize << a_dim) * 2];
        for (a, &m) in g.nodes[0].mat.iter().enumerate() {
            let r = g.nodes[0].rk[a];
            for (j, &[x, y]) in pairs.iter().enumerate() {
                let s = mrk(m ^ simple(x, y, c), b, c);
                for e in 0..2 {
                    if s < r + e {
                        masks[2 * a + e][j / 64] |= 1u64 << (j % 64);
                    }
                }
            }
        }
        // Coinvariant quotient (B x C) / <h v - v : h in H, v in B x C>.
        let mut piv = [0u128; 128];
        let reduce = |mut v: u128, base: &[u128; 128]| {
            let mut rem = 0u128;
            while v != 0 {
                let k = v.trailing_zeros() as usize;
                if base[k] == 0 {
                    rem |= 1u128 << k;
                    v &= v - 1;
                } else {
                    v ^= base[k];
                }
            }
            rem
        };
        for h in &g.hints.groups[2] {
            for i in 0..b {
                for j in 0..c {
                    let v = reduce(
                        simple(h.b[1usize << i], h.c[1usize << j], c) ^ (1u128 << (i * c + j)),
                        &piv,
                    );
                    if v != 0 {
                        piv[v.trailing_zeros() as usize] = v;
                    }
                }
            }
        }
        let columns: Vec<usize> = (0..b * c)
            .filter(|&j| piv[j] == 0)
            .take(128 / a_dim)
            .collect();
        let width = columns.len();
        let code = |m: u128| {
            let v = reduce(m, &piv);
            columns
                .iter()
                .enumerate()
                .fold(0u128, |t, (i, &j)| t | (((v >> j) & 1) << i))
        };
        let image = pairs
            .iter()
            .map(|&[x, y]| code(simple(x, y, c)))
            .collect();
        let desired = g
            .nodes
            .iter()
            .map(|n| {
                (0..n.base.len())
                    .fold(0u128, |v, j| v | (code(n.mat[1usize << j]) << (width * j)))
            })
            .collect();
        Ok(Self {
            b,
            c,
            pairs,
            masks,
            len,
            image,
            desired,
            width,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn solve(
        &self,
        n: &Node,
        id: usize,
        list: &[usize],
        residual_limit: usize,
        shared_residual: &AtomicUsize,
        abort: &AtomicBool,
        external_abort: Option<&AtomicBool>,
        deadline: Option<Instant>,
        ws: &mut WorkerState,
    ) -> State {
        let mut tight = [0usize; 512];
        let mut num = 0usize;
        for y in 1..n.mat.len() {
            let w: usize = list.iter().map(|&x| dot(x, y)).sum();
            if w < n.rk[y] {
                return State::Cut;
            }
            if w - n.rk[y] < 2 {
                tight[num] = 2 * y + (w - n.rk[y]);
                num += 1;
            }
        }
        if list.is_empty() {
            return State::Open;
        }
        if list.len() > MAX_CAP || self.len > 64 || self.len == 0 {
            return State::Unknown;
        }
        let mut allowed = [[0u64; 64]; MAX_CAP];
        let mut best = usize::MAX;
        let mut pick = 0usize;
        let mut tmp = [0u64; 64];
        let mut opts = [0u64; 64];
        let ambient = comb(&n.base);
        for j in 0..list.len() {
            let x = list[j];
            if j > 0 && x == list[j - 1] {
                continue;
            }
            let p = list[j..].iter().take_while(|&&v| v == x).count();
            tmp[..self.len].fill(!0u64);
            tmp[self.len - 1] >>= self.len * 64 - self.pairs.len();
            for &a in &tight[..num] {
                if dot(x, a >> 1) == 0 {
                    continue;
                }
                let layer = &self.masks[2 * ambient[a >> 1] + (a & 1)];
                for (m, &u) in tmp.iter_mut().zip(layer) {
                    *m &= u;
                }
            }
            allowed[j] = tmp;
            if p > 1 {
                if p > self.b {
                    return State::Cut;
                }
                let bound = 1usize << (self.b + 1 - p);
                let max = self.pairs.partition_point(|v| v[0] < bound);
                if max < self.len * 64 {
                    tmp[max / 64] &= (1u64 << (max % 64)) - 1;
                    tmp[max / 64 + 1..self.len].fill(0);
                }
            }
            let count: usize = tmp[..self.len]
                .iter()
                .map(|v| v.count_ones() as usize)
                .sum();
            if count == 0 {
                return State::Cut;
            }
            if count < best {
                best = count;
                pick = j;
                opts = tmp;
            }
        }
        if self.width != 0 && best <= 6 {
            ws.st.linear += 1;
            // Joint coinvariant-quotient affine test (eq. 1).
            let mut rhs = self.desired[id];
            let mut sys = [0u128; 128];
            let lift =
                |x: usize, a: u128| bits_usize(x).fold(0u128, |v, j| v | (a << (j * self.width)));
            for (j, &x) in list.iter().enumerate() {
                if j > 0 && x == list[j - 1] {
                    continue;
                }
                let count = list[j..].iter().take_while(|&&a| a == x).count();
                let mut base = None;
                let mut added = 0usize;
                'mask: for (k, &word) in allowed[j][..self.len].iter().enumerate() {
                    for l in bits_u64(word) {
                        let v = self.image[k * 64 + l];
                        let Some(b0) = base else {
                            base = Some(v);
                            if count & 1 == 1 {
                                rhs ^= lift(x, v);
                            }
                            continue;
                        };
                        let mut col = lift(x, v ^ b0);
                        while col != 0 {
                            let a = col.trailing_zeros() as usize;
                            if sys[a] == 0 {
                                sys[a] = col;
                                added += 1;
                                if added == self.width {
                                    break 'mask;
                                }
                                break;
                            }
                            col ^= sys[a];
                        }
                    }
                }
            }
            while rhs != 0 {
                let a = rhs.trailing_zeros() as usize;
                if sys[a] == 0 {
                    ws.st.inconsistent += 1;
                    return State::Cut;
                }
                rhs ^= sys[a];
            }
        }
        let mut v = list.to_vec();
        let x = v.remove(pick);
        let mut mats = n.mat.clone();
        for (i, &w) in opts[..self.len].iter().enumerate() {
            for offset in bits_u64(w) {
                let [bf, cf] = self.pairs[i * 64 + offset];
                let m = simple(bf, cf, self.c);
                ws.st.pairs += 1;
                for y in 1..mats.len() {
                    if dot(y, x) == 1 {
                        mats[y] = n.mat[y] ^ m;
                    }
                }
                let res = self.descend(
                    &mut mats,
                    &mut v,
                    residual_limit,
                    shared_residual,
                    abort,
                    external_abort,
                    deadline,
                    ws,
                );
                if !matches!(res, State::Cut) {
                    return res;
                }
            }
        }
        State::Cut
    }

    #[allow(clippy::too_many_arguments)]
    fn descend(
        &self,
        mats: &mut [u128],
        v: &mut Vec<usize>,
        residual_limit: usize,
        shared_residual: &AtomicUsize,
        abort: &AtomicBool,
        external_abort: Option<&AtomicBool>,
        deadline: Option<Instant>,
        ws: &mut WorkerState,
    ) -> State {
        ws.st.nodes += 1;
        if ws.st.nodes > residual_limit {
            abort.store(true, Relaxed);
            return State::Unknown;
        }
        if ws.st.nodes & (FLUSH_STRIDE - 1) == 0 {
            if abort.load(Relaxed)
                || external_abort.is_some_and(|f| f.load(Relaxed))
                || deadline.is_some_and(|d| Instant::now() >= d)
            {
                abort.store(true, Relaxed);
                return State::Unknown;
            }
            let delta = ws.st.nodes - ws.flushed_residual;
            ws.flushed_residual = ws.st.nodes;
            let prev = shared_residual.fetch_add(delta, Relaxed);
            if prev.saturating_add(delta) > residual_limit {
                abort.store(true, Relaxed);
                return State::Unknown;
            }
        }
        if v.is_empty() {
            return if mats.iter().all(|&m| m == 0) {
                State::Open
            } else {
                State::Cut
            };
        }
        let mut tight = [0usize; 512];
        let mut nt = 0usize;
        let mut counts = [0usize; 512];
        for &x in v.iter() {
            counts[x] += 1;
        }
        let mut cost = [0usize; 512];
        for y in 1..mats.len() {
            let w: usize = v.iter().map(|&x| dot(x, y)).sum();
            let r = mrk(mats[y], self.b, self.c);
            if r > w {
                return State::Cut;
            }
            if w - r < 2 {
                cost[y] = if r == w {
                    2 * (self.b + self.c + 1 - 2 * r)
                } else {
                    1
                };
                tight[nt] = 2 * y + (w - r);
                nt += 1;
            }
        }
        let mut score = 0usize;
        let mut pick = 0usize;
        for (j, &x) in v.iter().enumerate() {
            if j > 0 && x == v[j - 1] {
                continue;
            }
            let mut sc = 0usize;
            for &a in &tight[..nt] {
                if dot(x, a >> 1) != 0 {
                    sc += cost[a >> 1];
                }
            }
            if sc > score {
                score = sc;
                pick = j;
            }
        }
        let x = v.remove(pick);
        let p = counts[x];
        if p > self.b || p > self.c {
            v.insert(pick, x);
            return State::Cut;
        }
        let mut ysys = Vec::new();
        let mut domain = Lin::default();
        let mut cod = Lin::default();
        for &a in &tight[..nt] {
            if dot(x, a >> 1) == 0 {
                continue;
            }
            let m = mats[a >> 1];
            let sy = System::new(m, self.b, self.c);
            if a & 1 == 0 {
                for &u in &sy.left[..sy.nl] {
                    domain.add(u, 0);
                }
                for &u in &sy.right[..sy.nr] {
                    cod.add(u, 0);
                }
                if domain.rank + p > self.b || cod.rank + p > self.c {
                    v.insert(pick, x);
                    return State::Cut;
                }
            }
            ysys.push((sy, a & 1 == 0));
        }
        let (l_basis, _) = domain.basis(self.b);
        let dim = self.b - domain.rank + 1 - p;
        'next: for u in comb(&l_basis[..dim]).into_iter().skip(1) {
            let mut eq = cod;
            for (s, must) in &ysys {
                if *must {
                    let Some(pre) = s.inv(u) else {
                        v.insert(pick, x);
                        return State::Unknown;
                    };
                    if !eq.add(pre, 1) {
                        continue 'next;
                    }
                } else if s.left[..s.nl].iter().any(|&a| dot(a, u) == 1) {
                    for &w in &s.right[..s.nr] {
                        if !eq.add(w, 0) {
                            continue 'next;
                        }
                    }
                }
                if eq.rank + p > self.c + 1 {
                    continue 'next;
                }
            }
            let (r_basis, free) = eq.basis(self.c);
            for w in comb(&r_basis[..self.c - eq.rank]) {
                let cf = w ^ free;
                if cf == 0 {
                    continue;
                }
                let m = simple(u, cf, self.c);
                ws.st.updates += 1;
                for y in 1..mats.len() {
                    if dot(x, y) == 1 {
                        mats[y] ^= m;
                    }
                }
                let res = self.descend(
                    mats,
                    v,
                    residual_limit,
                    shared_residual,
                    abort,
                    external_abort,
                    deadline,
                    ws,
                );
                if !matches!(res, State::Cut) {
                    return res;
                }
                for y in 1..mats.len() {
                    if dot(x, y) == 1 {
                        mats[y] ^= m;
                    }
                }
            }
        }
        v.insert(pick, x);
        State::Cut
    }
}

#[derive(Clone, Copy, Default)]
struct Lin {
    p: [usize; MAX_DIM],
    z: [usize; MAX_DIM],
    rank: usize,
}

impl Lin {
    fn add(&mut self, mut x: usize, mut b: usize) -> bool {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if i >= MAX_DIM {
                return false;
            }
            if self.p[i] == 0 {
                self.p[i] = x;
                self.z[i] = b;
                self.rank += 1;
                return true;
            }
            x ^= self.p[i];
            b ^= self.z[i];
        }
        b == 0
    }

    fn solve(&self, n: usize, mut x: usize, aff: usize) -> usize {
        for j in (0..n).rev() {
            x ^= (dot(x, self.p[j]) ^ (aff & self.z[j])) << j;
        }
        x
    }

    fn basis(&self, n: usize) -> ([usize; MAX_DIM], usize) {
        let mut a = [0usize; MAX_DIM];
        let mut s = 0usize;
        for j in 0..n {
            if self.p[j] == 0 {
                a[s] = self.solve(n, 1usize << j, 0);
                s += 1;
            }
        }
        (a, self.solve(n, 0, 1))
    }
}

struct System {
    left: [usize; MAX_DIM],
    nl: usize,
    right: [usize; MAX_DIM],
    nr: usize,
    s: [usize; MAX_DIM],
    m: Lin,
    b: usize,
}

impl System {
    fn new(x: u128, b: usize, c: usize) -> Self {
        let mut m = Lin::default();
        let mut s = [0usize; MAX_DIM];
        let mut left = [0usize; MAX_DIM];
        let mut nl = 0usize;
        for (j, mut z) in matrows(trans(x, b, c), c, b).enumerate() {
            let mut u = 1usize << j;
            while z != 0 {
                let i = z.trailing_zeros() as usize;
                if m.p[i] == 0 {
                    m.add(z, 0);
                    s[i] = u;
                    break;
                }
                z ^= m.p[i];
                u ^= s[i];
            }
            if z == 0 {
                left[nl] = u;
                nl += 1;
            }
        }
        let (k, _) = m.basis(b);
        let nr = b - m.rank;
        Self {
            left: k,
            nl: nr,
            right: left,
            nr: nl,
            s,
            m,
            b,
        }
    }

    fn inv(&self, mut u: usize) -> Option<usize> {
        let mut out = 0usize;
        while u != 0 {
            let i = u.trailing_zeros() as usize;
            if i >= self.b || self.m.p[i] == 0 {
                return None;
            }
            out ^= self.s[i];
            u ^= self.m.p[i];
        }
        Some(out)
    }
}

#[derive(Clone, Copy)]
struct LateRow {
    m: u64,
    cap: u32,
}

struct BitBlock {
    union: u64,
    col: Vec<u64>,
    masks: [u64; 64],
}

impl BitBlock {
    fn from_masks(j: usize, chunk: &[u64]) -> Self {
        let mut col = vec![0u64; j];
        let mut masks = [0u64; 64];
        let mut union = 0u64;
        let high_mask = if j + 1 >= 64 { 0u64 } else { !0u64 << (j + 1) };
        let low_mask = (1u64 << j) - 1;
        for (t, &m) in chunk.iter().enumerate() {
            let hi = m & high_mask;
            masks[t] = hi;
            union |= hi;
            for h in bits_u64(m & low_mask) {
                col[h] |= 1u64 << t;
            }
        }
        Self { union, col, masks }
    }
}

struct EarlySet {
    raw: Vec<u64>,
    blocks: Vec<BitBlock>,
}

impl EarlySet {
    fn build(j: usize, mut v: Vec<u64>) -> Self {
        v.sort_unstable();
        if v.len() <= 8 {
            return Self {
                raw: v,
                blocks: Vec::new(),
            };
        }
        let blocks = v.chunks(64).map(|ch| BitBlock::from_masks(j, ch)).collect();
        Self {
            raw: Vec::new(),
            blocks,
        }
    }

    #[inline(always)]
    fn apply(&self, sbits: &[usize], sel: u64, cap: u32, rem: &mut u64) {
        if *rem == 0 {
            return;
        }
        if !self.raw.is_empty() {
            let cur = *rem;
            let mut hit = 0u64;
            for &m in &self.raw {
                if (m & cur) == 0 {
                    continue;
                }
                let mut t = m & sel;
                let triggered = match cap {
                    3 => (t & t.wrapping_sub(1)) != 0,
                    4 => {
                        t &= t.wrapping_sub(1);
                        (t & t.wrapping_sub(1)) != 0
                    }
                    5 => {
                        t &= t.wrapping_sub(1);
                        t &= t.wrapping_sub(1);
                        (t & t.wrapping_sub(1)) != 0
                    }
                    _ => t.count_ones() >= cap - 1,
                };
                hit |= m & (triggered as u64).wrapping_neg();
            }
            *rem &= !hit;
            return;
        }
        match cap {
            3 => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s2;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
            4 => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    let mut s3 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s3 |= s2 & x;
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s3;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
            5 => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    let mut s3 = 0u64;
                    let mut s4 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s4 |= s3 & x;
                        s3 |= s2 & x;
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s4;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
            6 => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    let mut s3 = 0u64;
                    let mut s4 = 0u64;
                    let mut s5 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s5 |= s4 & x;
                        s4 |= s3 & x;
                        s3 |= s2 & x;
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s5;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
            7 => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    let mut s3 = 0u64;
                    let mut s4 = 0u64;
                    let mut s5 = 0u64;
                    let mut s6 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s6 |= s5 & x;
                        s5 |= s4 & x;
                        s4 |= s3 & x;
                        s3 |= s2 & x;
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s6;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
            _ => {
                for blk in &self.blocks {
                    if (blk.union & *rem) == 0 {
                        continue;
                    }
                    let mut s1 = 0u64;
                    let mut s2 = 0u64;
                    let mut s3 = 0u64;
                    let mut s4 = 0u64;
                    let mut s5 = 0u64;
                    let mut s6 = 0u64;
                    let mut s7 = 0u64;
                    for &h in sbits {
                        let x = blk.col[h];
                        s7 |= s6 & x;
                        s6 |= s5 & x;
                        s5 |= s4 & x;
                        s4 |= s3 & x;
                        s3 |= s2 & x;
                        s2 |= s1 & x;
                        s1 |= x;
                    }
                    let mut fired = s7;
                    while fired != 0 {
                        let t = fired.trailing_zeros() as usize;
                        fired &= fired - 1;
                        *rem &= !blk.masks[t];
                    }
                }
            }
        }
    }
}

struct SharedProfile<'a> {
    g: &'a Graph,
    i: usize,
    r: usize,
    x: Vec<usize>,
    first: Vec<u64>,
    perms: Vec<Vec<u64>>,
    inverse: Vec<Vec<u64>>,
    ban1: Vec<u64>,
    pair_ban: Vec<Vec<u64>>,
    early3: Vec<EarlySet>,
    early4: Vec<EarlySet>,
    early5: Vec<EarlySet>,
    early6: Vec<EarlySet>,
    early7: Vec<EarlySet>,
    early8: Vec<EarlySet>,
    late: Vec<LateRow>,
    budgets: &'a Budgets,
    solver: &'a Solver,
    shared_prefixes: AtomicUsize,
    shared_residual: AtomicUsize,
    abort: AtomicBool,
    external_abort: Option<&'a AtomicBool>,
    deadline: Option<Instant>,
}

struct WorkerState {
    st: Stats,
    flushed_prefixes: usize,
    flushed_residual: usize,
    last_late: usize,
}

impl WorkerState {
    fn new() -> Self {
        Self {
            st: Stats::default(),
            flushed_prefixes: 0,
            flushed_residual: 0,
            last_late: 0,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect(
    g: &Graph,
    low: &[usize],
    i: usize,
    r: usize,
    x: &[usize],
    map: &mut HashMap<u64, u32>,
    m: u64,
    start: usize,
    incidence_limit: usize,
    external_abort: Option<&AtomicBool>,
    deadline: Option<Instant>,
) -> bool {
    if external_abort.is_some_and(|f| f.load(Relaxed))
        || deadline.is_some_and(|d| Instant::now() >= d)
    {
        return false;
    }
    for j in start..x.len() {
        let a = x[j];
        if a == 0 {
            continue;
        }
        let e = &g.nodes[i].edges[a];
        let cap = r.saturating_sub(low[e.to]);
        if cap >= r {
            continue;
        }
        let mut next = m;
        let mut y = [0usize; MAX_LIVE_SLOTS];
        let mut good = true;
        for (k, &b) in x.iter().enumerate() {
            y[k] = e.pull[b];
            if b == a {
                if k < j {
                    good = false;
                    break;
                }
                next |= 1u64 << k;
            }
        }
        if !good {
            continue;
        }
        if next.count_ones() > cap as u32 {
            if !map.contains_key(&next) && map.len() >= incidence_limit {
                return false;
            }
            map.entry(next)
                .and_modify(|v| *v = (*v).min(cap as u32))
                .or_insert(cap as u32);
        }
        if !collect(
            g,
            low,
            e.to,
            r,
            &y[..x.len()],
            map,
            next,
            j + 1,
            incidence_limit,
            external_abort,
            deadline,
        ) {
            return false;
        }
    }
    true
}

impl SharedProfile<'_> {
    fn visit(
        &self,
        ws: &mut WorkerState,
        sel: u64,
        mut live: u64,
        k: usize,
        stop_k: usize,
        mut queue: Option<&mut Vec<(u64, u64)>>,
    ) -> State {
        ws.st.prefixes += 1;
        if ws.st.prefixes > self.budgets.prefix {
            self.abort.store(true, Relaxed);
            return State::Unknown;
        }
        if ws.st.prefixes & (FLUSH_STRIDE - 1) == 0 {
            if self.abort.load(Relaxed)
                || self.external_abort.is_some_and(|f| f.load(Relaxed))
                || self.deadline.is_some_and(|d| Instant::now() >= d)
            {
                self.abort.store(true, Relaxed);
                return State::Unknown;
            }
            let delta = ws.st.prefixes - ws.flushed_prefixes;
            ws.flushed_prefixes = ws.st.prefixes;
            let prev = self.shared_prefixes.fetch_add(delta, Relaxed);
            if prev.saturating_add(delta) > self.budgets.prefix {
                self.abort.store(true, Relaxed);
                return State::Unknown;
            }
        }
        let need = (self.r - k) as u32;
        if need == 0 {
            ws.st.full += 1;
            if let Some(a) = self.late.get(ws.last_late)
                && (a.m & sel).count_ones() > a.cap
            {
                return State::Cut;
            }
            for (idx, a) in self.late.iter().enumerate() {
                if (a.m & sel).count_ones() > a.cap {
                    ws.last_late = idx;
                    return State::Cut;
                }
            }
            let mut slots = [0usize; MAX_CAP];
            for (idx, j) in bits_u64(sel).enumerate() {
                slots[idx] = self.x[j];
            }
            ws.st.lift += 1;
            return self.solver.solve(
                &self.g.nodes[self.i],
                self.i,
                &slots[..self.r],
                self.budgets.residual,
                &self.shared_residual,
                &self.abort,
                self.external_abort,
                self.deadline,
                ws,
            );
        }
        let stab_depth = if self.x.len() >= 40 { 10 } else { 6 };
        let mut sbits = [0usize; MAX_CAP];
        let mut s_len = 0usize;
        if k > 0 && (k < stab_depth || need > 1) {
            for h in bits_u64(sel) {
                sbits[s_len] = h;
                s_len += 1;
            }
        }
        let sbits = &sbits[..s_len];
        let mut live_cnt = live.count_ones();
        'choice: while live_cnt >= need {
            let j = live.trailing_zeros() as usize;
            let bit = 1u64 << j;
            live ^= bit;
            live_cnt -= 1;
            if self.first[j] & !sel != 0 {
                continue;
            }
            let s = sel | bit;
            let mut rem = live;
            let mut rem_dirty = false;
            if k < stab_depth && !self.perms.is_empty() {
                for (p, inv) in self.perms.iter().zip(&self.inverse) {
                    let mut v = p[j];
                    for &h in sbits {
                        v |= p[h];
                    }
                    let miss = s & !v;
                    let forced = if miss == 0 {
                        bit - 1
                    } else {
                        (miss & miss.wrapping_neg()) - 1
                    };
                    if v & forced & !s != 0 {
                        continue 'choice;
                    }
                    let clear = forced & !s;
                    if clear != 0 {
                        for h in bits_u64(clear) {
                            rem &= !inv[h];
                        }
                        rem_dirty = true;
                    }
                }
                if rem_dirty && rem.count_ones() + 1 < need {
                    continue;
                }
            }
            if need > 1 {
                let prev_rem = rem;
                let mut hit = self.ban1[j];
                if k >= 1 {
                    let pb = &self.pair_ban[j];
                    if !pb.is_empty() {
                        for &h in sbits {
                            hit |= pb[h];
                        }
                    }
                }
                rem &= !hit;
                if k >= 2 && rem != 0 {
                    self.early3[j].apply(sbits, sel, 3, &mut rem);
                }
                if k >= 3 && rem != 0 {
                    self.early4[j].apply(sbits, sel, 4, &mut rem);
                }
                if k >= 4 && rem != 0 {
                    self.early5[j].apply(sbits, sel, 5, &mut rem);
                }
                if k >= 5 && rem != 0 {
                    self.early6[j].apply(sbits, sel, 6, &mut rem);
                }
                if k >= 6 && rem != 0 {
                    self.early7[j].apply(sbits, sel, 7, &mut rem);
                }
                if k >= 7 && rem != 0 {
                    self.early8[j].apply(sbits, sel, 8, &mut rem);
                }
                if rem != prev_rem && rem.count_ones() + 1 < need {
                    continue;
                }
            }
            if k == stop_k
                && let Some(q) = queue.as_deref_mut()
            {
                if q.len() >= self.budgets.queue {
                    self.abort.store(true, Relaxed);
                    return State::Unknown;
                }
                q.push((s, rem));
                continue;
            }
            let sub = self.visit(ws, s, rem, k + 1, stop_k, queue.as_deref_mut());
            if !matches!(sub, State::Cut) {
                return sub;
            }
        }
        State::Cut
    }
}

/// Build the slot ordering, incidence rows, and run exact-length induction
/// with stabilizer pruning and residual lifting at node `i`, candidate cap `r`.
#[allow(clippy::too_many_arguments)]
pub fn run_trial(
    g: &Graph,
    i: usize,
    r: usize,
    low: &[usize],
    solver: &Solver,
    budgets: &Budgets,
    parallel: bool,
    external_abort: Option<&AtomicBool>,
    deadline: Option<Instant>,
) -> (State, Stats) {
    let n = &g.nodes[i];
    let mut x = Vec::new();
    let mut offs = vec![0usize; n.mat.len()];
    let mut counts = vec![0usize; n.mat.len()];
    let mut labels: Vec<usize> = (1..n.mat.len()).collect();
    let seed: u64 = if n.base.len() >= 7 { 2 } else { 0 };
    let mut rng = seed;
    let mut rnd = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut freq = vec![0usize; g.nodes.len()];
    for a in 1..n.mat.len() {
        freq[n.edges[a].to] += 1;
    }
    labels.sort_by_cached_key(|&a| {
        let t = n.edges[a].to;
        let f = match seed % 6 {
            1 => 0,
            2 => n.mat.len() - freq[t],
            3 => freq[t],
            4 => r.saturating_sub(low[t]),
            5 => n.mat.len() - t.min(n.mat.len()),
            _ => low[t],
        };
        (f, rnd())
    });
    let mut st = Stats::default();
    if r > MAX_CAP {
        return (State::Unknown, st);
    }
    for a in labels {
        offs[a] = x.len();
        counts[a] = r.saturating_sub(low[n.edges[a].to]);
        if x.len() + counts[a] > MAX_LIVE_SLOTS {
            st.slots = x.len() + counts[a];
            return (State::Unknown, st);
        }
        x.extend(std::iter::repeat_n(a, counts[a]));
    }
    st.slots = x.len();
    st.distinct = counts.iter().filter(|&&m| m != 0).count();
    if x.len() > MAX_LIVE_SLOTS {
        return (State::Unknown, st);
    }
    let mut rows = HashMap::new();
    if !collect(
        g,
        low,
        i,
        r,
        &x,
        &mut rows,
        0,
        0,
        budgets.incidence,
        external_abort,
        deadline,
    ) {
        return (State::Unknown, st);
    }
    let mut perms = Vec::new();
    for h in &n.stab {
        if !(1..counts.len()).all(|a| counts[a] == counts[h[a]]) {
            continue;
        }
        let p: Vec<u64> = x
            .iter()
            .enumerate()
            .map(|(j, &a)| 1u64 << (offs[h[a]] + j - offs[a]))
            .collect();
        perms.push(p);
    }
    let mut ban1 = vec![0u64; x.len()];
    let mut raw2 = vec![Vec::new(); x.len()];
    let mut raw3 = vec![Vec::new(); x.len()];
    let mut raw4 = vec![Vec::new(); x.len()];
    let mut raw5 = vec![Vec::new(); x.len()];
    let mut raw6 = vec![Vec::new(); x.len()];
    let mut raw7 = vec![Vec::new(); x.len()];
    let mut raw8 = vec![Vec::new(); x.len()];
    let mut late = Vec::new();
    for (m, cap) in rows {
        if (1..=8).contains(&cap) {
            for j in bits_u64(m) {
                if (m >> j) > 1 && (m & ((1u64 << j) - 1)).count_ones() + 1 >= cap {
                    match cap {
                        1 => ban1[j] |= m,
                        2 => raw2[j].push(m),
                        3 => raw3[j].push(m),
                        4 => raw4[j].push(m),
                        5 => raw5[j].push(m),
                        6 => raw6[j].push(m),
                        7 => raw7[j].push(m),
                        8 => raw8[j].push(m),
                        _ => unreachable!(),
                    }
                }
            }
        } else {
            late.push(LateRow { m, cap });
        }
    }
    let keep_useful = |j: usize, b1: u64, v: Vec<u64>| -> Vec<u64> {
        let shift = j + 1;
        if shift >= 64 {
            return Vec::new();
        }
        v.into_iter()
            .filter(|&m| ((m & !b1) >> shift) != 0)
            .collect()
    };
    let pair_ban: Vec<Vec<u64>> = (0..x.len())
        .map(|j| {
            let v = keep_useful(j, ban1[j], std::mem::take(&mut raw2[j]));
            if v.is_empty() {
                return Vec::new();
            }
            let mut tbl = vec![0u64; j];
            let low_mask = (1u64 << j) - 1;
            for m in v {
                for h in bits_u64(m & low_mask) {
                    tbl[h] |= m;
                }
            }
            tbl
        })
        .collect();
    let early3: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw3[j]))))
        .collect();
    let early4: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw4[j]))))
        .collect();
    let early5: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw5[j]))))
        .collect();
    let early6: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw6[j]))))
        .collect();
    let early7: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw7[j]))))
        .collect();
    let early8: Vec<EarlySet> = (0..x.len())
        .map(|j| EarlySet::build(j, keep_useful(j, ban1[j], std::mem::take(&mut raw8[j]))))
        .collect();
    late.sort_unstable_by_key(|a| (a.cap * 1024 / a.m.count_ones().max(1), a.cap, a.m));
    st.rows = late.len();
    let first: Vec<u64> = (0..x.len())
        .map(|j| {
            if j > 0 && x[j] == x[j - 1] {
                1u64 << (j - 1)
            } else {
                0
            }
        })
        .collect();
    let inverse: Vec<Vec<u64>> = perms
        .iter()
        .map(|p| {
            let mut inv = vec![0u64; p.len()];
            for (j, &v) in p.iter().enumerate() {
                inv[v.trailing_zeros() as usize] = 1u64 << j;
            }
            inv
        })
        .collect();
    let full_mask = if x.len() == 64 {
        !0u64
    } else {
        (1u64 << x.len()) - 1
    };
    let deep_split = r >= 14 && x.len() >= 40;
    let shared = SharedProfile {
        g,
        i,
        r,
        x,
        first,
        perms,
        inverse,
        ban1,
        pair_ban,
        early3,
        early4,
        early5,
        early6,
        early7,
        early8,
        late,
        budgets,
        solver,
        shared_prefixes: AtomicUsize::new(0),
        shared_residual: AtomicUsize::new(0),
        abort: AtomicBool::new(false),
        external_abort,
        deadline,
    };

    let merge = |dst: &mut Stats, src: Stats| {
        dst.linear += src.linear;
        dst.inconsistent += src.inconsistent;
        dst.prefixes += src.prefixes;
        dst.full += src.full;
        dst.lift += src.lift;
        dst.nodes += src.nodes;
        dst.updates += src.updates;
        dst.pairs += src.pairs;
    };

    if parallel && rayon::current_num_threads() > 1 {
        let mut queue = Vec::new();
        let mut root_ws = WorkerState::new();
        let outcome = shared.visit(&mut root_ws, 0, full_mask, 0, 6, Some(&mut queue));
        merge(&mut st, root_ws.st);
        if !matches!(outcome, State::Cut) {
            return (outcome, st);
        }
        let fold_res = if deep_split {
            queue
                .par_iter()
                .try_fold(WorkerState::new, |mut ws, &(s, rem)| {
                    let mut q2 = Vec::new();
                    let exp = shared.visit(&mut ws, s, rem, 7, 10, Some(&mut q2));
                    if !matches!(exp, State::Cut) {
                        return Err((exp, ws.st));
                    }
                    if q2.is_empty() {
                        return Ok(ws);
                    }
                    let sub_res = q2
                        .par_iter()
                        .try_fold(WorkerState::new, |mut w2, &(s2, rem2)| {
                            let res = shared.visit(&mut w2, s2, rem2, 11, usize::MAX, None);
                            if matches!(res, State::Cut) {
                                Ok(w2)
                            } else {
                                Err((res, w2.st))
                            }
                        })
                        .try_reduce(WorkerState::new, |mut a, b| {
                            merge(&mut a.st, b.st);
                            Ok(a)
                        });
                    match sub_res {
                        Ok(acc) => {
                            merge(&mut ws.st, acc.st);
                            Ok(ws)
                        }
                        Err((bad, wst)) => {
                            merge(&mut ws.st, wst);
                            Err((bad, ws.st))
                        }
                    }
                })
                .try_reduce(WorkerState::new, |mut a, b| {
                    merge(&mut a.st, b.st);
                    Ok(a)
                })
        } else {
            queue
                .par_iter()
                .try_fold(WorkerState::new, |mut ws, &(s, rem)| {
                    let res = shared.visit(&mut ws, s, rem, 7, usize::MAX, None);
                    if matches!(res, State::Cut) {
                        Ok(ws)
                    } else {
                        Err((res, ws.st))
                    }
                })
                .try_reduce(WorkerState::new, |mut a, b| {
                    merge(&mut a.st, b.st);
                    Ok(a)
                })
        };
        return match fold_res {
            Ok(acc) => {
                merge(&mut st, acc.st);
                (State::Cut, st)
            }
            Err((bad, wst)) => {
                merge(&mut st, wst);
                (bad, st)
            }
        };
    }

    let mut ws = WorkerState::new();
    let res = shared.visit(&mut ws, 0, full_mask, 0, usize::MAX, None);
    merge(&mut st, ws.st);
    (res, st)
}

fn replay_node(
    g: &Graph,
    solver: &Solver,
    low: &[usize],
    i: usize,
    budgets: &Budgets,
    parallel_inner: bool,
) -> Result<()> {
    let mut r = g.elementary(i, low)?;
    while r < low[i] {
        if !g.cheap(i, r, low) {
            let (state, _st) = run_trial(g, i, r, low, solver, budgets, parallel_inner, None, None);
            match state {
                State::Cut => {}
                State::Open => bail!(
                    "orbit residual unproved node {i} (dim {}) at cap {r}",
                    g.nodes[i].base.len()
                ),
                State::Unknown => bail!(
                    "orbit residual budget exhausted at node {i} (dim {}) cap {r}",
                    g.nodes[i].base.len()
                ),
            }
        }
        r += 1;
    }
    Ok(())
}

/// Full zero-trust verification of a pure-leaf `OrbitResidual` witness at `cap`
/// with explicit finite fuel budgets.
pub fn verify_with_budgets(
    t_tensor: &TensorF2,
    cap: usize,
    w: &Witness,
    budgets: &Budgets,
) -> Result<()> {
    t_tensor.validate()?;
    let perm = check_perm(w.perm)?;
    ensure!(
        cap <= MAX_CAP,
        "orbit residual cap {cap} exceeds {MAX_CAP}"
    );
    ensure!(
        budgets.prefix > 0 && budgets.residual > 0 && budgets.incidence > 0 && budgets.queue > 0,
        "orbit residual budgets must be positive"
    );
    let oriented = t_tensor.permute(perm);
    let dims = oriented.dims;
    let a = dims[0];
    ensure!(
        dims.iter().all(|&d| (1..=MAX_DIM).contains(&d)),
        "orbit residual oriented dims {dims:?} out of bounds (1..={MAX_DIM})"
    );
    ensure!(
        w.dims.map(usize::from) == dims,
        "orbit residual wire dims {:?} != oriented tensor dims {dims:?}",
        w.dims
    );
    ensure!(
        !w.targets.is_empty() && w.targets.len() < MAX_NODES,
        "orbit residual target count {} out of bounds (1..{MAX_NODES})",
        w.targets.len()
    );
    ensure!(
        w.targets.iter().all(|&v| usize::from(v) <= MAX_CAP),
        "orbit residual target exceeds {MAX_CAP}"
    );
    let hints = Hints::from_witness(&oriented, w)?;
    let g = Graph::build(&oriented, hints)?;
    ensure!(
        g.nodes.len() == w.targets.len(),
        "orbit residual node count mismatch (graph={}, wire={})",
        g.nodes.len(),
        w.targets.len()
    );
    let low: Vec<usize> = w.targets.iter().map(|&v| usize::from(v)).collect();
    ensure!(
        low[0] == cap + 1,
        "orbit residual root target {} != cap + 1 ({})",
        low[0],
        cap + 1
    );
    let solver = Solver::build(&g)?;

    for d in 0..=a {
        let mut tasks: Vec<usize> = (0..low.len())
            .filter(|&i| g.nodes[i].base.len() == d)
            .collect();
        if d <= 6 {
            tasks.sort_by_key(|&i| std::cmp::Reverse(low[i]));
            tasks
                .par_iter()
                .try_for_each(|&i| replay_node(&g, &solver, &low, i, budgets, false))?;
        } else {
            for i in tasks {
                replay_node(&g, &solver, &low, i, budgets, true)?;
            }
        }
    }
    Ok(())
}

/// Full zero-trust verification of a pure-leaf `OrbitResidual` witness at `cap`.
pub fn verify(t_tensor: &TensorF2, cap: usize, w: &Witness) -> Result<()> {
    verify_with_budgets(t_tensor, cap, w, &Budgets::default())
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
    ensure!(
        out.len() + k + 1 <= MAX_BYTES,
        "orbit residual payload exceeds {MAX_BYTES} bytes"
    );
    out.extend_from_slice(&tmp[..=k]);
    Ok(())
}

fn read_varint(buf: &mut &[u8], limit: u32) -> Result<u32> {
    let mut x = 0u64;
    for i in 0..5 {
        let (head, tail) = buf
            .split_at_checked(1)
            .context("truncated orbit residual varint")?;
        *buf = tail;
        let b = head[0];
        x |= ((b & 127) as u64) << (7 * i);
        if b < 128 {
            ensure!(
                (i == 0 || b != 0) && x <= u64::from(limit),
                "bad orbit residual varint"
            );
            return Ok(x as u32);
        }
    }
    bail!("oversized orbit residual varint")
}

fn take<'a>(buf: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = buf
        .split_at_checked(n)
        .context("truncated orbit residual payload")?;
    *buf = tail;
    Ok(head)
}

impl Witness {
    pub fn pack(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        ensure!(
            !self.targets.is_empty() && self.targets.len() < MAX_NODES,
            "orbit residual target count out of bounds"
        );
        ensure!(
            self.targets.iter().all(|&v| usize::from(v) <= MAX_CAP),
            "orbit residual target exceeds {MAX_CAP}"
        );
        let dims = self.dims.map(usize::from);
        ensure!(
            dims.iter().all(|&d| (1..=MAX_DIM).contains(&d)),
            "orbit residual dims {dims:?} out of bounds (1..={MAX_DIM})"
        );
        let a = dims[0];
        let b_dim = dims[1];
        let c_dim = dims[2];
        ensure!(
            self.split_basis.len() == a,
            "orbit residual split_basis length mismatch"
        );
        for g_list in &self.gens {
            for g in g_list {
                ensure!(
                    g.maps[0].len() == a && g.maps[1].len() == b_dim && g.maps[2].len() == c_dim,
                    "orbit residual generator map length mismatch"
                );
            }
        }
        let p = usize::from(self.split_p);
        ensure!(
            p >= 1 && p <= a && a % p == 0,
            "orbit residual split_p={p} must divide a={a}"
        );
        let mut out = Vec::new();
        out.push(WIRE_SCHEMA);
        out.push(a as u8);
        out.push(b_dim as u8);
        out.push(c_dim as u8);
        out.push(self.split_p);
        let a_limit = (1u32 << a) - 1;
        for &v in &self.split_basis {
            ensure!(v != 0 && u32::from(v) <= a_limit, "orbit residual invalid split_basis entry");
            write_varint(&mut out, u32::from(v))?;
        }
        for (g_idx, g_list) in self.gens.iter().enumerate() {
            ensure!(
                g_list.len() <= MAX_GENS_PER_LIST,
                "orbit residual too many generators in list {g_idx}"
            );
            ensure!(out.len() < MAX_BYTES, "orbit residual payload exceeds {MAX_BYTES} bytes");
            out.push(g_list.len() as u8);
            for g in g_list {
                if g.swap {
                    ensure!(g_idx != 2 && b_dim == c_dim, "orbit residual invalid swap flag");
                }
                ensure!(out.len() < MAX_BYTES, "orbit residual payload exceeds {MAX_BYTES} bytes");
                out.push(u8::from(g.swap));
                for mode in 0..3 {
                    let lim = (1u32 << dims[mode]) - 1;
                    for &v in &g.maps[mode] {
                        ensure!(
                            v != 0 && u32::from(v) <= lim,
                            "orbit residual invalid generator map entry"
                        );
                        write_varint(&mut out, u32::from(v))?;
                    }
                }
            }
        }
        write_varint(&mut out, self.targets.len() as u32)?;
        ensure!(
            out.len() + self.targets.len() <= MAX_BYTES,
            "orbit residual payload exceeds {MAX_BYTES} bytes"
        );
        out.extend_from_slice(&self.targets);
        Ok(out)
    }

    pub fn unpack(perm: [u8; 3], mut buf: &[u8]) -> Result<Box<Self>> {
        let _ = check_perm(perm)?;
        ensure!(
            buf.len() <= MAX_BYTES,
            "oversized orbit residual payload ({} > {MAX_BYTES})",
            buf.len()
        );
        let hdr = take(&mut buf, 5)?;
        let (schema, a_u8, b_u8, c_u8, split_p) = (hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]);
        ensure!(schema == WIRE_SCHEMA, "unsupported orbit residual schema {schema}");
        let dims = [usize::from(a_u8), usize::from(b_u8), usize::from(c_u8)];
        ensure!(
            dims.iter().all(|&d| (1..=MAX_DIM).contains(&d)),
            "orbit residual dims {dims:?} out of bounds (1..={MAX_DIM})"
        );
        let p = usize::from(split_p);
        ensure!(
            p >= 1 && p <= dims[0] && dims[0] % p == 0,
            "orbit residual split_p={p} must be a positive divisor of a={}",
            dims[0]
        );
        let a_limit = (1u32 << dims[0]) - 1;
        let mut split_basis = Vec::with_capacity(dims[0]);
        for _ in 0..dims[0] {
            let v = read_varint(&mut buf, a_limit)?;
            ensure!(v != 0, "orbit residual zero split_basis entry");
            split_basis.push(v as u16);
        }
        let mut gens: [Vec<Gen>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        for (g_idx, g_list) in gens.iter_mut().enumerate() {
            let count = usize::from(take(&mut buf, 1)?[0]);
            ensure!(
                count <= MAX_GENS_PER_LIST,
                "orbit residual generator count {count} exceeds {MAX_GENS_PER_LIST}"
            );
            // Bound allocation by remaining bytes (each gen needs at least 1 + a + b + c bytes).
            let min_gen_bytes = 1 + dims[0] + dims[1] + dims[2];
            ensure!(
                count * min_gen_bytes <= buf.len(),
                "truncated orbit residual generator list {g_idx}"
            );
            *g_list = Vec::with_capacity(count);
            for _ in 0..count {
                let swap_byte = take(&mut buf, 1)?[0];
                ensure!(swap_byte <= 1, "orbit residual invalid swap byte {swap_byte}");
                let swap = swap_byte == 1;
                if swap {
                    ensure!(
                        g_idx != 2 && dims[1] == dims[2],
                        "orbit residual invalid swap flag in list {g_idx}"
                    );
                }
                let mut maps: [Vec<u16>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                for mode in 0..3 {
                    let lim = (1u32 << dims[mode]) - 1;
                    let mut m = Vec::with_capacity(dims[mode]);
                    for _ in 0..dims[mode] {
                        let v = read_varint(&mut buf, lim)?;
                        ensure!(v != 0, "orbit residual zero generator map entry");
                        m.push(v as u16);
                    }
                    maps[mode] = m;
                }
                g_list.push(Gen { swap, maps });
            }
        }
        let node_count = read_varint(&mut buf, (MAX_NODES - 1) as u32)? as usize;
        ensure!(
            node_count >= 1 && node_count < MAX_NODES,
            "orbit residual node_count {node_count} out of bounds (1..{MAX_NODES})"
        );
        ensure!(
            buf.len() == node_count,
            "orbit residual target length mismatch (remaining={}, declared={node_count})",
            buf.len()
        );
        let targets = take(&mut buf, node_count)?.to_vec();
        ensure!(
            targets.iter().all(|&v| usize::from(v) <= MAX_CAP),
            "orbit residual target exceeds {MAX_CAP}"
        );
        ensure!(buf.is_empty(), "trailing orbit residual payload bytes");
        Ok(Box::new(Self {
            perm,
            dims: [a_u8, b_u8, c_u8],
            split_p,
            split_basis,
            gens,
            targets,
        }))
    }
}
