//! Host-only global changes of product basis for isolated or stalled anchors.
use super::{ELITES, MAX_WIDTH, check_entries};
use crate::rng::Rng;
use std::collections::{HashSet, VecDeque};
use std::hash::{DefaultHasher, Hash, Hasher};
use sudriter_core::{TensorF2, Term, ones, parity, rank};

const MAX_SUBSPACES_PER_AXIS: usize = 700;
const MAX_SUBSET_NULL_ENUM: usize = 512;
const MAX_CHECKED_SUBSETS_PER_AXIS: usize = 16_384;
const MAX_SUBSET_CANDIDATES: usize = 64;
const MAX_SEEN_SPANS: usize = 64;
const MAX_SUBSET_PROBES_PER_CALL: usize = 4;

fn isolated(terms: &[Term]) -> bool {
    terms
        .iter()
        .enumerate()
        .all(|(i, v)| terms[..i].iter().all(|w| (0..3).all(|d| v[d] != w[d])))
}

pub(super) fn leading_family(starts: &[Vec<Term>]) -> usize {
    if starts.len() < 2 || starts[0].len() != starts[1].len() {
        return 1;
    }
    starts
        .iter()
        .take_while(|v| v.len() == starts[0].len() && isolated(v))
        .count()
        .max(1)
}

// If P* = XOR_j P_j = x y^t then replacing P_i by P* and adding its
// coefficient to every other coefficient preserves the whole tensor.
fn exchanges(terms: &[Term], stagnant: bool, mut offer: impl FnMut(Vec<Term>)) {
    if terms.len() < 3 {
        return;
    }
    for d in 0..3 {
        let (e, f) = ((d + 1) % 3, (d + 2) % 3);
        // Reject dense misses with two projected rows before expanding
        // every set bit. A rank-one matrix stays rank at most one under
        // any row projection, including folding the high half onto the low.
        if terms.len() > 32 {
            let (mut a, mut b) = (0, 0);
            for v in terms {
                let x = v[e] ^ (v[e] >> 16);
                a ^= (x & 1).wrapping_neg() & v[f];
                b ^= ((x >> 1) & 1).wrapping_neg() & v[f];
            }
            if a != 0 && b != 0 && a != b {
                continue;
            }
        }
        let mut rows = [0u32; 32];
        for v in terms {
            for i in ones(v[e]) {
                rows[i] ^= v[f];
            }
        }
        let Some(y) = rows.iter().copied().find(|&r| r != 0) else {
            continue;
        };
        if rows.iter().any(|&r| r != 0 && r != y) {
            continue;
        }
        // Pay for the isolation test only after a rank-one hit.
        if !stagnant && !isolated(terms) {
            return;
        }
        let x = rows
            .iter()
            .enumerate()
            .fold(0, |mask, (i, &r)| mask | (u32::from(r != 0) << i));
        for (i, pivot) in terms.iter().enumerate() {
            let mut out = Vec::with_capacity(terms.len());
            for (j, &v) in terms.iter().enumerate() {
                let mut w = v;
                if i == j {
                    w[e] = x;
                    w[f] = y;
                } else {
                    w[d] ^= pivot[d];
                }
                if w[d] != 0 {
                    out.push(w);
                }
            }
            offer(out);
        }
    }
}

// Each u32 factor fits at most five independent matrix rows or columns.
// For unstructured shapes use a nearly square padded layout as a heuristic.
// The histogram is a diversity filter only, never an equivalence test.
type Profile = [[u8; 6]; 3];

fn profile(dims: [usize; 3], terms: &[Term]) -> Profile {
    let columns = crate::seeds::product_shape(dims)
        .map(|[_, n, p]| [n, p, p])
        .unwrap_or_else(|| dims.map(usize::isqrt));
    let mut hist = [[0; 6]; 3];
    for axis in 0..3 {
        let cols = columns[axis];
        let mask = u32::MAX >> (32 - cols);
        for term in terms {
            let r = rank(
                (0..dims[axis])
                    .step_by(cols)
                    .map(|k| (term[axis] >> k) & mask),
            );
            hist[axis][r] += 1;
        }
    }
    hist.sort_unstable();
    hist
}

// Exact reduced row echelon form signature for each pair space (BC, CA, AB).
type SpanSig = Vec<u32>;
type PairSig = [SpanSig; 3];

fn pair_span_sig(dims: [usize; 3], terms: &[Term], d: usize) -> SpanSig {
    let (e, f) = ((d + 1) % 3, (d + 2) % 3);
    let rows_len = dims[e];
    let mut pivots: Vec<(usize, Vec<u32>)> = Vec::new();
    let mut row = vec![0u32; rows_len];
    for v in terms {
        row.fill(0);
        for r in ones(v[e]) {
            if r < rows_len {
                row[r] ^= v[f];
            }
        }
        while let Some((r, &val)) = row.iter().enumerate().find(|(_, x)| **x != 0) {
            let c = val.trailing_zeros() as usize;
            let p = r * 32 + c;
            if let Ok(idx) = pivots.binary_search_by_key(&p, |x| x.0) {
                for (dst, &src) in row.iter_mut().zip(&pivots[idx].1) {
                    *dst ^= src;
                }
            } else {
                for (_, prow) in &mut pivots {
                    if (prow[r] >> c) & 1 != 0 {
                        for (dst, &src) in prow.iter_mut().zip(&row) {
                            *dst ^= src;
                        }
                    }
                }
                let pos = pivots.partition_point(|x| x.0 < p);
                pivots.insert(pos, (p, row.clone()));
                break;
            }
        }
    }
    let mut out = Vec::with_capacity(pivots.len() * rows_len);
    for (_, prow) in pivots {
        out.extend_from_slice(&prow);
    }
    out
}

fn pair_signature(dims: [usize; 3], terms: &[Term]) -> PairSig {
    std::array::from_fn(|d| pair_span_sig(dims, terms, d))
}

fn scheme_hash(terms: &[Term]) -> u64 {
    let mut sorted = terms.to_vec();
    sorted.sort_unstable();
    let mut h = DefaultHasher::new();
    sorted.hash(&mut h);
    h.finish()
}

fn apply_map(rows: &[u32], x: u32) -> u32 {
    rows.iter()
        .enumerate()
        .fold(0u32, |acc, (i, &r)| acc | (parity(r, x) << i))
}

fn full_rank_projection(m: usize, a: usize, rng: &mut Rng) -> Vec<u32> {
    let mask = if a >= 32 { u32::MAX } else { (1u32 << a) - 1 };
    for _ in 0..256 {
        let rows: Vec<u32> = (0..m)
            .map(|_| ((rng.next_u64() as u32) & mask).max(1))
            .collect();
        if rank(rows.iter().copied()) == m {
            return rows;
        }
    }
    (0..m).map(|i| 1u32 << i).collect()
}

fn rank_le_2(rows: &[u32; 32]) -> (u8, u32, u32) {
    let mut r1 = 0u32;
    let mut r2 = 0u32;
    for &r in rows {
        if r == 0 || r == r1 || r == r2 || r == (r1 ^ r2) {
            continue;
        }
        if r1 == 0 {
            r1 = r;
        } else if r2 == 0 {
            r2 = r;
        } else {
            return (3, 0, 0);
        }
    }
    (u8::from(r1 != 0) + u8::from(r2 != 0), r1, r2)
}

fn subset_rows(terms: &[Term], e: usize, f: usize, s: u128) -> [u32; 32] {
    let mut rows = [0u32; 32];
    let mut rem = s;
    while rem != 0 {
        let i = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let t = terms[i];
        for r in ones(t[e]) {
            rows[r] ^= t[f];
        }
    }
    rows
}

fn factor_mask(rows: &[u32; 32], skip: u32) -> u32 {
    rows.iter()
        .enumerate()
        .fold(0u32, |mask, (i, &r)| mask | (u32::from(r != 0 && r != skip) << i))
}

fn nullspace_basis_u128(proj: &[u32], right: &[u32], b: usize) -> Vec<u128> {
    let mut piv = [(0u128, 0u128); 128];
    let mut null = Vec::new();
    for (i, (&u, &f)) in proj.iter().zip(right).enumerate() {
        let mut z = 0u128;
        let mut s = 1u128 << i;
        for j in ones(u) {
            z ^= u128::from(f) << (b * j);
        }
        while z != 0 {
            let bit = z.trailing_zeros() as usize;
            if piv[bit].0 == 0 {
                piv[bit] = (z, s);
                break;
            }
            z ^= piv[bit].0;
            s ^= piv[bit].1;
        }
        if z == 0 {
            null.push(s);
        }
    }
    null
}

fn visit_nullspace(
    null: &[u128],
    seen: &mut HashSet<u128>,
    checked_limit: usize,
    mut visit: impl FnMut(u128),
) {
    if null.is_empty() || seen.len() >= checked_limit {
        return;
    }
    if (1usize.checked_shl(null.len() as u32)).is_some_and(|cnt| cnt <= MAX_SUBSET_NULL_ENUM) {
        let mut s = 0u128;
        for i in 1..(1usize << null.len()) {
            s ^= null[i.trailing_zeros() as usize];
            if seen.len() >= checked_limit {
                return;
            }
            if seen.insert(s) {
                visit(s);
            }
        }
        return;
    }
    for &b in null {
        if seen.len() >= checked_limit {
            return;
        }
        if seen.insert(b) {
            visit(b);
        }
    }
    for i in 0..null.len() {
        for j in (i + 1)..null.len() {
            if seen.len() >= checked_limit {
                return;
            }
            let s = null[i] ^ null[j];
            if s != 0 && seen.insert(s) {
                visit(s);
            }
        }
    }
}

fn for_each_echelon(m: usize, k: usize, limit: usize, mut f: impl FnMut(&[u32])) {
    struct State<'a> {
        m: usize,
        k: usize,
        piv: Vec<usize>,
        free: Vec<(usize, usize)>,
        rows: Vec<u32>,
        emitted: usize,
        limit: usize,
        f: &'a mut dyn FnMut(&[u32]),
    }
    impl State<'_> {
        fn rec(&mut self, depth: usize, start: usize) {
            if self.emitted >= self.limit {
                return;
            }
            if depth == self.k {
                self.free.clear();
                for i in 0..self.k {
                    for j in (self.piv[i] + 1)..self.m {
                        if !self.piv.contains(&j) {
                            self.free.push((i, j));
                        }
                    }
                }
                if self.free.len() >= 20 {
                    return;
                }
                let combos = 1usize << self.free.len();
                for mask in 0..combos {
                    if self.emitted >= self.limit {
                        return;
                    }
                    for i in 0..self.k {
                        self.rows[i] = 1u32 << self.piv[i];
                    }
                    let mut bits = mask;
                    while bits != 0 {
                        let idx = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let (r, c) = self.free[idx];
                        self.rows[r] |= 1u32 << c;
                    }
                    (self.f)(&self.rows);
                    self.emitted += 1;
                }
                return;
            }
            let max_start = self.m - (self.k - depth);
            for p in start..=max_start {
                self.piv[depth] = p;
                self.rec(depth + 1, p + 1);
                if self.emitted >= self.limit {
                    return;
                }
            }
        }
    }
    let mut state = State {
        m,
        k,
        piv: vec![0usize; k],
        free: Vec::with_capacity(k * m),
        rows: vec![0u32; k],
        emitted: 0,
        limit,
        f: &mut f,
    };
    state.rec(0, 0);
}

fn collect_multiplicities(terms: &[Term], d: usize, s: u128, min_mult: usize) -> Vec<(u32, usize)> {
    let mut counts: Vec<(u32, usize)> = Vec::new();
    let mut rem = s;
    while rem != 0 {
        let i = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let x = terms[i][d];
        if let Some((_, c)) = counts.iter_mut().find(|(v, _)| *v == x) {
            *c += 1;
        } else {
            counts.push((x, 1));
        }
    }
    counts.retain(|&(_, c)| c >= min_mult);
    counts.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    counts
}

struct SubsetCandidate {
    net_cost: isize,
    size: usize,
    terms: Vec<Term>,
}

#[allow(clippy::too_many_arguments)]
fn push_subset_rewrite(
    terms: &[Term],
    d: usize,
    e: usize,
    f: usize,
    s: u128,
    x: u32,
    mult: usize,
    pairs: &[(u32, u32)],
    out_list: &mut Vec<SubsetCandidate>,
) {
    let net_cost = pairs.len() as isize - mult as isize;
    if net_cost > 0 {
        return;
    }
    let mut out = Vec::with_capacity(terms.len() - mult + pairs.len());
    for (j, &v) in terms.iter().enumerate() {
        let mut w = v;
        if (s >> j) & 1 != 0 {
            w[d] ^= x;
        }
        if w[d] != 0 {
            out.push(w);
        }
    }
    for &(u, y) in pairs {
        if u != 0 && y != 0 {
            let mut w = [0u32; 3];
            w[d] = x;
            w[e] = u;
            w[f] = y;
            out.push(w);
        }
    }
    out_list.push(SubsetCandidate {
        net_cost,
        size: s.count_ones() as usize,
        terms: out,
    });
}

// Deterministic, bounded host-side search for rank-0, rank-1, and rank-2
// subset sums with non-positive net cost `rank(P(S)) - mult(x, S) <= 0`.
// Deduplicates by exact pair-space signature and verifies every emitted
// candidate entrywise against `t`.
fn subset_exchanges(terms: &[Term], mut offer: impl FnMut(isize, Vec<Term>)) {
    let n = terms.len();
    if !(3..=MAX_WIDTH).contains(&n) {
        return;
    }
    let width = |axis: usize| {
        terms
            .iter()
            .map(|t| 32 - t[axis].leading_zeros() as usize)
            .max()
            .unwrap_or(0)
    };
    let mut rng = Rng::new(0x2901_5a54_c0de_1234);
    let mut candidates: Vec<SubsetCandidate> = Vec::new();
    let mut right = Vec::with_capacity(n);
    let mut proj = Vec::with_capacity(n);
    let mut reduced = Vec::with_capacity(n);

    for d in 0..3 {
        let (mut e, mut f) = ((d + 1) % 3, (d + 2) % 3);
        if width(e) > width(f) {
            std::mem::swap(&mut e, &mut f);
        }
        let a = width(e);
        let b = width(f);
        if a < 2 || b == 0 || b > 32 {
            continue;
        }
        right.clear();
        right.extend(terms.iter().map(|t| t[f]));
        let mut seen: HashSet<u128> = HashSet::new();

        // Rank-1 left-line projection pass (also catches rank-0 sums).
        let mut m1 = (1 + (n + 3).div_ceil(b)).min(a).min(6);
        while m1 > 1 && (m1 - 1) * b > 128 {
            m1 -= 1;
        }
        if m1 >= 2 {
            let rows1 = full_rank_projection(m1, a, &mut rng);
            proj.clear();
            proj.extend(terms.iter().map(|t| apply_map(&rows1, t[e])));
            for h in 1usize..(1 << m1) {
                let k = h.trailing_zeros() as usize;
                let low_mask = (1u32 << k) - 1;
                let high_mask = !((1u32 << (k + 1)) - 1);
                reduced.clear();
                for &u in &proj {
                    let mut v = u;
                    if (v >> k) & 1 != 0 {
                        v ^= h as u32;
                    }
                    reduced.push((v & low_mask) | ((v & high_mask) >> 1));
                }
                let null = nullspace_basis_u128(&reduced, &right, b);
                visit_nullspace(&null, &mut seen, MAX_CHECKED_SUBSETS_PER_AXIS, |s| {
                    let sz = s.count_ones() as usize;
                    if sz < 3 {
                        return;
                    }
                    let mat = subset_rows(terms, e, f, s);
                    let (r, _, _) = rank_le_2(&mat);
                    if r == 0 {
                        for (x, mult) in collect_multiplicities(terms, d, s, 1) {
                            push_subset_rewrite(terms, d, e, f, s, x, mult, &[], &mut candidates);
                        }
                    } else if r == 1 && sz < n {
                        let y = mat.iter().copied().find(|&row| row != 0).unwrap();
                        let u = factor_mask(&mat, 0);
                        for (x, mult) in collect_multiplicities(terms, d, s, 1) {
                            push_subset_rewrite(
                                terms,
                                d,
                                e,
                                f,
                                s,
                                x,
                                mult,
                                &[(u, y)],
                                &mut candidates,
                            );
                        }
                    }
                });
                if seen.len() >= MAX_CHECKED_SUBSETS_PER_AXIS {
                    break;
                }
            }
        }

        // Rank-2 left-kernel Grassmannian pass for repeated coefficients (mult >= 2).
        if a >= 3 && b >= 3 {
            let mut m2 = (2 + (n + 2).div_ceil(b)).max(5).min(a).min(6);
            while m2 > 2 && (m2 - 2) * b > 128 {
                m2 -= 1;
            }
            if m2 >= 3 {
                let rows2 = full_rank_projection(m2, a, &mut rng);
                proj.clear();
                proj.extend(terms.iter().map(|t| apply_map(&rows2, t[e])));
                for_each_echelon(m2, m2 - 2, MAX_SUBSPACES_PER_AXIS, |n_rows| {
                    if seen.len() >= MAX_CHECKED_SUBSETS_PER_AXIS {
                        return;
                    }
                    reduced.clear();
                    reduced.extend(proj.iter().map(|&u| apply_map(n_rows, u)));
                    let null = nullspace_basis_u128(&reduced, &right, b);
                    visit_nullspace(&null, &mut seen, MAX_CHECKED_SUBSETS_PER_AXIS, |s| {
                        let sz = s.count_ones() as usize;
                        if sz < 3 {
                            return;
                        }
                        let mat = subset_rows(terms, e, f, s);
                        let (r, r1, r2) = rank_le_2(&mat);
                        if r == 0 {
                            for (x, mult) in collect_multiplicities(terms, d, s, 1) {
                                push_subset_rewrite(
                                    terms,
                                    d,
                                    e,
                                    f,
                                    s,
                                    x,
                                    mult,
                                    &[],
                                    &mut candidates,
                                );
                            }
                        } else if r == 1 && sz < n {
                            let u = factor_mask(&mat, 0);
                            for (x, mult) in collect_multiplicities(terms, d, s, 1) {
                                push_subset_rewrite(
                                    terms,
                                    d,
                                    e,
                                    f,
                                    s,
                                    x,
                                    mult,
                                    &[(u, r1)],
                                    &mut candidates,
                                );
                            }
                        } else if r == 2 {
                            let mults = collect_multiplicities(terms, d, s, 2);
                            if mults.is_empty() {
                                return;
                            }
                            let r3 = r1 ^ r2;
                            let facts = [(r1, r2), (r1, r3), (r2, r3)];
                            for (x, mult) in mults {
                                for (g1, g2) in facts {
                                    let u1 = factor_mask(&mat, g2);
                                    let u2 = factor_mask(&mat, g1);
                                    push_subset_rewrite(
                                        terms,
                                        d,
                                        e,
                                        f,
                                        s,
                                        x,
                                        mult,
                                        &[(u1, g1), (u2, g2)],
                                        &mut candidates,
                                    );
                                }
                            }
                        }
                    });
                });
            }
        }
    }

    candidates.sort_by(|a, b| {
        a.net_cost
            .cmp(&b.net_cost)
            .then_with(|| a.terms.len().cmp(&b.terms.len()))
            .then_with(|| b.size.cmp(&a.size))
    });
    for cand in candidates.into_iter().take(MAX_SUBSET_CANDIDATES) {
        offer(cand.net_cost, cand.terms);
    }
}

#[derive(Default)]
pub(super) struct Exchange {
    // Between restarts Anchors only appends. Reconsider the prefix once
    // when the first stalled migration at this rank admits ordinary ties.
    pub(super) scanned: usize,
    stalled_at: Option<usize>,
    seen: Vec<Profile>,
    seen_spans: VecDeque<PairSig>,
    probed_subsets: HashSet<u64>,
}

impl Exchange {
    fn remember(&mut self, key: Profile) {
        if !self.seen.contains(&key) {
            if self.seen.len() == ELITES {
                self.seen.remove(0);
            }
            self.seen.push(key);
        }
    }

    fn remember_span(&mut self, sig: PairSig) {
        if !self.seen_spans.contains(&sig) {
            if self.seen_spans.len() >= MAX_SEEN_SPANS {
                self.seen_spans.pop_front();
            }
            self.seen_spans.push_back(sig);
        }
    }

    pub(super) fn probe(
        &mut self,
        t: &TensorF2,
        schemes: &[Vec<Term>],
        best: usize,
        stagnant: bool,
    ) -> Vec<Vec<Term>> {
        if stagnant && self.stalled_at != Some(best) {
            self.scanned = 0;
            self.stalled_at = Some(best);
            self.probed_subsets.clear();
        }
        // An exclusion or a CPU seed can also force a migration during
        // the same plateau. Its new anchors are already eligible.
        let stagnant = self.stalled_at == Some(best);
        let mut extra = Vec::new();
        let mut subset_probes = 0usize;
        for v in &schemes[self.scanned..] {
            if v.len() > MAX_WIDTH {
                continue;
            }
            let mut first = true;
            exchanges(v, stagnant, |candidate| {
                if first {
                    self.remember(profile(t.dims, v));
                    first = false;
                }
                if extra.len() >= ELITES && candidate.len() >= best {
                    return;
                }
                let key = profile(t.dims, &candidate);
                if !self.seen.contains(&key) && check_entries(t, &candidate) {
                    self.remember(key);
                    extra.push(candidate);
                }
            });
            if stagnant && subset_probes < MAX_SUBSET_PROBES_PER_CALL {
                let h = scheme_hash(v);
                if self.probed_subsets.insert(h) {
                    subset_probes += 1;
                    let parent_sig = pair_signature(t.dims, v);
                    self.remember_span(parent_sig.clone());
                    subset_exchanges(v, |net_cost, candidate| {
                        if extra.len() >= ELITES && candidate.len() >= best {
                            return;
                        }
                        let sig = pair_signature(t.dims, &candidate);
                        let improves = net_cost < 0 || candidate.len() < v.len();
                        if !improves && (sig == parent_sig || self.seen_spans.contains(&sig)) {
                            return;
                        }
                        if check_entries(t, &candidate) {
                            self.remember_span(sig);
                            extra.push(candidate);
                        }
                    });
                }
            }
        }
        extra
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Activity, Request,
        cuda::{Anchors, initialize, unpack, verify},
        rng::Rng,
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        time::Duration,
    };
    use sudriter_core::{Budget, generate};

    // AlphaTensor binary 4x4x4, © 2022 DeepMind Technologies Limited.
    // https://github.com/google-deepmind/alphatensor (1949163), CC BY 4.0
    // https://creativecommons.org/licenses/by/4.0/
    // Output transposed and factors packed row-major in the Round 4C control.
    const CUBE: [Term; 47] = [
        [4, 256, 19],
        [100, 2192, 24],
        [84, 1029, 20],
        [68, 3477, 16],
        [1, 1, 261],
        [257, 923, 256],
        [1281, 770, 258],
        [871, 144, 8],
        [12290, 69, 4100],
        [24578, 800, 4098],
        [8194, 885, 4096],
        [12375, 5, 4],
        [25863, 768, 2],
        [4096, 12358, 21504],
        [36872, 12290, 30210],
        [32776, 29698, 29728],
        [769, 152, 264],
        [39432, 12288, 42498],
        [2568, 12320, 43778],
        [2056, 47136, 35616],
        [32, 22720, 32912],
        [168, 20544, 49364],
        [49160, 21504, 28772],
        [49240, 1024, 100],
        [18472, 22560, 32800],
        [1024, 39426, 800],
        [136, 53320, 34000],
        [152, 36872, 3288],
        [27144, 32, 40962],
        [49320, 20480, 49252],
        [8, 4096, 31711],
        [3080, 38912, 2984],
        [4368, 14, 1024],
        [12456, 64, 49156],
        [34944, 57344, 33824],
        [3176, 2048, 168],
        [17472, 3584, 32],
        [8736, 224, 32768],
        [2, 16, 4105],
        [3224, 36864, 3240],
        [16384, 22048, 12320],
        [16, 37900, 1104],
        [920, 8, 3080],
        [4744, 12360, 33792],
        [512, 12456, 35072],
        [33816, 37890, 1056],
        [38152, 2, 1538],
    ];
    const SS: [Term; 32] = include!("../../../../tests/ss4-model.json");
    const MM245: [Term; 33] = [
        [10, 264, 924],
        [102, 16384, 609],
        [7, 65538, 66],
        [187, 24, 16],
        [96, 65634, 33],
        [170, 17304, 897],
        [64, 101472, 288],
        [148, 71744, 228],
        [4, 67648, 231],
        [6, 65602, 627],
        [167, 65537, 65],
        [48, 541576, 768],
        [152, 131204, 260],
        [8, 262408, 264],
        [13, 65536, 3],
        [153, 4, 4],
        [144, 203080, 132],
        [204, 27651, 1],
        [68, 4096, 224],
        [3, 8, 24],
        [192, 32769, 33],
        [184, 541192, 272],
        [154, 392, 900],
        [4, 8192, 9],
        [16, 148380, 384],
        [170, 1019, 1],
        [208, 22531, 96],
        [186, 17176, 912],
        [200, 109664, 257],
        [136, 1044452, 256],
        [182, 81986, 624],
        [176, 606538, 528],
        [119, 3, 64],
    ];

    #[test]
    fn all_pivots_are_new_isolated_witnesses() {
        let t = generate::mm(4, 4, 4).unwrap();
        assert!(check_entries(&t, &CUBE) && isolated(&CUBE));
        let mut counts = BTreeMap::from([(profile(t.dims, &CUBE), 1)]);
        let mut distinct = BTreeSet::new();
        exchanges(&CUBE, false, |mut v| {
            assert_eq!(v.len(), 47);
            assert!(check_entries(&t, &v) && isolated(&v));
            assert!(v.iter().all(|w| !CUBE.contains(w)));
            assert!(v.iter().any(|w| w[..2] == [8519, 917]));
            *counts.entry(profile(t.dims, &v)).or_default() += 1;
            v.sort_unstable();
            assert!(distinct.insert(v));
        });
        assert_eq!(distinct.len(), 47);
        let mut sizes: Vec<_> = counts.into_values().collect();
        sizes.sort_unstable();
        assert_eq!(sizes, [4, 4, 4, 12, 24]);
    }

    #[test]
    fn restarts_keep_one_per_profile_and_reject_a_wrong_parent() {
        let mut t = generate::mm(4, 4, 4).unwrap();
        let req = Request {
            input: &t,
            target: 46,
            seed: Some(&CUBE),
            workers: 1,
            budget: Budget::new(1024, Duration::from_secs(2)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        let mut pool = Anchors::default();
        verify::run(
            req.start(),
            |_| panic!("unexpected reduction"),
            |best, queue| {
                for stalled in [false, true, true] {
                    let mut starts = pool.starts(&req, best, stalled, queue)?;
                    assert_eq!(starts.len(), 5);
                    assert!(starts.iter().all(|v| check_entries(&t, v)));
                    assert_eq!(
                        starts
                            .iter()
                            .map(|v| profile(t.dims, v))
                            .collect::<BTreeSet<_>>()
                            .len(),
                        5
                    );
                    // Check what the GPU actually receives, after sampling
                    // and shuffling the terms into warp slots.
                    let mut rows = vec![0; 128 * 64 * 3];
                    let mut records = vec![0; 128 * 4];
                    initialize(&mut rows, &mut records, 64, &mut starts, &mut Rng::new(47));
                    let mut landed = BTreeSet::new();
                    for row in rows.as_chunks::<{ 64 * 3 }>().0 {
                        let mut v = unpack(row, 47)?;
                        v.sort_unstable();
                        assert!(pool.schemes.contains(&v));
                        landed.insert(v);
                    }
                    assert_eq!(landed.len(), 5);
                }
                Ok(())
            },
        )
        .unwrap();
        t.bits[0] ^= 1;
        assert!(
            Exchange::default()
                .probe(&t, &[CUBE.to_vec()], 47, false)
                .is_empty()
        );
        assert!(check_entries(&generate::ss(4).unwrap(), &SS));
        exchanges(&SS, true, |_| panic!("unexpected rank-one XOR"));
    }

    #[test]
    fn isolated_profiles_share_the_original_slot_without_displacing_mobile_walks() {
        let t = generate::mm(4, 4, 4).unwrap();
        let base = CUBE.to_vec();
        let mut starts = vec![base.clone()];
        let extra = Exchange::default().probe(&t, &starts, 47, false);
        starts.extend(extra);
        starts.push(t.terms());
        assert_eq!(leading_family(&starts), 5);
        let sample = |mut starts: Vec<Vec<Term>>| {
            let mut rows = vec![0; 128 * 64 * 3];
            let mut records = vec![0; 128 * 4];
            initialize(&mut rows, &mut records, 64, &mut starts, &mut Rng::new(47));
            records
        };
        let original = sample(vec![base, t.terms()]);
        assert!(original.as_chunks::<4>().0.iter().any(|r| r[0] == 64));
        assert_eq!(sample(starts), original);
    }

    #[test]
    fn a_stalled_anchor_can_drop_empty_terms_and_submit_a_reduction() {
        let v = vec![[1, 1, 1], [1, 2, 1], [1, 4, 1]];
        let mut t = TensorF2::zero([1, 3, 1]);
        for &term in &v {
            t.add(term);
        }
        let req = Request {
            input: &t,
            target: 1,
            seed: Some(&v),
            workers: 1,
            budget: Budget::new(1024, Duration::from_secs(2)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        let mut pool = Anchors::default();
        let solution = verify::run(
            req.start(),
            |w| {
                assert!(check_entries(&t, w));
                Ok(())
            },
            |best, queue| {
                assert_eq!(pool.starts(&req, best, false, queue)?.len(), 1);
                let starts = pool.starts(&req, best, true, queue)?;
                assert_eq!(starts[0], [[1, 7, 1]]);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(solution, [[1, 7, 1]]);
    }

    #[test]
    fn rank2_subset_escapes_find_verified_span_changes_on_ss4_and_mm245() {
        let ss4 = generate::ss(4).unwrap();
        assert!(check_entries(&ss4, &SS));
        let ss_parent = pair_signature(ss4.dims, &SS);
        let ss_escapes = Exchange::default().probe(&ss4, &[SS.to_vec()], SS.len(), true);
        assert!(!ss_escapes.is_empty(), "expected SS4 rank-2 subset escapes");
        let mut ss_sigs = BTreeSet::new();
        for cand in &ss_escapes {
            assert_eq!(cand.len(), 32);
            assert!(check_entries(&ss4, cand));
            let sig = pair_signature(ss4.dims, cand);
            assert_ne!(sig, ss_parent);
            assert!(ss_sigs.insert(sig));
        }

        let mm245 = generate::mm(2, 4, 5).unwrap();
        assert!(check_entries(&mm245, &MM245));
        let mm_parent = pair_signature(mm245.dims, &MM245);
        let mm_escapes = Exchange::default().probe(&mm245, &[MM245.to_vec()], MM245.len(), true);
        assert!(
            !mm_escapes.is_empty(),
            "expected MM 2x4x5 subset-sum escapes"
        );
        let mut mm_sigs = BTreeSet::new();
        let mut changed_ab_or_bc = 0usize;
        for cand in &mm_escapes {
            assert!(cand.len() <= 33);
            assert!(check_entries(&mm245, cand));
            let sig = pair_signature(mm245.dims, cand);
            assert_ne!(sig, mm_parent);
            assert!(mm_sigs.insert(sig.clone()));
            if sig[0] != mm_parent[0] || sig[2] != mm_parent[2] {
                changed_ab_or_bc += 1;
            }
        }
        assert!(changed_ab_or_bc > 0);
    }

    #[test]
    fn subset_escapes_emit_zero_false_positives_on_random_and_corrupted_tensors() {
        let mut rng = Rng::new(0x50b5_e712_3456);
        for case in 0..16 {
            let dims = [6 + (case % 3), 7 + ((case / 2) % 3), 6 + ((case / 3) % 3)];
            let mut t = TensorF2::zero(dims);
            for row in &mut t.bits {
                *row = (rng.next_u64() as u32) >> (32 - dims[2]);
            }
            let terms = t.terms();
            let found = Exchange::default().probe(&t, &[terms.clone()], terms.len(), true);
            for cand in found {
                assert!(check_entries(&t, &cand));
            }
            let mut broken = t;
            broken.bits[0] ^= 1;
            let bad = Exchange::default().probe(&broken, &[terms], broken.terms().len(), true);
            assert!(bad.is_empty());
        }
        let mut bad_ss = generate::ss(4).unwrap();
        bad_ss.bits[0] ^= 1;
        assert!(
            Exchange::default()
                .probe(&bad_ss, &[SS.to_vec()], SS.len(), true)
                .is_empty()
        );
        let mut bad_mm = generate::mm(2, 4, 5).unwrap();
        bad_mm.bits[0] ^= 1;
        assert!(
            Exchange::default()
                .probe(&bad_mm, &[MM245.to_vec()], MM245.len(), true)
                .is_empty()
        );
    }

    #[test]
    fn randomized_exchanges_preserve_every_coefficient() {
        let mut rng = Rng::new(0x4153_5452_4104);
        for case in 0..256 {
            let axis = case % 3;
            let mut t = TensorF2::zero([32, 5, 6]);
            let mut v = Vec::new();
            // Always exercise a hit in the chosen orientation. A pair
            // sharing the other two factors cancels in the product XOR.
            for _ in 0..1 + rng.below(24) {
                let mut w = t.dims.map(|n| ((rng.next_u64() as u32) >> (32 - n)).max(1));
                v.push(w);
                w[axis] ^= if w[axis] == 1 { 2 } else { 1 };
                v.push(w);
            }
            v.push([1 << 31, 31, 63]);
            for &w in &v {
                t.add(w);
            }
            let mut hits = 0;
            exchanges(&v, true, |w| {
                hits += 1;
                assert!(check_entries(&t, &w));
            });
            assert!(hits >= v.len());
            for w in Exchange::default().probe(&t, &[v], 32, true) {
                assert!(check_entries(&t, &w));
            }
        }
    }
}
