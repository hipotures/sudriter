//! Constructive seeds for the full input. These transformations use only
//! coefficient words and do not constrain any subsequent walk or proof.
mod blocks;
use crate::rng::Rng;
use sudriter_core::{TensorF2, Term, generate, ones, rank};

/// A possible row-major layout only. Dimensions never certify a product.
pub(crate) fn product_shape([a, b, c]: [usize; 3]) -> Option<[usize; 3]> {
    let p = (b * c / a).isqrt();
    if p == 0 || !b.is_multiple_of(p) || !c.is_multiple_of(p) || a * p * p != b * c {
        return None;
    }
    Some([c / p, b / p, p])
}

// Exhaustive contraction ranking is cheap on short axes. On long axes retain
// every unit and pair, plus a bounded sample of dense directions.
const DIRECTIONS: usize = 4096;
const MAX_STARTS: usize = 12;

fn contractions(t: &TensorF2, rng: &mut Rng) -> Vec<(usize, u32)> {
    let [n, rows, _] = t.dims;
    let mut ranked = Vec::with_capacity(DIRECTIONS);
    let mut m = [0u32; 32];
    let mut previous = 0;
    let mut visit = |h: u32| {
        for i in ones(h ^ previous) {
            for (dst, src) in m.iter_mut().zip(&t.bits[i * rows..(i + 1) * rows]) {
                *dst ^= src;
            }
        }
        previous = h;
        ranked.push((rank(m[..rows].iter().copied()), h));
    };
    if (1u64 << n) <= DIRECTIONS as u64 {
        for i in 1..1u32 << n {
            visit(i ^ (i >> 1));
        }
    } else {
        for i in 0..n {
            visit(1 << i);
            for j in 0..i {
                visit((1 << i) | (1 << j));
            }
        }
        let mask = u32::MAX >> (32 - n);
        for _ in 0..DIRECTIONS - n * (n + 1) / 2 {
            visit(((rng.next_u64() as u32) & mask).max(1));
        }
    }
    ranked.sort_unstable_by_key(|&(cost, h)| (cost, h.count_ones(), h));
    ranked
}

// Greedy matroid basis selection minimizes the sum of slice ranks among the
// candidate directions. The original factors are the columns of its inverse.
fn dual_basis(n: usize, order: impl IntoIterator<Item = u32>) -> Vec<(u32, u32)> {
    let mut pivots = [0u32; 32];
    let mut basis = Vec::with_capacity(n);
    for h in order {
        let mut v = h;
        while v != 0 {
            let i = v.trailing_zeros() as usize;
            if pivots[i] == 0 {
                pivots[i] = v;
                basis.push(h);
                break;
            }
            v ^= pivots[i];
        }
        if basis.len() == n {
            let inv = generate::inverse(&basis).expect("independent rows");
            let mut columns = [0u32; 32];
            for (i, &row) in inv.iter().enumerate() {
                for j in ones(row) {
                    columns[j] |= 1 << i;
                }
            }
            return basis.into_iter().zip(columns).collect();
        }
    }
    Vec::new()
}

// A nonzero pivot removes the outer product of its column and row. Every
// subtraction lowers the matrix rank by exactly one over F2.
fn factor(x: u32, rows: &mut [u32], offset: usize, out: &mut Vec<Term>) {
    for k in 0..rows.len() {
        let z = rows[(k + offset) % rows.len()];
        if z == 0 {
            continue;
        }
        let bit = 1 << z.trailing_zeros();
        let mut y = 0;
        for (i, row) in rows.iter_mut().enumerate() {
            if *row & bit != 0 {
                *row ^= z;
                y |= 1 << i;
            }
        }
        out.push([x, y, z]);
    }
}

fn decompose(t: &TensorF2, order: &[(usize, u32)], offset: usize) -> Vec<Term> {
    let mut terms = Vec::new();
    for (h, x) in dual_basis(t.dims[0], order.iter().map(|&(_, h)| h)) {
        factor(x, &mut t.contraction(0, h), offset, &mut terms);
    }
    terms
}

// Refactor each matrix sharing a factor, preserving the original terms
// whenever their count already equals the matrix rank.
pub(crate) fn compress(mut terms: Vec<Term>) -> Vec<Term> {
    let mut scratch = Vec::with_capacity(terms.len());
    for _ in 0..2 {
        let old = terms.len();
        for _ in 0..3 {
            terms.sort_unstable_by_key(|v| v[0]);
            scratch.clear();
            for group in terms.chunk_by(|a, b| a[0] == b[0]) {
                let start = scratch.len();
                if group.len() > 1 {
                    let mut rows = [0; 32];
                    for &[_, y, z] in group {
                        for i in ones(y) {
                            rows[i] ^= z;
                        }
                    }
                    factor(group[0][0], &mut rows, 0, &mut scratch);
                    if scratch.len() - start < group.len() {
                        continue;
                    }
                    scratch.truncate(start);
                }
                scratch.extend_from_slice(group);
            }
            for w in &mut scratch {
                w.rotate_left(1);
            }
            std::mem::swap(&mut scratch, &mut terms);
        }
        if old == terms.len() {
            break;
        }
    }
    terms
}

// Search a bounded number of incidence patterns for Strassen's identity.
// The eight triples may be anywhere in a larger sum, in arbitrary bases.
// Distinct positions matter even if some of their coordinate words coincide.
fn exchange(terms: &mut Vec<Term>) -> bool {
    let mut remaining = 512;
    let mut neighbors: [Vec<usize>; 3] = Default::default();
    for (i, &[a, e, p]) in terms.iter().enumerate() {
        for (axis, list) in neighbors.iter_mut().enumerate() {
            list.clear();
            list.extend((i + 1..terms.len()).filter(|&j| terms[j][axis] == terms[i][axis]));
        }
        for &j in &neighbors[0] {
            let [_, f, q] = terms[j];
            for &k in &neighbors[1] {
                if remaining == 0 {
                    return false;
                }
                remaining -= 1;
                let [c, _, r] = terms[k];
                let Some(u) = terms.iter().position(|v| v[0] == c && v[1] == f) else {
                    continue;
                };
                let s = terms[u][2];
                for &l in &neighbors[2] {
                    if remaining == 0 {
                        return false;
                    }
                    remaining -= 1;
                    let [b, g, _] = terms[l];
                    let Some(v) = terms.iter().position(|v| v[0] == b && v[2] == q) else {
                        continue;
                    };
                    let h = terms[v][1];
                    let Some(w) = terms.iter().position(|v| v[1] == g && v[2] == r) else {
                        continue;
                    };
                    let d = terms[w][0];
                    let Some(last) = terms.iter().position(|v| *v == [d, h, s]) else {
                        continue;
                    };
                    let mut ids = [i, j, k, l, u, v, w, last];
                    ids.sort_unstable();
                    if ids.windows(2).any(|p| p[0] == p[1]) {
                        continue;
                    }
                    for id in ids.into_iter().rev() {
                        terms.swap_remove(id);
                    }
                    let products = [
                        [a ^ d, e ^ h, p ^ s],
                        [c ^ d, e, r ^ s],
                        [a, f ^ h, q ^ s],
                        [d, g ^ e, p ^ r],
                        [a ^ b, h, p ^ q],
                        [c ^ a, e ^ f, s],
                        [b ^ d, g ^ h, p],
                    ];
                    terms.extend(products.into_iter().filter(|v| !v.contains(&0)));
                    return true;
                }
            }
        }
    }
    false
}

fn shuffle<T>(xs: &mut [T], rng: &mut Rng) {
    for i in 1..xs.len() {
        xs.swap(i, rng.below(i + 1));
    }
}

// Output coordinates with identical row support form a block. Distinct
// blocks can choose different dual bases. When two blocks admit the same
// (x,y), their z factors can be added and one multiplication disappears.
fn shared_blocks(t: &TensorF2, rng: &mut Rng) -> Option<Vec<Term>> {
    use std::collections::{BTreeMap, HashMap, HashSet};
    let [n, rows, _] = t.dims;
    if n > 11 {
        return None;
    }
    let mut support = [0u32; 32];
    for (i, &v) in t.bits.iter().enumerate() {
        for k in ones(v) {
            support[k] |= 1 << (i % rows);
        }
    }
    let mut groups = BTreeMap::<u32, u32>::new();
    for (k, y) in support.into_iter().enumerate().filter(|(_, y)| *y != 0) {
        *groups.entry(y).or_default() |= 1 << k;
    }
    if !(2..=8).contains(&groups.len())
        || !groups
            .keys()
            .any(|&a| groups.keys().any(|&b| a != b && a & b != 0))
    {
        return None;
    }

    let mut blocks = Vec::new();
    let mut possible = HashMap::<(u32, u32), u8>::new();
    for (i, &mask) in groups.values().enumerate() {
        let mut pairs = vec![(0u32, 0u32); 1 << n];
        let mut choices = Vec::new();
        let mut matrix = [0u32; 32];
        for index in 1..1usize << n {
            let start = index.trailing_zeros() as usize * rows;
            for (dst, src) in matrix.iter_mut().zip(&t.bits[start..start + rows]) {
                *dst ^= src & mask;
            }
            // Only contractions of rank zero or one are candidates here.
            let (mut y, mut z) = (0, 0);
            for (j, &row) in matrix[..rows].iter().enumerate() {
                if row == 0 {
                    continue;
                }
                if z != 0 && z != row {
                    y = 0;
                    break;
                }
                z = row;
                y |= 1 << j;
            }
            if y != 0 || z == 0 {
                let h = index ^ (index >> 1);
                pairs[h] = (y, z);
                choices.push(h as u32);
            }
        }
        let mut variants = Vec::new();
        let mut unique = HashSet::new();
        for _ in 0..128 {
            let dual = dual_basis(n, choices.iter().copied());
            if dual.is_empty() {
                return None;
            }
            let mut terms: Vec<_> = dual
                .into_iter()
                .filter_map(|(h, x)| {
                    let (y, z) = pairs[h as usize];
                    (y != 0).then_some([x, y, z])
                })
                .collect();
            terms.sort_unstable();
            if unique.insert(terms.clone()) {
                for &[x, y, _] in &terms {
                    *possible.entry((x, y)).or_default() |= 1 << i;
                }
                variants.push(terms);
            }
            if choices.len() == n {
                break;
            }
            shuffle(&mut choices, rng);
        }
        blocks.push(variants);
    }

    let mut results = Vec::new();
    let mut order: Vec<_> = (0..blocks.len()).collect();
    for _ in 0..blocks.len() {
        let mut selected = HashMap::<(u32, u32), u32>::new();
        let mut previous: Vec<&[Term]> = vec![&[]; blocks.len()];
        let mut used = 0u8;
        // The second pass lets early blocks reuse products chosen later.
        // Distinct blocks occupy disjoint z coordinates, so removing one
        // block by XOR leaves exactly the keys used by the others.
        for &i in order.iter().chain(&order) {
            for &[x, y, z] in previous[i] {
                let old = selected.get_mut(&(x, y))?;
                *old ^= z;
                if *old == 0 {
                    selected.remove(&(x, y));
                }
            }
            used |= 1 << i;
            let block = blocks[i].iter().min_by_key(|terms| {
                let mut cost = terms.len();
                let mut potential = 0;
                for &[x, y, _] in *terms {
                    cost -= selected.contains_key(&(x, y)) as usize;
                    potential += (possible[&(x, y)] & !used).count_ones();
                }
                (cost, std::cmp::Reverse(potential))
            })?;
            for &[x, y, z] in block {
                *selected.entry((x, y)).or_default() ^= z;
            }
            previous[i] = block;
        }
        let mut terms: Vec<_> = selected.into_iter().map(|((x, y), z)| [x, y, z]).collect();
        terms.sort_unstable();
        results.push(terms);
        order.rotate_left(1);
    }
    results.into_iter().min_by_key(Vec::len)
}

/// Construct once per full input. Keep the coordinate decomposition as a
/// fallback and deduplicate independently of the ordering of its terms.
pub(crate) fn portfolio(t: &TensorF2, salt: u64) -> Vec<Vec<Term>> {
    build(t, salt, blocks::compose(t))
}

// A refresh only varies the randomized starts. Deterministic blocks were
// already offered to the persistent anchor pool at initialization.
#[cfg(feature = "cuda")]
pub(crate) fn refresh(t: &TensorF2, salt: u64) -> Vec<Vec<Term>> {
    build(t, salt, None)
}

fn build(t: &TensorF2, salt: u64, blocks: Option<Vec<Term>>) -> Vec<Vec<Term>> {
    let mut rng = Rng::new(salt);
    let mut seeds = Vec::new();
    let mut add = |axis: usize, mut terms: Vec<Term>| {
        for w in &mut terms {
            w.rotate_right(axis);
        }
        terms.sort_unstable();
        // Packed coefficient comparison here. The driver also performs the
        // full entry-by-entry check before publishing any improvement.
        if !seeds.contains(&terms) && t.verified(&terms) {
            seeds.push(terms);
        }
    };
    add(0, t.terms());
    if let Some(v) = blocks {
        add(0, v);
    }
    for axis in 0..3 {
        let u = t.permute([axis, (axis + 1) % 3, (axis + 2) % 3]);
        let mut ranked = contractions(&u, &mut rng);
        let mut base = compress(decompose(&u, &ranked, 0));
        add(axis, base.clone());
        if base.len() <= 128 {
            shuffle(&mut base, &mut rng);
            let original = base.len();
            for _ in 0..4 {
                if !exchange(&mut base) {
                    break;
                }
            }
            if base.len() < original {
                add(axis, compress(base));
            }
        }
        if let Some(terms) = shared_blocks(&u, &mut rng) {
            add(axis, compress(terms));
        }
        for ties in ranked.chunk_by_mut(|a, b| a.0 == b.0) {
            shuffle(ties, &mut rng);
        }
        add(axis, compress(decompose(&u, &ranked, rng.below(u.dims[1]))));
    }
    seeds.sort_by_cached_key(|v| {
        (
            v.len(),
            v.iter().flatten().map(|x| x.count_ones()).sum::<u32>(),
        )
    });
    seeds.truncate(MAX_STARTS);
    seeds
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bases_and_exchanges_are_exact_in_the_input_coordinates() {
        let cube = generate::mm(2, 2, 2).unwrap();
        let mut terms = cube.terms();
        assert!(exchange(&mut terms));
        assert_eq!(terms.len(), 7);
        assert!(crate::check_entries(&cube, &terms));
        let product = generate::mm(2, 3, 3).unwrap();
        let (dense, _, _) = generate::dense(product, 42).unwrap();
        let mut wide = TensorF2::zero([32, 4, 3]);
        wide.add([1 << 31, 5, 6]);
        wide.add([3, 5, 4]);
        for t in [
            cube,
            dense,
            wide,
            generate::ss(3).unwrap(),
            TensorF2::zero([2, 1, 2]),
        ] {
            let seeds = portfolio(&t, 7);
            assert!(!seeds.is_empty() && seeds.len() <= MAX_STARTS);
            assert!(seeds[0].len() <= t.terms().len());
            assert!(seeds.iter().all(|w| crate::check_entries(&t, w)));
            assert_eq!(seeds, portfolio(&t, 7));
        }
    }
    #[test]
    fn independently_chosen_blocks_reconstruct_the_tensor() {
        let t = generate::ss(3).unwrap();
        let terms = shared_blocks(&t, &mut Rng::new(1)).unwrap();
        assert!(crate::check_entries(&t, &terms));
    }
}
