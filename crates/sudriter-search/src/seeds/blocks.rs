//! Infer shared-input blocks from coefficients alone. The layout and the
//! basis recovery are guesses until the transported sum passes check_entries.
mod split;
use super::{exchange, product_shape};
use crate::check_entries;
use std::{
    sync::OnceLock,
    time::{Duration, Instant},
};
use sudriter_cert::insert;
use sudriter_core::{TensorF2, Term, generate, ones, parity, rank};

const LIMIT: Duration = Duration::from_millis(25);
const ORDERS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

fn transpose(rows: &[u32], cols: usize) -> Vec<u32> {
    let mut out = vec![0; cols];
    for (i, &v) in rows.iter().enumerate() {
        for j in ones(v) {
            out[j] |= 1 << i;
        }
    }
    out
}

fn dual(basis: &[u32]) -> Option<Vec<u32>> {
    Some(transpose(&generate::inverse(basis)?, basis.len()))
}

fn independent(rows: &[u32]) -> Vec<usize> {
    let mut pivots = [0; 32];
    (0..rows.len())
        .filter(|&i| insert(&mut pivots, rows[i]))
        .collect()
}

fn kernel(rows: &[u32], n: usize) -> Vec<u32> {
    let mut pivots = [0; 32];
    for &row in rows {
        insert(&mut pivots, row);
    }
    (0..n)
        .filter(|&j| pivots[j] == 0)
        .map(|j| {
            let mut v = 1 << j;
            for i in (0..j).rev() {
                v |= parity(v, pivots[i]) << i;
            }
            v
        })
        .collect()
}

// A rank-n output contraction of a product selects one row direction.
// Its left kernel kills that row in every column. The annihilator of
// the resulting outputs is therefore a whole p-dimensional row of C*.
fn recover(t: &TensorF2, [m, n, p]: [usize; 3], end: Instant) -> Option<generate::Maps> {
    let [a, b, c] = t.dims;
    // A subspace of dimension c - max(m,p) + 1 must intersect the
    // rank-one space supported on a fixed row or column nontrivially.
    let probes = (c - m.max(p) + 1).min(16);
    let mut h = 1;
    let rows = loop {
        if h >= 1 << probes || Instant::now() >= end {
            return None;
        }
        let rows = t.contraction(2, h);
        let r = rank(rows.iter().copied());
        if r == n {
            break rows;
        }
        // Every nonzero contraction must have rank a positive multiple of n.
        if r == 0 || !r.is_multiple_of(n) {
            return None;
        }
        h += 1;
    };
    let null = kernel(&transpose(&rows, b), a);
    let g = kernel(&t.map(0, &null).bits, c);
    if g.len() != p {
        return None;
    }
    let x: Vec<_> = independent(&rows).into_iter().map(|i| 1 << i).collect();
    let right = t.map(0, &x).map(2, &g).permute([0, 2, 1]).bits;
    // The (i,j) dual slice now factors as sum_l A[l,i] x C[l,j].
    // Pick the same independent rows for every j, fixing the last
    // common basis change without a search over invertible matrices.
    let slices = t.map(1, &dual(&right)?);
    let first: Vec<_> = slices.bits.chunks_exact(b).map(|row| row[0]).collect();
    let mut output = Vec::with_capacity(c);
    for i in independent(&first) {
        output.extend_from_slice(&slices.bits[i * b..i * b + p]);
    }
    if output.len() != c {
        return None;
    }
    let z: Vec<_> = dual(&output)?.into_iter().step_by(p).collect();
    let left: Vec<_> = slices
        .map(2, &z)
        .permute([2, 1, 0])
        .bits
        .into_iter()
        .step_by(p)
        .collect();
    (left.len() == m * n && rank(left.iter().copied()) == a).then_some([left, right, output])
}

struct Block {
    shape: [usize; 3],
    terms: Vec<Term>,
}

// Round 4C's two independent small CUDA solves (learned factors, packed
// row-major). No parent witnesses, names or input basis maps are stored.
fn bank() -> &'static [Block] {
    static CACHE: OnceLock<Vec<Block>> = OnceLock::new();
    CACHE.get_or_init(|| {
        let mut blocks = vec![
            Block {
                shape: [2, 3, 3],
                terms: vec![
                    [16, 104, 8],
                    [40, 256, 48],
                    [36, 400, 16],
                    [9, 38, 4],
                    [54, 16, 3],
                    [12, 258, 20],
                    [52, 80, 19],
                    [3, 1, 45],
                    [11, 33, 44],
                    [4, 194, 18],
                    [27, 32, 40],
                    [48, 64, 27],
                    [2, 25, 1],
                    [5, 2, 6],
                    [8, 261, 36],
                ],
            },
            Block {
                shape: [2, 3, 4],
                terms: vec![
                    [9, 15, 64],
                    [1, 1092, 221],
                    [24, 1851, 192],
                    [9, 51, 144],
                    [5, 1024, 221],
                    [63, 48, 10],
                    [3, 64, 12],
                    [48, 3634, 48],
                    [60, 1840, 106],
                    [20, 3600, 184],
                    [36, 3840, 176],
                    [1, 69, 153],
                    [17, 75, 72],
                    [18, 240, 8],
                    [4, 1296, 187],
                    [16, 3755, 136],
                    [6, 16, 3],
                    [36, 816, 96],
                    [56, 1842, 170],
                    [57, 50, 154],
                ],
            },
        ];
        for shape @ [m, n, p] in [[2, 2, 2], [2, 3, 2]] {
            if let Ok(t) = generate::mm(m, n, p) {
                let mut terms = t.terms();
                if exchange(&mut terms) {
                    blocks.push(Block { shape, terms });
                }
            }
        }
        blocks.retain(|block| {
            let [m, n, p] = block.shape;
            generate::mm(m, n, p).is_ok_and(|t| check_entries(&t, &block.terms))
        });
        blocks
    })
}

// Minimize the term count over rectangular cuts. A single ordinary
// multiplication is the fallback leaf, so remainders need no templates.
#[derive(Clone, Copy)]
enum Tile {
    Scalar,
    Cached(usize),
    Cut(usize, usize),
    Kron([usize; 3], [usize; 3]),
}

struct Plan {
    shape: [usize; 3],
    tiles: Vec<(usize, Tile)>,
}

impl Plan {
    fn index(&self, [i, j, k]: [usize; 3]) -> usize {
        ((i - 1) * self.shape[1] + j - 1) * self.shape[2] + k - 1
    }

    fn new(shape @ [m, n, p]: [usize; 3]) -> Self {
        let mut plan = Self {
            shape,
            tiles: Vec::with_capacity(m * n * p),
        };
        for i in 1..=m {
            for j in 1..=n {
                for k in 1..=p {
                    let size = [i, j, k];
                    let mut best = (usize::MAX, Tile::Scalar);
                    if size == [1; 3] {
                        best.0 = 1;
                    }
                    for (id, block) in bank().iter().enumerate() {
                        if block.shape == size {
                            best = (block.terms.len(), Tile::Cached(id));
                        }
                    }
                    for d in 0..3 {
                        for cut in 1..=size[d] / 2 {
                            let mut lo = size;
                            let mut hi = size;
                            lo[d] = cut;
                            hi[d] -= cut;
                            let cost = plan.tiles[plan.index(lo)].0 + plan.tiles[plan.index(hi)].0;
                            if cost < best.0 {
                                best = (cost, Tile::Cut(d, cut));
                            }
                        }
                    }
                    for a in 1..=i {
                        if i % a != 0 {
                            continue;
                        }
                        for b in 1..=j {
                            if j % b != 0 {
                                continue;
                            }
                            for c in 1..=k {
                                if k % c != 0 {
                                    continue;
                                }
                                let l = [a, b, c];
                                if l == [1; 3] || l == size {
                                    continue;
                                }
                                let r = [i / a, j / b, k / c];
                                if l > r {
                                    continue;
                                }
                                let cost = plan.tiles[plan.index(l)]
                                    .0
                                    .saturating_mul(plan.tiles[plan.index(r)].0);
                                if cost < best.0 {
                                    best = (cost, Tile::Kron(l, r));
                                }
                            }
                        }
                    }
                    plan.tiles.push(best);
                }
            }
        }
        plan
    }

    fn cost(&self) -> usize {
        self.tiles[self.index(self.shape)].0
    }

    fn canonical(&self, size: [usize; 3]) -> Vec<Term> {
        let maps = [(0, 1), (1, 2), (0, 2)].map(|(r, c)| {
            (0..self.shape[r] * self.shape[c])
                .map(|k| {
                    let (x, y) = (k / self.shape[c], k % self.shape[c]);
                    if x < size[r] && y < size[c] {
                        1u32 << (x * size[c] + y)
                    } else {
                        0
                    }
                })
                .collect::<Vec<_>>()
        });
        let mut out = Vec::with_capacity(self.tiles[self.index(size)].0);
        self.emit(size, [0; 3], &maps, [0, 1, 2], &mut out);
        out
    }

    fn kron(&self, l: [usize; 3], r: [usize; 3]) -> Vec<Term> {
        let left = self.canonical(l);
        let right = self.canonical(r);
        let mut out = Vec::with_capacity(left.len() * right.len());
        for x in &left {
            for y in &right {
                out.push(std::array::from_fn(|axis| {
                    let (ri, ci) = [(0, 1), (1, 2), (0, 2)][axis];
                    let cols = l[ci] * r[ci];
                    let mut z = 0u32;
                    for kl in ones(x[axis]) {
                        let rl = (kl / l[ci]) * r[ri];
                        let cl = (kl % l[ci]) * r[ci];
                        for kr in ones(y[axis]) {
                            let row = rl + kr / r[ci];
                            let col = cl + kr % r[ci];
                            z |= 1u32 << (row * cols + col);
                        }
                    }
                    z
                }));
            }
        }
        out
    }

    fn emit(
        &self,
        size: [usize; 3],
        mut offset: [usize; 3],
        bases: &generate::Maps,
        order: [usize; 3],
        out: &mut Vec<Term>,
    ) {
        let owned: Vec<Term>;
        let terms: &[Term] = match self.tiles[self.index(size)].1 {
            Tile::Scalar => &[[1; 3]],
            Tile::Cached(id) => &bank()[id].terms,
            Tile::Cut(d, cut) => {
                let mut block = size;
                block[d] = cut;
                self.emit(block, offset, bases, order, out);
                offset[d] += cut;
                block[d] = size[d] - cut;
                self.emit(block, offset, bases, order, out);
                return;
            }
            Tile::Kron(l, r) => {
                owned = self.kron(l, r);
                &owned
            }
        };
        // Embed the three submatrices of a tile, then undo the input
        // basis changes and the axis permutation in the same pass.
        for term in terms {
            let mut v = [0; 3];
            for (axis, (r, c)) in [(0, 1), (1, 2), (0, 2)].into_iter().enumerate() {
                for k in ones(term[axis]) {
                    let i = offset[r] + k / size[c];
                    let j = offset[c] + k % size[c];
                    v[order[axis]] ^= bases[axis][i * self.shape[c] + j];
                }
            }
            out.push(v);
        }
    }
}

fn product(t: &TensorF2, end: Instant) -> Option<Vec<Term>> {
    let shape = product_shape(t.dims)?;
    if shape.contains(&1) || Instant::now() >= end {
        return None;
    }
    // Test the shortest mode before a longer contraction search. Its
    // minimum rank is the length of the opposite matrix dimension.
    let axis = (0..3).min_by_key(|&d| t.dims[d])?;
    let [m, n, p] = shape;
    let minimum = [p, m, n][axis];
    let dim = t.dims[axis];
    let probes = dim - dim / shape.into_iter().min()? + 1;
    if probes <= 8 && !(1..1 << probes).any(|h| rank(t.contraction(axis, h)) == minimum) {
        return None;
    }
    let mut plans = Vec::new();
    for order in ORDERS {
        let shape = product_shape(order.map(|i| t.dims[i]))?;
        let plan = Plan::new(shape);
        plans.push((order, plan));
    }
    plans.sort_by_key(|(order, plan)| (plan.cost(), t.dims[order[2]]));
    for (order, plan) in plans {
        if Instant::now() >= end {
            break;
        }
        if let Some(bases) = recover(&t.permute(order), plan.shape, end) {
            let mut v = Vec::with_capacity(plan.cost());
            plan.emit(plan.shape, [0; 3], &bases, order, &mut v);
            if check_entries(t, &v) {
                return Some(v);
            }
        }
    }
    None
}

pub(super) fn compose(t: &TensorF2) -> Option<Vec<Term>> {
    let end = Instant::now() + LIMIT;
    product(t, end).or_else(|| split::compose(t, end))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{rng::Rng, seeds::portfolio};

    #[test]
    fn rectangular_blocks_survive_dense_bases_and_all_axis_orders() {
        let t = generate::mm(2, 3, 7).unwrap();
        assert_eq!(bank().len(), 4);
        for case in 0..=100 {
            let input = if case == 0 {
                t.clone()
            } else {
                generate::dense(t.clone(), case).unwrap().0
            };
            let u = input.permute(ORDERS[case as usize % 6]);
            let v = compose(&u).unwrap();
            assert_eq!(v.len(), 35);
            assert!(check_entries(&u, &v));
            if case < 7 {
                let seeds = portfolio(&u, case);
                assert_eq!(seeds[0].len(), 35);
                assert!(check_entries(&u, &seeds[0]));
            }
        }
    }

    #[test]
    fn cuts_can_repeat_or_leave_a_scalar_remainder() {
        for (m, n, p, want) in [(2, 3, 5, 26), (2, 3, 6, 30), (3, 2, 10, 50), (2, 2, 16, 56)] {
            let input = generate::mm(m, n, p).unwrap();
            let t = generate::dense(input, 0x43).unwrap().0;
            let v = compose(&t).unwrap();
            assert_eq!(v.len(), want);
            assert!(check_entries(&t, &v));
        }
    }

    #[test]
    fn unrelated_blocks_can_share_a_scrambled_input() {
        // A 2x2 product and an unrelated three-coordinate output, with
        // the same left input but disjoint right and output spaces.
        let mut t = TensorF2::zero([4, 7, 7]);
        for v in generate::mm(2, 2, 2).unwrap().terms() {
            t.add(v);
        }
        for [a, b, c] in [[1, 1, 1], [2, 2, 2], [4, 4, 4], [8, 7, 7], [11, 3, 6]] {
            t.add([a, b << 4, c << 4]);
        }
        assert!(product_shape(t.dims).is_none());
        for (i, order) in ORDERS.into_iter().enumerate() {
            let u = generate::dense(t.permute(order), i as u64).unwrap().0;
            let v = compose(&u).unwrap();
            assert!(check_entries(&u, &v));
            assert!(v.len() < u.terms().len());
        }
    }

    #[test]
    fn kronecker_blocks_produce_49_on_mm444_and_reject_corruption() {
        assert_eq!(Plan::new([4, 4, 4]).cost(), 49);
        assert_eq!(Plan::new([4, 4, 5]).cost(), 65);
        assert_eq!(Plan::new([2, 3, 7]).cost(), 35);

        let t444 = generate::mm(4, 4, 4).unwrap();
        for case in 0..=30u64 {
            let input = if case == 0 {
                t444.clone()
            } else {
                generate::dense(t444.clone(), case).unwrap().0
            };
            let u = input.permute(ORDERS[case as usize % 6]);
            let v = compose(&u).unwrap();
            assert_eq!(v.len(), 49);
            assert!(check_entries(&u, &v));
            if case < 7 {
                let seeds = portfolio(&u, case);
                assert_eq!(seeds[0].len(), 49);
                assert!(check_entries(&u, &seeds[0]));
            }
        }
        let mut broken = t444;
        broken.bits[0] ^= 1;
        assert!(product(&broken, Instant::now() + LIMIT).is_none());
        if let Some(v) = compose(&broken) {
            assert!(check_entries(&broken, &v));
            assert!(v.len() > 49);
        }

        let t445 = generate::mm(4, 4, 5).unwrap();
        for case in 0..=6u64 {
            let input = if case == 0 {
                t445.clone()
            } else {
                generate::dense(t445.clone(), 0x100 + case).unwrap().0
            };
            let u = input.permute(ORDERS[case as usize % 6]);
            let v = compose(&u).unwrap();
            assert_eq!(v.len(), 65);
            assert!(check_entries(&u, &v));
        }
        let mut broken445 = t445;
        broken445.bits[0] ^= 1;
        assert!(product(&broken445, Instant::now() + LIMIT).is_none());
        if let Some(v) = compose(&broken445) {
            assert!(check_entries(&broken445, &v));
        }
    }

    #[test]
    fn no_template_for_a_name_or_dimensions_alone() {
        assert!(compose(&generate::ss(4).unwrap()).is_none());
        let mut rng = Rng::new(0x424c_4f43_4b53);
        let mut t = generate::mm(2, 3, 7).unwrap();
        assert!(product(&t, Instant::now()).is_none());
        t.bits[0] ^= 1;
        assert!(product(&t, Instant::now() + LIMIT).is_none());
        for case in 0..128 {
            let mut u = t.permute(ORDERS[case % 6]);
            for row in &mut u.bits {
                *row = rng.next_u64() as u32 >> (32 - u.dims[2]);
            }
            assert!(compose(&u).is_none());
        }
    }
}
