use super::*;
use sudriter_cert::inverse_triple::{MAX_ROWS, Row, Witness, oriented};

pub struct InverseTriple;

// Every independent triple has average load 11/8 over binary factors.
// The zero factor sees nothing. Even perfect contractions have rank <= d.
pub(super) fn possible(t: &TensorF2, a: usize, r: usize) -> bool {
    let n = t.dims[a];
    let d = t.dims[(a + 1) % 3].min(t.dims[(a + 2) % 3]);
    n >= 3
        && n <= 32
        && r < t.bits.len()
        && 24 * d as u64 * ((1u64 << n) - 1) > 11 * r as u64 * (1u64 << n)
        && ((n <= 8
            && (t.dims[(a + 1) % 3] == t.dims[(a + 2) % 3]
                || t.dims[(a + 1) % 3] * t.dims[(a + 2) % 3] < 64))
            || (3..=6).any(|k| {
                n % k == 0
                    && n / k <= k
                    && t.dims[(a + 1) % 3].max(t.dims[(a + 2) % 3]) * (n / k) == d * k
            }))
}

fn mul(mut x: usize, mut y: usize, q: usize, p: usize) -> usize {
    let mut z = 0;
    while y != 0 {
        if y & 1 == 1 {
            z ^= x;
        }
        x <<= 1;
        if x >= q {
            x ^= p;
        }
        y >>= 1;
    }
    z
}

// A full-rank mask family comes from truncating binary field multiplication
// matrices. This only proposes witnesses. No product structure is assumed.
pub(super) fn family(
    t: &TensorF2,
    m: usize,
    k: usize,
    transpose: bool,
    reverse_matrix: bool,
    stop: &dyn Fn() -> bool,
) -> Option<Witness> {
    let [a, b, c] = t.dims;
    let (big, small) = if reverse_matrix { (c, b) } else { (b, c) };
    if k * m != a || m > k || !(3..=6).contains(&k) || big % k != 0 || small != m * (big / k) {
        return None;
    }
    let n = big / k;
    let q = 1usize << k;
    // Search for a polynomial for which the indeterminate generates all
    // nonzero elements. The search bound is independent of tensor names.
    let p = (q + 1..2 * q).step_by(2).find(|&p| {
        let mut x = 1;
        for i in 1..q {
            x = mul(x, 2, q, p);
            if x == 1 {
                return i == q - 1;
            }
        }
        false
    })?;
    let times = |x, y| mul(x, y, q, p);
    let inverse = |x| (1..q).find(|&y| times(x, y) == 1);
    let mask = |x| {
        let mut h = 0;
        for i in 0..m {
            for j in 0..k {
                if times(x, 1 << j) >> i & 1 != 0 {
                    h |= 1 << if transpose { j * m + i } else { i * k + j };
                }
            }
        }
        h
    };
    let basis: Vec<_> = (0..k).map(|i| mask(1 << i)).collect();
    if rank(t.contraction(0, basis[0])) < small {
        return None;
    }
    let inner = |x| {
        let mut g = vec![0; c];
        for i in 0..m {
            for j in ones(times(x, 1 << i) as u32) {
                for l in 0..n {
                    if reverse_matrix {
                        g[j * n + l] |= 1 << (i * n + l);
                    } else {
                        g[i * n + l] |= 1 << (j * n + l);
                    }
                }
            }
        }
        g
    };
    let mut rows = Vec::new();
    let z = times(2, inverse(1 ^ 2)?);
    for s in 1..q {
        if stop() {
            return None;
        }
        let y = times(s, 2);
        rows.push(Row {
            masks: [s as u8, y as u8, times(s, z) as u8],
            price: 1,
            g: inner(inverse(s)?),
            h: inner(inverse(y)?),
        });
    }
    Some(Witness { basis, rows })
}

// Solve M G M = M for three slices simultaneously. Each coefficient of
// the third inverse occurs in both unknown blocks. Free bits are set to zero.
fn solve(m: [&[u32]; 3], c: usize) -> Option<(Vec<u32>, Vec<u32>)> {
    let b = m[0].len();
    let block = b * c;
    if 2 * block >= 128 {
        return None;
    }
    let one = 1u128 << (2 * block);
    let mut pivots = [0u128; 128];
    for (a, rows) in m.into_iter().enumerate() {
        for &row in rows {
            for j in 0..c {
                let mut col = 0u128;
                for (i, &r) in rows.iter().enumerate() {
                    col |= u128::from((r >> j) & 1) << i;
                }
                let coeff = ones(row).fold(0, |v, k| v | (col << (b * k)));
                let mut eq = match a {
                    0 => coeff,
                    1 => coeff << block,
                    _ => coeff | (coeff << block),
                };
                if (row >> j) & 1 != 0 {
                    eq |= one;
                }
                while eq != 0 {
                    if eq == one {
                        return None;
                    }
                    let entry = &mut pivots[eq.trailing_zeros() as usize];
                    if *entry == 0 {
                        *entry = eq;
                        break;
                    }
                    eq ^= *entry;
                }
            }
        }
    }
    let mut bits = one;
    for i in (0..2 * block).rev() {
        if (pivots[i] & bits).count_ones() % 2 != 0 {
            bits |= 1 << i;
        }
    }
    let extract = |offset: usize| {
        (0..c)
            .map(|i| ((bits >> (offset + b * i)) & ((1 << b) - 1)) as u32)
            .collect()
    };
    Some((extract(0), extract(block)))
}

fn search_space(
    t: &TensorF2,
    basis: Vec<u32>,
    r: usize,
    stop: &dyn Fn() -> bool,
) -> Option<Witness> {
    let m: Vec<_> = (0..1 << basis.len())
        .map(|x| t.contraction(0, ones(x).fold(0, |v, i| v ^ basis[i])))
        .collect();
    let d: Vec<_> = m.iter().map(|a| rank(a.iter().copied())).collect();
    let mut pool = Vec::new();
    for x in 1..m.len() {
        for y in x + 1..m.len() {
            for z in y + 1..m.len() {
                if z != x ^ y && d[x] + d[y] + d[z] > 0 {
                    pool.push((d[x] + d[y] + d[z], [x, y, z]));
                }
            }
        }
    }
    pool.sort_unstable_by(|a, b| b.cmp(a));
    let mut rows = Vec::new();
    let mut costs = vec![0usize; m.len()];
    let mut need = 0;
    for (score, xyz) in pool.into_iter().take(256) {
        if stop() {
            return None;
        }
        let [x, y, z] = xyz;
        let (g, h) = if let [Some(a), Some(b), Some(c)] =
            xyz.map(|i| generate::inverse(&m[i]).filter(|_| m[i].len() == t.dims[2]))
        {
            if !a.iter().zip(&b).zip(&c).all(|((u, v), w)| u ^ v == *w) {
                continue;
            }
            (a, b)
        } else if let Some(pair) = solve([&m[x], &m[y], &m[z]], t.dims[2]) {
            pair
        } else {
            continue;
        };
        let masks = xyz.map(|i| i as u8);
        rows.push(Row {
            masks,
            price: 1,
            g,
            h,
        });
        need += score;
        for (u, l) in costs.iter_mut().enumerate() {
            *l += xyz
                .iter()
                .filter(|&&v| (u & v).count_ones() & 1 == 1)
                .count()
                .min(2);
        }
        if need > r * costs.iter().max().copied()? {
            return Some(Witness { basis, rows });
        }
        if rows.len() == MAX_ROWS {
            break;
        }
    }
    None
}

fn find(t: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<Witness> {
    let [n, b, c] = t.dims;
    for k in 3..=6 {
        if n % k != 0 {
            continue;
        }
        for (rev, flip) in [(false, false), (true, true), (false, true), (true, false)] {
            if let Some(w) = family(t, n / k, k, rev, flip, stop)
                && w.lower(t).is_ok_and(|v| v > r)
            {
                return Some(w);
            }
        }
    }
    if n > 8 || (b * c >= 64 && b != c) || stop() {
        return None;
    }
    let mut choices: Vec<_> = (1..1 << n)
        .map(|x| (rank(t.contraction(0, x)), x))
        .collect();
    choices.sort_unstable_by(|a, b| b.cmp(a));
    let mut pivots = [0; 32];
    let basis = choices
        .into_iter()
        .filter_map(|(_, x)| sudriter_cert::insert(&mut pivots, x).then_some(x))
        .take(4)
        .collect();
    search_space(t, basis, r, stop)
}

impl Rule for InverseTriple {
    fn id(&self) -> RuleId {
        RuleId::InverseTriple
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| possible(s.tensor(), a, s.cap())))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for axis in 0..3 {
            if b.expired() {
                break;
            }
            if !possible(s.tensor(), axis, s.cap()) {
                continue;
            }
            let t = oriented(s.tensor(), axis);
            if let Some(w) = find(&t, s.cap(), &|| b.expired())
                && w.lower(&t).is_ok_and(|l| l > s.cap())
            {
                return Excluded(Step::InverseTriple(axis as u8, Box::new(w)));
            }
        }
        Open
    }
}
