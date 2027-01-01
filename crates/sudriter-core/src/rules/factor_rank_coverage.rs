use super::*;
use sudriter_cert::{
    factor_rank_coverage::{Witness, check, flat},
    inverse_triple::oriented,
};

pub struct FactorRankCoverage;

fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

// Fit a coordinate change by simultaneous elimination of the slices. The
// solver proposes symmetries only. Replay checks every transformed entry.
fn fit(src: &TensorF2, dst: &TensorF2, a: usize) -> Option<Vec<u32>> {
    let n = src.dims[a];
    let mut pivot = std::collections::BTreeMap::new();
    for x in units(n) {
        let mut v = src.contraction(a, x);
        let mut mask = x;
        loop {
            let i = v.iter().position(|&y| y != 0)?;
            let pos = (i, v[i].trailing_zeros());
            let Some((u, add)) = pivot.get(&pos) else {
                pivot.insert(pos, (v, mask));
                break;
            };
            for (p, &q) in v.iter_mut().zip(u) {
                *p ^= q;
            }
            mask ^= add;
        }
    }
    units(n)
        .into_iter()
        .map(|x| {
            let mut v = dst.contraction(a, x);
            let mut mask = 0;
            while let Some(i) = v.iter().position(|&y| y != 0) {
                let (u, add) = pivot.get(&(i, v[i].trailing_zeros()))?;
                for (p, &q) in v.iter_mut().zip(u) {
                    *p ^= q;
                }
                mask ^= add;
            }
            Some(mask)
        })
        .collect()
}

fn generators(t: &TensorF2, phi: &[Vec<u32>], stop: &dyn Fn() -> bool) -> Vec<[Vec<u32>; 3]> {
    let mut result = vec![];
    let (m, k) = (phi.len(), phi[0].len());
    for block in [true, false] {
        let d = if block { m } else { k };
        let index = |i: usize, j: usize| if block { phi[i][j] } else { phi[j][i] };
        for i in 0..d {
            for j in 0..d {
                if stop() {
                    return vec![];
                }
                if i == j {
                    continue;
                }
                let mut g = t.dims.map(units);
                for l in 0..if block { k } else { m } {
                    g[0][index(i, l).trailing_zeros() as usize] ^= index(j, l);
                }
                let s = t.map(0, &g[0]);
                for a in 1..=2 {
                    if let Some(v) = fit(&s, t, a) {
                        g[a] = v;
                        result.push(g);
                        break;
                    }
                }
            }
        }
    }
    result
}

fn layout(t: &TensorF2, a: usize, k: usize, r: usize) -> bool {
    let n = t.dims[a];
    let b = t.dims[(a + 1) % 3];
    let c = t.dims[(a + 2) % 3];
    let d = b.min(c);
    // Only try to improve the rounded subspace bound near its ceiling.
    let ceiling = (24 * ((1 << k) - 1) * d).div_ceil(11 << k);
    n <= 25
        && n % k == 0
        && (2..=k).contains(&(n / k))
        && b.max(c) * (n / k) == d * k
        && b.max(c) * (n / k) <= 128
        && r >= ceiling
        && r <= ceiling + usize::from(n <= 16)
}

fn seek(t: &TensorF2, k: usize, r: usize, stop: &dyn Fn() -> bool) -> Option<Witness> {
    let n = t.dims[0];
    let m = n / k;
    for (rev, flip) in [(false, false), (true, true), (false, true), (true, false)] {
        if stop() {
            break;
        }
        let Some(mut w) = inverse_triple::family(t, m, k, rev, flip, stop) else {
            continue;
        };
        let Ok(lower) = w.lower(t) else { continue };
        if lower == 0 || lower > r || (lower < r && n > 16) {
            continue;
        }
        let mut phi = vec![vec![0; if flip { m } else { k }]; if flip { k } else { m }];
        for i in 0..m {
            for j in 0..k {
                let (x, y) = if flip { (j, i) } else { (i, j) };
                phi[x][y] = 1 << if rev { j * m + i } else { i * k + j };
            }
        }
        if flat(t, &phi)? <= r {
            continue;
        }
        let actions = generators(t, &phi, stop);
        if actions.is_empty() {
            continue;
        }
        let basis = std::mem::replace(&mut w.basis, units(k));
        let child = Step::InverseTriple(0, Box::new(w));
        let candidate = Witness {
            phi,
            basis,
            actions,
            count: if lower < r { 1024 } else { (n + 1) * (1 << k) },
            lower,
            child,
        };
        if check(t, r, &candidate, stop).is_ok() {
            return Some(candidate);
        }
    }
    None
}

impl Rule for FactorRankCoverage {
    fn id(&self) -> RuleId {
        RuleId::FactorRankCoverage
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| (3..=5).any(|k| layout(s.tensor(), a, k, s.cap()))))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for axis in 0..3 {
            for k in 3..=5 {
                if b.expired() {
                    return Open;
                }
                if layout(s.tensor(), axis, k, s.cap())
                    && let Some(w) = seek(&oriented(s.tensor(), axis), k, s.cap(), &|| b.expired())
                {
                    return Excluded(Step::FactorRankCoverage(axis as u8, Box::new(w)));
                }
            }
        }
        Open
    }
}
