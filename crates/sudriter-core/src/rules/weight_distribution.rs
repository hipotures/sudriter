use super::*;
use sudriter_cert::weight_distribution::{MAX_CAP, Witness};

pub struct WeightDistribution;
fn polynomials(r: usize, w: usize) -> Vec<i128> {
    let delta = r as i128 - 2 * w as i128;
    let mut p = vec![1, delta];
    for i in 1..r {
        p.push((delta * p[i] - (r + 1 - i) as i128 * p[i - 1]) / (i + 1) as i128);
    }
    p.remove(0);
    p
}
// The nonnegative variables are coefficients of normalized Krawtchouk
// polynomials and the guaranteed deficits on each occupied rank layer.
// The zero point is feasible, so simplex needs no artificial variables.
fn separate(r: usize, hist: &[usize], stop: &dyn Fn() -> bool) -> Option<Vec<i64>> {
    let ranks: Vec<_> = (1..=r).filter(|&j| hist[j] != 0).collect();
    let n = r + ranks.len();
    let mut tab = vec![vec![0.0; n + 1]];
    let mut id: Vec<_> = (0..n).collect();
    let mut basic = vec![n];
    let mut obj = vec![0.0; n + 1];
    let table: Vec<_> = (0..=r).map(|w| polynomials(r, w)).collect();
    tab[0][..r].fill(1.0);
    tab[0][n] = 1.0;
    for (l, &d) in ranks.iter().enumerate() {
        obj[r + l] = -(hist[d] as f64);
        for values in &table[d..] {
            let mut row = vec![0.0; n + 1];
            for i in 0..r {
                row[i] = values[i] as f64 / table[0][i] as f64 - 1.0;
            }
            row[r + l] = 1.0;
            basic.push(n + tab.len());
            tab.push(row);
        }
    }
    let goal = 1.0 + hist.iter().sum::<usize>() as f64;
    let m = tab.len();
    tab.push(obj);
    for _ in 0..512 {
        if stop() {
            return None;
        }
        if tab[m][n] > goal + 1e-7 {
            let mut b = vec![0i128; r + 1];
            for (i, &j) in basic.iter().enumerate() {
                if j >= r {
                    continue;
                }
                let scale = (tab[i][n].clamp(0.0, 1.0) * (1u64 << 52) as f64 / table[0][j] as f64)
                    .round() as i128;
                for w in 0..=r {
                    b[w] += scale * table[w][j];
                }
            }
            return b.into_iter().map(|x| i64::try_from(x).ok()).collect();
        }
        let j = (0..n)
            .filter(|&j| tab[m][j] < -1e-9)
            .min_by(|&j, &k| tab[m][j].total_cmp(&tab[m][k]).then(id[j].cmp(&id[k])))?;
        let ratio = |i: usize| tab[i][n] / tab[i][j];
        let h = (0..m)
            .filter(|&i| tab[i][j] > 1e-9)
            .min_by(|&i, &k| ratio(i).total_cmp(&ratio(k)).then(basic[i].cmp(&basic[k])))?;
        std::mem::swap(&mut basic[h], &mut id[j]);
        let pivot = tab[h][j];
        tab[h][j] = 1.0;
        for v in &mut tab[h] {
            *v /= pivot;
        }
        let row = tab[h].clone();
        for (i, other) in tab.iter_mut().enumerate() {
            if i == h {
                continue;
            }
            let mul = other[j];
            if mul.abs() < 1e-14 {
                continue;
            }
            other[j] = 0.0;
            for (v, &x) in other.iter_mut().zip(&row) {
                *v -= mul * x;
            }
        }
    }
    None
}

fn possible(d: [usize; 3], a: usize, r: usize) -> bool {
    (2..=16).contains(&d[a])
        && r <= MAX_CAP
        && r >= *d.iter().max().unwrap()
        // Search heuristic only. Avoid a full census at large redundancy
        // relative to the maximum possible contraction rank.
        && 2 * (r - d[a]) <= 3 * d[(a + 1) % 3].min(d[(a + 2) % 3])
}
fn seek(t: &TensorF2, a: usize, r: usize, b: &Budget) -> Option<Witness> {
    let mut hist = vec![0; r + 1];
    let unit: Vec<_> = (0..t.dims[a]).map(|i| t.contraction(a, 1 << i)).collect();
    let mut rows = vec![0; unit[0].len()];
    for h in 1usize..1 << t.dims[a] {
        if h % 128 == 0 && b.expired() {
            return None;
        }
        for (x, y) in rows.iter_mut().zip(&unit[h.trailing_zeros() as usize]) {
            *x ^= *y;
        }
        let d = rank(rows.iter().copied());
        if d == 0 || d > r {
            return None;
        }
        hist[d] += 1;
    }
    let score = separate(r, &hist, &|| b.expired())?;
    let w = Witness { score };
    w.check(&hist).ok()?;
    Some(w)
}
impl Rule for WeightDistribution {
    fn id(&self) -> RuleId {
        RuleId::WeightDistribution
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| possible(s.tensor().dims, a, s.cap())))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            if b.expired() {
                break;
            }
            if possible(s.tensor().dims, a, s.cap())
                && let Some(w) = seek(s.tensor(), a, s.cap(), &b)
            {
                return Excluded(Step::WeightDistribution(a as u8, Box::new(w)));
            }
        }
        Open
    }
}
