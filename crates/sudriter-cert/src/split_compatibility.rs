//! Plane bounds on short contraction axes. The two matrices in a plane
//! must be supported by the union of their active product positions.
//! Replay builds all data from the tensor and checks integer prices.
use crate::{TensorF2, insert, ones, parity, rank};
use anyhow::{Result, ensure};
use std::collections::BTreeMap;

fn basis(xs: impl IntoIterator<Item = u32>) -> Vec<u32> {
    let mut b = [0; 32];
    for x in xs {
        insert(&mut b, x);
    }
    b.into_iter().filter(|&x| x != 0).collect()
}

fn columns(rows: &[u32], b: usize) -> Vec<u32> {
    let mut out = vec![0; b];
    for (i, &row) in rows.iter().enumerate() {
        for j in ones(row) {
            out[j] |= 1 << i;
        }
    }
    out
}

struct Slice {
    rows: Vec<u32>,
    left: Vec<u32>,
    right: Vec<u32>,
}
impl Slice {
    fn new(rows: Vec<u32>, b: usize) -> Self {
        Self {
            left: basis(columns(&rows, b)),
            right: basis(rows.iter().copied()),
            rows,
        }
    }
    fn rank(&self) -> usize {
        self.left.len()
    }

    // Exhibit Plane.bound by eliminating rank-one terms of Y. Each term
    // removed by the first two loops has a left or right factor in the
    // corresponding support of X. The remaining matrix is decomposed
    // into q products. Each elimination checks the residual explicitly.
    fn need(&self, y: &Self, joint: usize, b: usize) -> Option<usize> {
        let mut rows = y.rows.clone();
        let mut remove = |v: u32| {
            let w = rows[v.trailing_zeros() as usize];
            for i in ones(v) {
                rows[i] ^= w;
            }
        };
        for &v in &self.left {
            remove(v);
        }
        for &w in &self.right {
            let j = 1 << w.trailing_zeros();
            for row in &mut rows {
                if *row & j != 0 {
                    *row ^= w;
                }
            }
        }
        let rest = basis(columns(&rows, b));
        for &v in &rest {
            let w = rows[v.trailing_zeros() as usize];
            for i in ones(v) {
                rows[i] ^= w;
            }
        }
        if rows.iter().any(|&x| x != 0) {
            return None;
        }
        joint.checked_sub(self.rank() + rest.len())
    }
}

struct Plane {
    x: u32,
    y: u32,
    need: usize,
    ranks: [usize; 3],
}
impl Plane {
    fn sees(&self, v: u32) -> bool {
        parity(self.x, v) != 0 || parity(self.y, v) != 0
    }

    fn new(m: &[Slice], x: usize, y: usize, b: usize) -> Option<Self> {
        let ids = [x, y, x ^ y];
        let mut ranks = ids.map(|i| m[i].rank());
        ranks.sort_unstable();
        let mut out = Self {
            x: x as u32,
            y: y as u32,
            need: 0,
            ranks,
        };
        for k in 0..3 {
            let (i, j) = (ids[k], ids[(k + 1) % 3]);
            let (a, c) = (&m[i], &m[j]);
            let joint = rank(a.left.iter().chain(&c.left).copied())
                + rank(a.right.iter().chain(&c.right).copied());
            let need = a.need(c, joint, b)?;
            if k == 0 || need > out.need {
                out.x = i as u32;
                out.y = j as u32;
                out.need = need;
            }
        }
        Some(out)
    }
}

struct Class {
    count: i64,
    demand: i64,
    loads: Vec<i64>,
}

// Check the final price schedule independently of the search trajectory.
// Without a forced factor, v=0 denotes the stronger unconditional test.
fn strict(classes: &[Class], weights: &[i64], v: usize, r: usize) -> bool {
    if weights.len() != classes.len() || classes.is_empty() || weights.iter().any(|&x| x < 0) {
        return false;
    }
    let dot = |f: &dyn Fn(&Class) -> i64| {
        classes
            .iter()
            .zip(weights)
            .map(|(c, &w)| f(c) as i128 * w as i128)
            .sum::<i128>()
    };
    let demand = dot(&|c| c.demand);
    let load = |u: usize| dot(&|c| c.loads[u]);
    let peak = (0..classes[0].loads.len()).map(load).max().unwrap_or(0);
    let first = if v == 0 { peak } else { load(v) };
    first + (r as i128 - 1) * peak < demand
}

// Nonnegative perceptron updates on the most violated load constraint.
// Integer rescaling keeps classes with few planes competitive. The work
// limit affects discovery only. Every success is checked by strict().
fn price(all: &[Plane], n: usize, v: usize, r: usize, stop: &dyn Fn() -> bool) -> bool {
    let mut data = BTreeMap::new();
    for p in all {
        if v != 0 && p.sees(v as u32) {
            continue;
        }
        let c = data.entry((p.need, p.ranks)).or_insert_with(|| Class {
            count: 0,
            demand: 0,
            loads: vec![0; 1 << n],
        });
        c.count += 1;
        c.demand += p.need as i64;
        for (u, z) in c.loads.iter_mut().enumerate() {
            *z += i64::from(p.sees(u as u32));
        }
    }
    let classes: Vec<_> = data.into_values().collect();
    if classes.is_empty() {
        return false;
    }
    let slots = r - usize::from(v != 0);
    let mut rows: Vec<Vec<i64>> = (1..1 << n)
        .map(|u| {
            classes
                .iter()
                .map(|c| c.demand - (slots as i64) * c.loads[u])
                .collect()
        })
        .collect();
    rows.sort_unstable();
    rows.dedup();
    if rows.iter().any(|row| row.iter().all(|&x| x <= 0)) {
        return false;
    }
    let mut weights = vec![0i64; classes.len()];
    let limit = if v == 0 { 64 } else { 4096 };
    for i in 0..limit {
        if i % 64 == 0 && stop() {
            return false;
        }
        let (margin, worst) = rows
            .iter()
            .map(|row| {
                let margin = row
                    .iter()
                    .zip(&weights)
                    .map(|(&x, &w)| x as i128 * w as i128)
                    .sum::<i128>();
                (margin, row)
            })
            .min_by_key(|x| x.0)
            .unwrap();
        if margin > 0 {
            return strict(&classes, &weights, v, r);
        }
        for ((w, c), &change) in weights.iter_mut().zip(&classes).zip(worst) {
            *w = (*w + change * (1 << 24) / (c.count * c.count)).max(0);
        }
    }
    false
}

pub fn eligible(t: &TensorF2, a: usize, r: usize) -> bool {
    if a >= 3 || !(2..=31).contains(&r) {
        return false;
    }
    let n = t.dims[a];
    let x = t.dims[(a + 1) % 3];
    let y = t.dims[(a + 2) % 3];
    if !(2..=8).contains(&n) || !(1..=32).contains(&x) || !(1..=32).contains(&y) {
        return false;
    }
    // B <= min(x,y) + floor(max(x,y)/2), since the larger joint rank
    // is bounded by twice the anchor rank plus the residual rank.
    // Exactly three quarters of all factors see any binary plane.
    let ceiling = (2 * x.min(y)).min(x.min(y) + x.max(y) / 2);
    4 * ceiling > 3 * (r - 1)
}

pub fn excludes(t: &TensorF2, a: usize, r: usize, stop: &dyn Fn() -> bool) -> bool {
    if !eligible(t, a, r) || stop() {
        return false;
    }
    let n = t.dims[a];
    let b = t.dims[if a == 2 { 1 } else { 2 }];
    let m: Vec<_> = (0..1 << n)
        .map(|h| Slice::new(t.contraction(a, h), b))
        .collect();
    let force = (1..m.len()).min_by_key(|&h| m[h].rank()).unwrap();
    if m[force].rank() == 0 {
        return false;
    }
    let mut all = vec![];
    for x in 1..m.len() {
        if stop() {
            return false;
        }
        for y in x + 1..m.len() {
            if y < (x ^ y) {
                let Some(p) = Plane::new(&m, x, y, b) else {
                    return false;
                };
                all.push(p);
            }
        }
    }
    let peak = all.iter().map(|p| p.need).max().unwrap_or(0);
    if 4 * peak <= 3 * (r - 1) {
        return false;
    }
    if 4 * peak > 3 * r && price(&all, n, 0, r, stop) {
        return true;
    }
    (1..1 << n)
        .filter(|&v| parity(force as u32, v as u32) != 0)
        .all(|v| !stop() && price(&all, n, v, r, stop))
}

pub(crate) fn verify(t: &TensorF2, a: usize, r: usize) -> Result<()> {
    ensure!(excludes(t, a, r, &|| false), "no plane price contradiction");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_boundary_and_forced_visibility() {
        let c = [Class {
            count: 1,
            demand: 3,
            loads: vec![0, 1, 1, 0],
        }];
        assert!(!strict(&c, &[1], 0, 3));
        assert!(!strict(&c, &[1], 1, 3));
        assert!(strict(&c, &[1], 3, 3));
        assert!(!strict(&c, &[-1], 3, 3));
        assert!(!strict(&c, &[0], 3, 3));
        assert!(!strict(&c, &[], 3, 3));
    }

    #[test]
    fn residual_rank_and_support_loss() {
        let x = Slice::new(vec![1, 0], 2);
        let y = Slice::new(vec![0, 2], 2);
        let z = Slice::new(vec![2, 1], 2);
        assert_eq!(x.need(&y, 4, 2), Some(2));
        assert_eq!(x.need(&z, 4, 2), Some(3));
        assert_eq!(x.need(&y, 1, 2), None);
    }

    #[test]
    fn missing_contraction_budget_and_work_guards() {
        let mut t = TensorF2::zero([2; 3]);
        t.add([1, 1, 1]);
        assert!(!excludes(&t, 0, 2, &|| false));
        assert!(!excludes(&t, 0, 2, &|| true));
        assert!(!eligible(&t, 0, usize::MAX));
        assert!(!eligible(&t, 3, 2));
        assert!(!eligible(&t, 0, 1));
    }
}
