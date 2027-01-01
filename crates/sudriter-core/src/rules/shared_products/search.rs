//! Numerical separation proposes prices. The independent integer replay
//! checks the complete result before it can exclude a parent decomposition.
use super::Budget;
use std::collections::HashSet;
use std::fmt::Write;

pub type Masks = [usize; 3];
pub type Row = (Masks, usize);
pub type Action = (bool, [Vec<usize>; 3]);

pub struct Problem {
    pub cap: usize,
    pub phi: Vec<Vec<usize>>,
    pub flat: usize,
    pub costs: Vec<usize>,
    pub actions: Vec<Action>,
    pub groups: Vec<Vec<Row>>,
    pub base: Vec<Row>,
    pub extra: Vec<Row>,
}

pub(super) fn load(x: usize, h: Masks) -> usize {
    h.iter()
        .filter(|&&m| (m & x).count_ones() % 2 != 0)
        .count()
        .min(2)
}
fn image(cols: &[usize], x: usize) -> usize {
    cols.iter()
        .enumerate()
        .fold(0, |v, (i, &c)| if x & (1 << i) != 0 { v ^ c } else { v })
}

// A group with demand D and peak charge P excludes two zero-charge
// positions precisely when this bound gives D > (cap - 2) P.
pub(super) fn useful(group: &[Row], n: usize, cap: usize) -> bool {
    let demand: usize = group.iter().map(|&(_, d)| d).sum();
    let peak = (0..n)
        .map(|x| group.iter().map(|&(h, _)| load(x, h)).sum::<usize>())
        .max()
        .unwrap_or(0);
    peak > 0 && demand > cap.saturating_sub(2) * peak
}

// Every high factor is killed by some group. Two distinct high factors
// sharing a killing group cannot occur together, nor can a repeated one.
fn patterns(p: &Problem, b: &Budget) -> Option<Vec<Vec<usize>>> {
    let high: Vec<_> = (1..p.costs.len()).filter(|&x| p.costs[x] > 1).collect();
    let mut killed = vec![vec![0u64; p.groups.len().div_ceil(64)]; p.costs.len()];
    for (i, g) in p.groups.iter().enumerate() {
        if b.expired() {
            return None;
        }
        for &x in &high {
            if g.iter().all(|&(h, _)| load(x, h) == 0) {
                killed[x][i / 64] |= 1 << (i % 64);
            }
        }
    }
    let mut edges = vec![vec![false; p.costs.len()]; p.costs.len()];
    for &x in &high {
        if b.expired() || killed[x].iter().all(|&v| v == 0) {
            return None;
        }
        for &y in &high {
            edges[x][y] = killed[x].iter().zip(&killed[y]).all(|(i, j)| i & j == 0);
        }
    }
    struct Cases<'a> {
        budget: &'a Budget,
        visited: usize,
        labels: usize,
        sets: Vec<Box<[u16]>>,
    }
    fn visit(
        p: &Problem,
        edges: &[Vec<bool>],
        cand: &[usize],
        charge: usize,
        s: &mut Vec<u16>,
        out: &mut Cases<'_>,
    ) -> Option<()> {
        out.visited += 1;
        if out.visited > 1_500_000 || (out.visited % 1024 == 0 && out.budget.expired()) {
            return None;
        }
        if p.cap + charge >= p.flat {
            out.labels += s.len();
            if out.sets.len() >= 600_000 || out.labels > 6_000_000 {
                return None;
            }
            out.sets.push(s.as_slice().into());
        }
        if s.len() == p.cap {
            return Some(());
        }
        for (i, &x) in cand.iter().enumerate() {
            let next: Vec<_> = cand[i + 1..]
                .iter()
                .copied()
                .filter(|&y| edges[x][y])
                .collect();
            s.push(x as u16);
            visit(p, edges, &next, charge + p.costs[x] - 1, s, out)?;
            s.pop();
        }
        Some(())
    }
    let mut cases = Cases {
        budget: b,
        visited: 0,
        labels: 0,
        sets: vec![],
    };
    visit(p, &edges, &high, 0, &mut vec![], &mut cases)?;
    let all = cases.sets;
    let maps: Vec<Vec<_>> = p
        .actions
        .iter()
        .map(|(_, m)| (0..p.costs.len()).map(|x| image(&m[0], x)).collect())
        .collect();
    // At most ten label bits. Borrow each stored set for orbit lookup so
    // the traversal order does not require a second copy of the graph.
    let mut todo: HashSet<&[u16]> = all.iter().map(AsRef::as_ref).collect();
    let mut reps = vec![];
    let mut processed = 0;
    let mut next = Vec::new();
    for s in &all {
        if !todo.remove(s.as_ref()) {
            continue;
        }
        let mut stack = vec![s.as_ref()];
        if reps.len() >= 512 || b.expired() {
            return None;
        }
        while let Some(t) = stack.pop() {
            processed += 1;
            if processed % 1024 == 0 && b.expired() {
                return None;
            }
            for map in &maps {
                next.clear();
                next.extend(t.iter().map(|&x| map[usize::from(x)] as u16));
                next.sort_unstable();
                if let Some(other) = todo.take(next.as_slice()) {
                    stack.push(other);
                }
            }
        }
        reps.push(s.iter().copied().map(usize::from).collect());
    }
    Some(reps)
}

fn table(rows: &[Row], fixed: &[usize], variables: &[usize], slots: usize) -> Lp {
    let rhs: Vec<_> = rows
        .iter()
        .map(|&(h, d)| d as f64 - fixed.iter().map(|&x| load(x, h)).sum::<usize>() as f64)
        .collect();
    let left: Vec<Vec<f64>> = variables
        .iter()
        .map(|&x| rows.iter().map(|&(h, _)| load(x, h) as f64).collect())
        .collect();
    Lp::new(left, rhs, slots)
}

// For bits a,b,c, four times min(2,a+b+c) is three times the sum of
// the bits, plus the three pairwise XORs, minus the three-way XOR.
fn separate(p: &Problem, fixed: &[usize], vars: &[usize], budget: &Budget) -> Vec<Row> {
    let slots = p.cap - fixed.len();
    let mut rows = p.base.clone();
    if p.extra.is_empty() {
        return rows;
    }
    for _ in 0..7 {
        let mut lp = table(&rows, fixed, vars, slots);
        if budget.expired() || lp.optimize(budget) {
            break;
        }
        let w: Vec<_> = (0..p.costs.len())
            .map(|h| {
                fixed.iter().map(|&x| load(x, [h, 0, 0])).sum::<usize>() as f64
                    + vars
                        .iter()
                        .enumerate()
                        .map(|(i, &x)| load(x, [h, 0, 0]) as f64 * lp.value(i))
                        .sum::<f64>()
            })
            .collect();
        let mut best = vec![(1e-7, ([0; 3], 0)); w.len()];
        for &row @ ([x, y, z], d) in &p.extra {
            let gap = 4.0 * d as f64 - 3.0 * (w[x] + w[y] + w[z]) - w[x ^ y] - w[x ^ z] - w[y ^ z]
                + w[x ^ y ^ z];
            if gap > best[z].0 {
                best[z] = (gap, row);
            }
        }
        let count = rows.len();
        rows.extend(
            best.into_iter()
                .filter(|(_, (_, d))| *d != 0)
                .map(|(_, r)| r),
        );
        if rows.len() == count {
            break;
        }
    }
    rows
}

// Maximize residual demand over nonnegative row prices with one unit
// of capacity per free direction. Slack and negative unit columns encode
// lower and upper multiplicities. A split changes just the objective.
#[derive(Clone)]
struct Lp {
    a: Vec<Vec<f64>>,
    basic: Vec<usize>,
    lo: Vec<usize>,
    hi: Vec<usize>,
    slots: usize,
    n: usize,
    m: usize,
}
impl Lp {
    fn new(mut a: Vec<Vec<f64>>, rhs: Vec<f64>, slots: usize) -> Self {
        let m = a.len();
        let n = rhs.len() + 2 * m;
        for (i, v) in a.iter_mut().enumerate() {
            v.resize(n + 1, 0.0);
            v[n] = 1.0;
            v[n - 2 * m + i] = 1.0;
            v[n - m + i] = -1.0;
        }
        let mut c: Vec<_> = rhs.into_iter().map(|v| -v).collect();
        c.resize(n - m, 0.0);
        c.resize(n, slots as f64);
        c.push(0.0);
        a.push(c);
        Self {
            a,
            basic: (n - 2 * m..n - m).collect(),
            lo: vec![0; m],
            hi: vec![slots; m],
            slots,
            n,
            m,
        }
    }
    fn value(&self, i: usize) -> f64 {
        self.a[self.m][self.n - 2 * self.m + i] + self.lo[i] as f64
    }
    fn split(&mut self, i: usize, b: usize, upper: bool) {
        let (j, delta) = if upper {
            let z = self.hi[i] - b;
            self.hi[i] = b;
            (self.n - self.m + i, z)
        } else {
            let z = b - self.lo[i];
            self.lo[i] = b;
            (self.n - 2 * self.m + i, z)
        };
        self.a[self.m][j] -= delta as f64;
        if let Some(t) = self.basic.iter().position(|&x| x == j) {
            let (r, obj) = self.a.split_at_mut(self.m);
            for (v, w) in obj[0].iter_mut().zip(&r[t]) {
                *v += delta as f64 * w;
            }
        }
    }
    fn optimize(&mut self, budget: &Budget) -> bool {
        let n = self.n;
        let m = self.m;
        for step in 0..1000 {
            if step % 16 == 0 && budget.expired() {
                return false;
            }
            if self.a[m][n] > self.slots as f64 + 1e-7 {
                return true;
            }
            let mut j = 0;
            let mut val = -1e-8;
            for (i, &v) in self.a[m][..n].iter().enumerate() {
                if v < val {
                    val = v;
                    j = i;
                }
            }
            if val >= -1e-8 {
                return false;
            }
            let ratio = |i: usize| self.a[i][n] / self.a[i][j];
            let Some(p) = (0..m)
                .filter(|&i| self.a[i][j] > 1e-9)
                .min_by(|&u, &v| ratio(u).total_cmp(&ratio(v)))
            else {
                return false;
            };
            self.basic[p] = j;
            let z = self.a[p][j];
            for x in &mut self.a[p] {
                *x /= z;
            }
            let row = self.a[p].clone();
            for (i, v) in self.a.iter_mut().enumerate() {
                if i == p {
                    continue;
                }
                let b = v[j];
                if b.abs() < 1e-10 {
                    continue;
                }
                for (q, x) in v.iter_mut().zip(&row) {
                    *q -= b * x;
                }
            }
        }
        false
    }
    fn branch(
        &mut self,
        rows: &[Row],
        vars: &[usize],
        out: &mut String,
        nodes: &mut usize,
        depth: usize,
        budget: &Budget,
    ) -> bool {
        if *nodes >= 10000
            || depth > 64
            || budget.expired()
            || out.len() > sudriter_cert::shared_products::MAX_BYTES
            || (depth + 1) * (self.n + 1) * (self.m + 1) > 10_000_000
        {
            return false;
        }
        *nodes += 1;
        if self.optimize(budget) {
            let mut prices = vec![];
            for (i, &j) in self.basic.iter().enumerate() {
                if j >= rows.len() {
                    continue;
                }
                let price = (self.a[i][self.n] * (1u64 << 40) as f64).round() as u64;
                if price > 0 {
                    prices.push((rows[j].0, price));
                }
            }
            write!(out, "L ").unwrap();
            emit(out, &prices);
            return true;
        }
        let mut best = None;
        let mut quality = 1e-6;
        for i in 0..self.m {
            let w = self.value(i);
            let q = (w - w.round()).abs();
            if q > quality && w >= self.lo[i] as f64 && w < self.hi[i] as f64 {
                best = Some((i, w.floor() as usize));
                quality = q;
            }
        }
        let Some((i, b)) = best else {
            return false;
        };
        writeln!(out, "B {} {b}", vars[i]).unwrap();
        let mut child = self.clone();
        child.split(i, b, true);
        if !child.branch(rows, vars, out, nodes, depth + 1, budget) {
            return false;
        }
        self.split(i, b + 1, false);
        self.branch(rows, vars, out, nodes, depth + 1, budget)
    }
}
fn emit(out: &mut String, rows: &[(Masks, u64)]) {
    write!(out, "{}", rows.len()).unwrap();
    for &([x, y, z], w) in rows {
        write!(out, " {x} {y} {z} {w}").unwrap();
    }
    out.push('\n');
}

pub fn propose(p: &Problem, budget: &Budget) -> Option<String> {
    if p.cap < 2 || budget.expired() || p.base.len() > 4096 || p.groups.len() > 4096 {
        return None;
    }
    let reps = patterns(p, budget)?;
    let mut out = format!("SP1 {} {} {}\n", p.cap, p.phi.len(), p.phi[0].len());
    for (i, x) in p.phi.iter().flatten().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write!(out, "{x}").unwrap();
    }
    writeln!(out, "\n{}", p.actions.len()).unwrap();
    for (swap, maps) in &p.actions {
        write!(out, "{}", usize::from(*swap)).unwrap();
        for x in maps.iter().flatten() {
            write!(out, " {x}").unwrap();
        }
        out.push('\n');
    }
    writeln!(out, "{}", p.groups.len()).unwrap();
    for group in &p.groups {
        emit(
            &mut out,
            &group.iter().map(|&(h, _)| (h, 1)).collect::<Vec<_>>(),
        );
    }
    writeln!(out, "{}", reps.len()).unwrap();
    let vars: Vec<_> = (1..p.costs.len()).filter(|&x| p.costs[x] <= 1).collect();
    if vars.len() > 128 {
        return None;
    }
    let mut n = 0;
    for fixed in &reps {
        if budget.expired() {
            return None;
        }
        write!(out, "H {}", fixed.len()).unwrap();
        for x in fixed {
            write!(out, " {x}").unwrap();
        }
        out.push('\n');
        let rows = separate(p, fixed, &vars, budget);
        let mut lp = table(&rows, fixed, &vars, p.cap - fixed.len());
        if !lp.branch(&rows, &vars, &mut out, &mut n, 0, budget) {
            return None;
        }
    }
    Some(out)
}
