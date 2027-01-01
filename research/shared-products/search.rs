//! Research prover. The floating-point search only proposes integer certificates.
//! All graph and numerical claims must pass check.rs on the original tensor.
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

fn load(x: usize, h: Masks) -> usize {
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
pub fn pair_groups(p: &Problem) -> usize {
    p.groups
        .iter()
        .filter(|group| {
            let demand: usize = group.iter().map(|&(_, d)| d).sum();
            let peak = (0..p.costs.len())
                .map(|x| group.iter().map(|&(h, _)| load(x, h)).sum::<usize>())
                .max()
                .unwrap_or(0);
            peak > 0 && demand > p.cap.saturating_sub(2) * peak
        })
        .count()
}

// Every high factor is killed by some group. Two distinct high factors
// sharing a killing group cannot occur together, nor can a repeated one.
fn patterns(p: &Problem) -> Option<Vec<(Vec<usize>, usize)>> {
    let high: Vec<_> = (1..p.costs.len()).filter(|&x| p.costs[x] > 1).collect();
    let killed: Vec<Vec<_>> = (0..p.costs.len())
        .map(|x| {
            p.groups
                .iter()
                .enumerate()
                .filter(|(_, g)| g.iter().all(|&(h, _)| load(x, h) == 0))
                .map(|(i, _)| i)
                .collect()
        })
        .collect();
    let mut edges = vec![vec![false; p.costs.len()]; p.costs.len()];
    for &x in &high {
        if killed[x].is_empty() {
            return None;
        }
        for &y in &high {
            edges[x][y] = killed[x].iter().all(|i| !killed[y].contains(i));
        }
    }
    fn visit(
        p: &Problem,
        edges: &[Vec<bool>],
        cand: &[usize],
        charge: usize,
        s: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if p.cap + charge >= p.flat {
            out.push(s.clone());
        }
        if s.len() == p.cap {
            return;
        }
        for (i, &x) in cand.iter().enumerate() {
            let next: Vec<_> = cand[i + 1..]
                .iter()
                .copied()
                .filter(|&y| edges[x][y])
                .collect();
            s.push(x);
            visit(p, edges, &next, charge + p.costs[x] - 1, s, out);
            s.pop();
        }
    }
    let mut all = vec![];
    visit(p, &edges, &high, 0, &mut vec![], &mut all);
    println!(
        "{} high directions, {} compatible pairs, {} candidate sets",
        high.len(),
        edges.iter().flatten().filter(|&&v| v).count() / 2,
        all.len()
    );
    let maps: Vec<Vec<_>> = p
        .actions
        .iter()
        .map(|(_, m)| (0..p.costs.len()).map(|x| image(&m[0], x)).collect())
        .collect();
    let mut todo: HashSet<_> = all.iter().cloned().collect();
    let mut reps = vec![];
    for s in all {
        if !todo.remove(&s) {
            continue;
        }
        let mut stack = vec![s.clone()];
        let mut size = 0;
        while let Some(t) = stack.pop() {
            size += 1;
            for map in &maps {
                let mut next: Vec<_> = t.iter().map(|&x| map[x]).collect();
                next.sort_unstable();
                if todo.remove(&next) {
                    stack.push(next);
                }
            }
        }
        reps.push((s, size));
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
fn separate(p: &Problem, fixed: &[usize], vars: &[usize]) -> Vec<Row> {
    let slots = p.cap - fixed.len();
    let mut rows = p.base.clone();
    if p.extra.is_empty() {
        return rows;
    }
    for _ in 0..7 {
        let mut lp = table(&rows, fixed, vars, slots);
        if lp.optimize() {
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
    fn optimize(&mut self) -> bool {
        let n = self.n;
        let m = self.m;
        for _ in 0..1000 {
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
    ) -> bool {
        if *nodes > 10000 || depth > 64 {
            return false;
        }
        *nodes += 1;
        if self.optimize() {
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
        if !child.branch(rows, vars, out, nodes, depth + 1) {
            return false;
        }
        self.split(i, b + 1, false);
        self.branch(rows, vars, out, nodes, depth + 1)
    }
}
fn emit(out: &mut String, rows: &[(Masks, u64)]) {
    write!(out, "{}", rows.len()).unwrap();
    for &([x, y, z], w) in rows {
        write!(out, " {x} {y} {z} {w}").unwrap();
    }
    out.push('\n');
}

pub fn propose(p: &Problem) -> Option<String> {
    if p.cap < 2 || pair_groups(p) != p.groups.len() {
        return None;
    }
    let reps = patterns(p)?;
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
    for (i, (fixed, size)) in reps.iter().enumerate() {
        write!(out, "H {}", fixed.len()).unwrap();
        for x in fixed {
            write!(out, " {x}").unwrap();
        }
        out.push('\n');
        let rows = separate(p, fixed, &vars);
        let mut lp = table(&rows, fixed, &vars, p.cap - fixed.len());
        let mut n = 0;
        let ok = lp.branch(&rows, &vars, &mut out, &mut n, 0);
        println!(
            "case {i} orbit {size} nodes {n} rows {} proposed {ok}",
            rows.len()
        );
        if !ok {
            return None;
        }
    }
    Some(out)
}
