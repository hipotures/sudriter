//! SDT v2 shared factor counts. Only integer inequalities are trusted.
//! The caller supplies the tensor and cap independently of the certificate.
use crate::TensorF2;
use anyhow::ensure;
use std::collections::HashSet;

/// The SP1 substream includes the cap, block masks, symmetry generators,
/// conflict groups and a preorder interval tree per representative.
/// SDT binds the complete payload to the caller's tensor and cap.
pub const MAX_BYTES: usize = 4 << 20;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness(Box<str>);
impl Witness {
    pub fn new(proof: String) -> anyhow::Result<Self> {
        ensure!(
            proof.len() <= MAX_BYTES && proof.starts_with("SP1 ") && proof.is_ascii(),
            "invalid shared products payload"
        );
        Ok(Self(proof.into_boxed_str()))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

pub fn verify(t: &TensorF2, axis: usize, cap: usize, w: &Witness) -> anyhow::Result<()> {
    t.validate()?;
    ensure!(
        axis < 3 && t.dims[axis] <= 10,
        "unsupported shared products axis"
    );
    let t = crate::inverse_triple::oriented(t, axis);
    let [a, b, c] = t.dims;
    let input = Tensor {
        a,
        b,
        c,
        bits: t.bits.into_iter().map(|x| x as usize).collect(),
    };
    check(&input, cap, &w.0).map_err(anyhow::Error::msg)?;
    Ok(())
}

type Result<T> = std::result::Result<T, String>;
macro_rules! require {
    ($ok:expr,$text:expr) => {
        if !($ok) {
            return Err($text.into());
        }
    };
}

struct Reader<'a>(std::str::SplitWhitespace<'a>);
impl<'a> Reader<'a> {
    fn token(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated stream".to_owned())
    }
    fn num(&mut self, limit: usize) -> Result<usize> {
        let v = self
            .token()?
            .parse::<usize>()
            .map_err(|_| "invalid unsigned integer")?;
        require!(v <= limit, "integer out of bounds");
        Ok(v)
    }
    fn vec(&mut self, n: usize, bound: usize) -> Result<Vec<usize>> {
        (0..n).map(|_| self.num(bound)).collect()
    }
    fn end(&mut self) -> Result<()> {
        require!(self.0.next().is_none(), "trailing data");
        Ok(())
    }
}

fn rank(rows: impl IntoIterator<Item = u128>) -> usize {
    let mut pivot = [0; 128];
    let mut d = 0;
    for mut x in rows {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if pivot[i] == 0 {
                pivot[i] = x;
                d += 1;
                break;
            }
            x ^= pivot[i];
        }
    }
    d
}
fn dimension(rows: &[usize]) -> usize {
    rank(rows.iter().map(|&v| v as u128))
}
fn apply(rows: &[usize], mut x: usize) -> usize {
    let mut out = 0;
    while x != 0 {
        out ^= rows[x.trailing_zeros() as usize];
        x &= x - 1;
    }
    out
}
fn inner(m: &[usize], width: usize) -> Vec<usize> {
    // Row reduction with a matching row of coefficients for each pivot.
    let mut piv = vec![(0, 0); width];
    for (i, &v) in m.iter().enumerate() {
        let (mut x, mut y) = (v, 1usize << i);
        while x != 0 {
            let slot = &mut piv[x.trailing_zeros() as usize];
            if slot.0 == 0 {
                *slot = (x, y);
                break;
            }
            x ^= slot.0;
            y ^= slot.1;
        }
    }
    (0..width)
        .map(|j| {
            let (mut x, mut y) = (1usize << j, 0);
            for (i, &(p, q)) in piv.iter().enumerate() {
                if x >> i & 1 != 0 {
                    x ^= p;
                    y ^= q;
                }
            }
            y
        })
        .collect()
}
fn valid_inner(m: &[usize], g: &[usize]) -> bool {
    m.iter().all(|&x| apply(m, apply(g, x)) == x)
}

struct Tensor {
    a: usize,
    b: usize,
    c: usize,
    bits: Vec<usize>,
}
impl Tensor {
    #[cfg(test)]
    fn parse(s: &str) -> Result<Self> {
        let mut r = Reader(s.split_whitespace());
        let (a, b, c) = (r.num(10)?, r.num(32)?, r.num(32)?);
        require!(a * b * c > 0, "empty axis");
        let bits = r.vec(a * b, ((1u64 << c) - 1) as usize)?;
        r.end()?;
        Ok(Self { a, b, c, bits })
    }
    fn slice(&self, h: usize) -> Vec<usize> {
        let mut rows = vec![0; self.b];
        for i in 0..self.a {
            if h >> i & 1 != 0 {
                for (v, w) in rows.iter_mut().zip(&self.bits[i * self.b..]) {
                    *v ^= w;
                }
            }
        }
        rows
    }
    // Columns give the images of basis vectors. An optional swap of the
    // last two modes follows the three invertible maps.
    fn action(&self, r: &mut Reader, cost: &[usize]) -> Result<Vec<usize>> {
        let swap = r.num(1)? != 0;
        require!(!swap || self.b == self.c, "invalid interchange");
        let mut map = Vec::new();
        for d in [self.a, self.b, self.c] {
            let cols = r.vec(d, ((1u64 << d) - 1) as usize)?;
            require!(dimension(&cols) == d, "singular action");
            map.push(cols);
        }
        let mut image = vec![0; self.bits.len()];
        for i in 0..self.a {
            for j in 0..self.b {
                let w = apply(&map[2], self.bits[i * self.b + j]);
                if w == 0 {
                    continue;
                }
                for k in 0..self.a {
                    if map[0][i] >> k & 1 == 0 {
                        continue;
                    }
                    let (y, z) = if swap { (w, map[1][j]) } else { (map[1][j], w) };
                    for l in 0..self.b {
                        if y >> l & 1 != 0 {
                            image[k * self.b + l] ^= z;
                        }
                    }
                }
            }
        }
        require!(image == self.bits, "action changes the tensor");
        let first: Vec<_> = (0..cost.len()).map(|x| apply(&map[0], x)).collect();
        require!(
            first.iter().enumerate().all(|(i, &v)| cost[i] == cost[v]),
            "action changes charges"
        );
        // Preimages suffice. A model in the preimage would yield a
        // model in the already refuted case by the checked forward map.
        let mut back = vec![0; cost.len()];
        for (i, x) in first.into_iter().enumerate() {
            back[x] = i;
        }
        Ok(back)
    }
}
struct Data {
    matrices: Vec<Vec<usize>>,
    g: Vec<Vec<usize>>,
    ranks: Vec<usize>,
    cost: Vec<usize>,
    flat: usize,
    cap: usize,
}
impl Data {
    fn read(t: &Tensor, cap: usize, r: &mut Reader) -> Result<Self> {
        require!(
            r.token()? == "SP1" && (2..=128).contains(&cap) && r.num(128)? == cap,
            "header or cap"
        );
        let (d, e) = (r.num(8)?, r.num(8)?);
        require!(d * e > 0 && d * t.b <= 128 && e * t.c <= 128, "block shape");
        let n = 1 << t.a;
        let phi = r.vec(d * e, n - 1)?;
        let matrices: Vec<_> = (0..n).map(|h| t.slice(h)).collect();
        let g: Vec<_> = matrices.iter().map(|m| inner(m, t.c)).collect();
        require!(
            matrices.iter().zip(&g).all(|(m, v)| valid_inner(m, v)),
            "inner inverse"
        );
        let ranks = matrices.iter().map(|m| dimension(m)).collect();
        let mut block = vec![0u128; d * t.b];
        for j in 0..d {
            for k in 0..e {
                for (i, &v) in matrices[phi[j * e + k]].iter().enumerate() {
                    block[j * t.b + i] |= (v as u128) << (k * t.c);
                }
            }
        }
        let flat = rank(block);
        let cost = (0..n)
            .map(|x| {
                rank(phi.chunks_exact(e).map(|row| {
                    row.iter().fold(0u128, |m, &h| {
                        (m << 1) | u128::from((h & x).count_ones() % 2)
                    })
                }))
            })
            .collect();
        Ok(Self {
            matrices,
            g,
            ranks,
            cost,
            flat,
            cap,
        })
    }

    // Every summand is charged at most twice by a compatible triple.
    // The rank of a single contraction uses the special row (x,0,0).
    fn prices(&self, r: &mut Reader, stats: &mut Stats) -> Result<(u128, Vec<u128>)> {
        let n = self.cost.len();
        // 256 u64 weights, demands <= 96 and at most 128 slots fit u128.
        let mut demand = 0;
        let mut load = vec![0; n];
        let count = r.num(256)?;
        require!(count > 0, "empty price list");
        require!(stats.rows + count <= 131_072, "price budget");
        for _ in 0..count {
            let (x, y, z) = (r.num(n - 1)?, r.num(n - 1)?, r.num(n - 1)?);
            let weight = r.token()?.parse::<u64>().map_err(|_| "bad price")? as u128;
            require!(x != 0 && weight != 0, "zero mask or price");
            let sum: Vec<_> = self.g[x]
                .iter()
                .zip(&self.g[y])
                .map(|(a, b)| a ^ b)
                .collect();
            require!(
                valid_inner(&self.matrices[z], &sum),
                "third inverse identity"
            );
            if y != 0 && self.ranks[z] < self.ranks[x] {
                stats.mixed += 1;
            }
            demand += weight * ((self.ranks[x] + self.ranks[y] + self.ranks[z]) as u128);
            for (v, c) in load.iter_mut().enumerate() {
                let bits = ((v & x).count_ones() & 1)
                    + ((v & y).count_ones() & 1)
                    + ((v & z).count_ones() & 1);
                *c += weight * u128::from(bits.min(2));
            }
        }
        stats.rows += count;
        Ok((demand, load))
    }

    fn conflicts(&self, r: &mut Reader, stats: &mut Stats) -> Result<Vec<Vec<bool>>> {
        let n = self.cost.len();
        let mut bad = vec![vec![false; n]; n];
        stats.groups = r.num(4096)?;
        for _ in 0..stats.groups {
            let (demand, load) = self.prices(r, stats)?;
            let peak = load.iter().copied().max().unwrap();
            require!(
                demand > (self.cap - 2) as u128 * peak,
                "two lost positions still allowed"
            );
            let zero: Vec<_> = (1..n).filter(|&v| load[v] == 0).collect();
            stats.pairs += zero.len() * zero.len();
            require!(stats.pairs <= 64_000_000, "pair budget");
            for &x in &zero {
                for &y in &zero {
                    bad[x][y] = true;
                }
            }
        }
        for (x, &cost) in self.cost.iter().enumerate() {
            if cost > 1 {
                require!(bad[x][x], "unbounded high multiplicity");
            }
        }
        Ok(bad)
    }
    fn tree(
        &self,
        r: &mut Reader,
        case: &[usize],
        lo: &mut [usize],
        hi: &mut [usize],
        depth: usize,
        stats: &mut Stats,
    ) -> Result<()> {
        require!(depth <= 64, "branch depth");
        stats.depth = stats.depth.max(depth);
        match r.token()? {
            "B" => {
                let x = r.num(self.cost.len() - 1)?;
                let k = r.num(self.cap)?;
                require!(
                    x != 0 && self.cost[x] <= 1 && lo[x] <= k && k < hi[x],
                    "improper split"
                );
                let (l, u) = (lo[x], hi[x]);
                hi[x] = k;
                self.tree(r, case, lo, hi, depth + 1, stats)?;
                hi[x] = u;
                lo[x] = k + 1;
                self.tree(r, case, lo, hi, depth + 1, stats)?;
                lo[x] = l;
                stats.splits += 1;
            }
            "L" => {
                let (demand, load) = self.prices(r, stats)?;
                let mut slots = self.cap - case.len();
                let mut fixed: u128 = case.iter().map(|&x| load[x]).sum();
                let mut order = vec![];
                for (x, &c) in self.cost.iter().enumerate().skip(1) {
                    if c > 1 {
                        continue;
                    }
                    require!(lo[x] <= slots, "inconsistent lower counts");
                    slots -= lo[x];
                    fixed += lo[x] as u128 * load[x];
                    order.push((load[x], hi[x] - lo[x]));
                }
                // The marginal price is the last paid unit, or zero if
                // there is spare capacity. Evaluate Shared.upper exactly.
                order.sort_unstable_by(|a, b| b.cmp(a));
                let mut remaining = slots;
                let mut price = 0;
                for &(unit, free) in &order {
                    if remaining <= free {
                        price = unit;
                        break;
                    }
                    remaining -= free;
                }
                let upper = fixed
                    + slots as u128 * price
                    + order
                        .iter()
                        .map(|&(v, k)| v.saturating_sub(price) * k as u128)
                        .sum::<u128>();
                require!(
                    demand > upper,
                    format!("no strict gap for {case:?} at depth {depth}, {demand} <= {upper}")
                );
                stats.leaves += 1;
            }
            _ => return Err("unknown branch tag".into()),
        }
        Ok(())
    }
}
#[derive(Debug, Default)]
struct Stats {
    visited: usize,
    pairs: usize,
    work: usize,
    groups: usize,
    sets: usize,
    reps: usize,
    splits: usize,
    leaves: usize,
    depth: usize,
    rows: usize,
    mixed: usize,
}
fn cover(
    data: &Data,
    bad: &[Vec<bool>],
    proven: &HashSet<Box<[u16]>>,
    candidates: &[usize],
    s: &mut Vec<u16>,
    charge: usize,
    stats: &mut Stats,
) -> Result<()> {
    stats.visited += 1;
    require!(stats.visited <= 4_000_000, "case enumeration budget");
    if charge + data.cap >= data.flat {
        require!(proven.contains(s.as_slice()), "uncovered high set");
        stats.sets += 1;
    }
    if s.len() == data.cap {
        return Ok(());
    }
    // Intersect with the forward neighbours instead of rescanning every
    // label at each depth. Include nonmaximal cliques as well.
    stats.work += candidates.len() * candidates.len();
    require!(stats.work <= 400_000_000, "clique work budget");
    for (i, &x) in candidates.iter().enumerate() {
        let next: Vec<_> = candidates[i + 1..]
            .iter()
            .copied()
            .filter(|&y| !bad[x][y])
            .collect();
        s.push(x as u16);
        cover(
            data,
            bad,
            proven,
            &next,
            s,
            charge + data.cost[x] - 1,
            stats,
        )?;
        s.pop();
    }
    Ok(())
}
fn check(t: &Tensor, cap: usize, proof: &str) -> Result<Stats> {
    require!(proof.len() <= MAX_BYTES, "oversized proof");
    let mut r = Reader(proof.split_whitespace());
    let data = Data::read(t, cap, &mut r)?;
    let mut maps = vec![];
    for _ in 0..r.num(64)? {
        maps.push(t.action(&mut r, &data.cost)?);
    }
    let mut stats = Stats::default();
    let bad = data.conflicts(&mut r, &mut stats)?;
    let mut proven = HashSet::new();
    let mut labels = 0usize;
    let mut transports = 0usize;
    stats.reps = r.num(65536)?;
    for _ in 0..stats.reps {
        require!(r.token()? == "H", "missing high set");
        let h = r.num(cap)?;
        let case = r.vec(h, data.cost.len() - 1)?;
        require!(
            case.windows(2).all(|w| w[0] < w[1]) && case.iter().all(|&v| data.cost[v] > 1),
            "invalid high set"
        );
        let key: Box<[_]> = case.iter().map(|&v| v as u16).collect();
        require!(proven.insert(key.clone()), "repeated representative");
        labels += h;
        let mut lo = vec![0; data.cost.len()];
        let mut hi = vec![cap; data.cost.len()];
        data.tree(&mut r, &case, &mut lo, &mut hi, 0, &mut stats)?;
        let mut stack = vec![key];
        let mut pre = vec![0u16; h];
        while let Some(s) = stack.pop() {
            for g in &maps {
                transports += s.len() + 1;
                require!(transports <= 80_000_000, "action budget");
                for (u, &v) in pre.iter_mut().zip(&s) {
                    *u = g[usize::from(v)] as u16;
                }
                pre.sort_unstable();
                if !proven.contains(pre.as_slice()) {
                    proven.insert(pre.as_slice().into());
                    labels += h;
                    require!(
                        proven.len() <= 1_000_000 && labels <= 12_000_000,
                        "orbit bound"
                    );
                    stack.push(pre.as_slice().into());
                }
            }
        }
    }
    r.end()?;
    let high: Vec<_> = (1..data.cost.len()).filter(|&v| data.cost[v] > 1).collect();
    cover(&data, &bad, &proven, &high, &mut vec![], 0, &mut stats)?;
    require!(stats.sets == proven.len(), "redundant high set");
    Ok(stats)
}

#[cfg(test)]
mod controls;
