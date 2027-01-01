//! Separate benchmark replay using the production MM generator and SDT library.
//! Assumes the particular projection layout of example.rs, checked below.
//! Does not import the numerical search or the standalone SP1 checker.
use std::collections::{BTreeSet, HashSet};
use sudriter_cert::{
    factor_rank_coverage::flat,
    image,
    inverse_triple::{Row, Witness},
};
use sudriter_core::{generate, ones, parity, rank, Step, TensorF2};

fn numbers(line: &str) -> Vec<usize> {
    line.split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect()
}
fn num(lines: &mut std::str::Lines) -> usize {
    lines.next().unwrap().parse().unwrap()
}
fn parse_prices(line: &str) -> Vec<([u32; 3], i128)> {
    let v = numbers(line);
    assert_eq!(v.len(), 1 + 4 * v[0]);
    v[1..]
        .chunks_exact(4)
        .map(|p| {
            assert!(p[3] > 0 && p[..3].iter().all(|&x| x < 512));
            ([p[0] as u32, p[1] as u32, p[2] as u32], p[3] as i128)
        })
        .collect()
}
fn rows(h: u32) -> [u32; 3] {
    [h & 7, (h >> 3) & 7, h >> 6]
}
fn verify_maps(t: &TensorF2, lines: &mut std::str::Lines) -> Vec<Vec<u32>> {
    (0..num(lines))
        .map(|_| {
            let raw = numbers(lines.next().unwrap());
            assert_eq!(raw.len(), 28);
            let mut g = t.clone();
            let mut first = vec![];
            for (i, u) in raw[1..].chunks_exact(9).enumerate() {
                let v: Vec<_> = (0..9)
                    .map(|bit| {
                        (0..9)
                            .map(|j| (((u[j] >> bit) & 1) as u32) << j)
                            .sum::<u32>()
                    })
                    .collect();
                assert!(generate::inverse(&v).is_some());
                if i == 0 {
                    first = (0..512).map(|x| image(&v, x)).collect();
                }
                g = g.map(i, &v);
            }
            if raw[0] == 1 {
                g = g.permute([0, 2, 1]);
            } else {
                assert_eq!(raw[0], 0);
            }
            assert_eq!(&g, t);
            assert!((0..512).all(|x| rank(rows(x)) == rank(rows(first[x as usize]))));
            first
        })
        .collect()
}

struct Audit {
    tensor: TensorF2,
    inv: Vec<Option<Vec<u32>>>,
    dims: Vec<i128>,
    masks: BTreeSet<[u32; 3]>,
    blocked: Vec<[u64; 3]>,
    orbits: HashSet<Vec<u32>>,
    low: Vec<u32>,
    leaves: usize,
}
impl Audit {
    fn group(&mut self, tests: &[([u32; 3], i128)]) {
        let basis = tests[0].0.to_vec();
        let mut labels = std::collections::BTreeMap::new();
        for m in 1u8..8 {
            let h = ones(m.into()).fold(0, |x, i| x ^ basis[i]);
            labels.insert(h, m);
        }
        let q = self.tensor.map(0, &basis);
        let mut w = Witness {
            basis: vec![1, 2, 4],
            rows: vec![],
        };
        for &(triple, price) in tests {
            let [x, y, _] = triple;
            w.rows.push(Row {
                masks: triple.map(|z| labels[&z]),
                price: price.try_into().unwrap(),
                g: self.inv[x as usize].clone().unwrap(),
                h: self.inv[y as usize].clone().unwrap(),
            });
        }
        let step = Step::InverseTriple(0, Box::new(w));
        let bytes = sudriter_cert::encode(&q, 17, &step).unwrap().0;
        assert_eq!(sudriter_cert::verify_bytes(&q, 17, &bytes).unwrap().0, step);
        let j = self.masks.len();
        assert!(self.masks.insert(basis.clone().try_into().unwrap()));
        for x in 1..512 {
            if image(&basis, x) == 0 {
                self.blocked[x as usize][j / 64] |= 1 << (j % 64);
            }
        }
    }

    fn tree(
        &mut self,
        lines: &mut std::str::Lines,
        high: &[u32],
        lo: &mut [usize],
        hi: &mut [usize],
    ) {
        let line = lines.next().unwrap();
        if let Some(b) = line.strip_prefix("B ") {
            let v = numbers(b);
            let [x, b]: [usize; 2] = v.try_into().unwrap();
            assert!(self.low.contains(&(x as u32)) && lo[x] <= b && b < hi[x]);
            let (l, h) = (lo[x], hi[x]);
            hi[x] = b;
            self.tree(lines, high, lo, hi);
            hi[x] = h;
            lo[x] = b + 1;
            self.tree(lines, high, lo, hi);
            lo[x] = l;
            return;
        }
        self.leaves += 1;
        let items = parse_prices(line.strip_prefix("L ").unwrap());
        let mut need = 0i128;
        for &(masks, w) in &items {
            let [x, y, z] = masks;
            if y != 0 || z != 0 {
                let u = self.inv[x as usize].clone().unwrap();
                let v = self.inv[y as usize].clone().unwrap();
                let q = self.tensor.map(0, &masks);
                let witness = Witness {
                    basis: vec![1, 2, 4],
                    rows: vec![Row {
                        masks: [1, 2, 4],
                        price: 1,
                        g: u,
                        h: v,
                    }],
                };
                // This checks the three actual inner inverses on the projected
                // tensor even if the original masks were dependent.
                let demand: i128 = masks.iter().map(|&m| self.dims[m as usize]).sum();
                assert_eq!(witness.lower(&q).unwrap(), ((demand + 1) / 2) as usize);
            }
            need += w * masks.iter().map(|&m| self.dims[m as usize]).sum::<i128>();
        }
        let charge = |x: u32| {
            items
                .iter()
                .map(|&(h, w)| {
                    let bits = h.map(|m| parity(x, m));
                    w * i128::from(bits.iter().sum::<u32>() - bits.iter().product::<u32>())
                })
                .sum::<i128>()
        };
        let mut spent = high.len();
        let mut score = high.iter().copied().map(charge).sum::<i128>();
        let mut extra = Vec::new();
        for &x in &self.low {
            let (l, h) = (lo[x as usize], hi[x as usize]);
            let unit = charge(x);
            score += l as i128 * unit;
            spent += l;
            extra.extend(std::iter::repeat_n(unit, h - l));
        }
        assert!(spent <= 19);
        extra.sort_unstable();
        score += extra.iter().rev().take(19 - spent).sum::<i128>();
        assert!(score < need);
    }

    fn enumerate(
        &mut self,
        from: u32,
        used: [u64; 3],
        current: &mut Vec<u32>,
        extra: usize,
    ) -> usize {
        let mut count = 0;
        if extra >= 8 {
            assert!(self.orbits.remove(current));
            count += 1;
        }
        for x in from..512 {
            let b = self.blocked[x as usize];
            if b == [0; 3] || (0..3).any(|i| b[i] & used[i] != 0) {
                continue;
            }
            current.push(x);
            count += self.enumerate(
                x + 1,
                std::array::from_fn(|i| used[i] | b[i]),
                current,
                extra + rank(rows(x)) - 1,
            );
            current.pop();
        }
        count
    }
}
fn main() {
    let t = generate::mm(3, 3, 3).unwrap();
    let raw = numbers(&std::fs::read_to_string("mm3.tensor").unwrap());
    assert_eq!(raw[..3], t.dims);
    assert_eq!(
        raw[3..],
        t.bits.iter().map(|&v| v as usize).collect::<Vec<_>>()
    );
    let proof = std::fs::read_to_string("mm3.sp").unwrap();
    let mut lines = proof.lines();
    assert_eq!(lines.next(), Some("SP1 19 3 3"));
    let p = numbers(lines.next().unwrap());
    assert_eq!(p, (0..9).map(|i| 1 << i).collect::<Vec<_>>());
    let phi: Vec<Vec<_>> = p
        .chunks_exact(3)
        .map(|u| u.iter().map(|&x| x as u32).collect())
        .collect();
    assert_eq!(flat(&t, &phi), Some(27));
    let maps = verify_maps(&t, &mut lines);
    let mut audit = Audit {
        inv: (0..512)
            .map(|x| generate::inverse(&t.contraction(0, x)))
            .collect(),
        dims: (0..512)
            .map(|x| rank(t.contraction(0, x)) as i128)
            .collect(),
        tensor: t,
        masks: BTreeSet::new(),
        blocked: vec![[0; 3]; 512],
        orbits: HashSet::new(),
        low: (1..512).filter(|&x| rank(rows(x)) == 1).collect(),
        leaves: 0,
    };
    let n = num(&mut lines);
    assert_eq!(n, 192);
    for _ in 0..n {
        audit.group(&parse_prices(lines.next().unwrap()));
    }
    println!("{n} projected subproofs passed SDT encode and verify_bytes at cap 17.");
    for x in 1..512 {
        assert_eq!(audit.blocked[x as usize] == [0; 3], rank(rows(x)) == 1);
    }
    let reps = num(&mut lines);
    for _ in 0..reps {
        let h = numbers(lines.next().unwrap().strip_prefix("H ").unwrap());
        assert_eq!(h[0], h.len() - 1);
        let s: Vec<_> = h[1..].iter().map(|&x| u32::try_from(x).unwrap()).collect();
        audit.tree(&mut lines, &s, &mut [0; 512], &mut [19; 512]);
        assert!(audit.orbits.insert(s.clone()));
        let mut stack = vec![s];
        while let Some(t) = stack.pop() {
            for g in &maps {
                let mut next: Vec<_> = t.iter().map(|&x| g[x as usize]).collect();
                next.sort_unstable();
                if audit.orbits.insert(next.clone()) {
                    stack.push(next);
                }
            }
        }
    }
    assert!(lines.next().is_none());
    let total = audit.enumerate(1, [0; 3], &mut vec![], 0);
    assert!(audit.orbits.is_empty());
    println!("Verified MM3 at cap 19 using {total} cases, {reps} representatives and {} integer price leaves.",audit.leaves);
}
