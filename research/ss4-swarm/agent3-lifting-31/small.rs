use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write as _;

// For 2 by 2 matrices, use row-major packed bits. T packs m consecutive matrices.
fn atoms() -> Vec<usize> {
    (1..4)
        .flat_map(|u| (1..4).map(move |v| (v * (u & 1)) | ((v * (u >> 1)) << 2)))
        .collect()
}
fn lift_atom(x: usize, p: usize, m: usize) -> usize {
    (0..m)
        .filter(|i| x >> i & 1 == 1)
        .fold(0, |t, i| t | (p << (4 * i)))
}
fn bfs(size: usize, steps: &[usize]) -> Vec<usize> {
    let mut d = vec![usize::MAX; size];
    d[0] = 0;
    let mut q = VecDeque::from([0]);
    while let Some(t) = q.pop_front() {
        for &s in steps {
            if d[t ^ s] == usize::MAX {
                d[t ^ s] = d[t] + 1;
                q.push_back(t ^ s);
            }
        }
    }
    assert!(d.iter().all(|&x| x != usize::MAX));
    d
}
struct Space {
    contains: usize,
    dim: usize,
    cost: [usize; 16],
}
fn spaces(ps: &[usize], md: &[usize]) -> Vec<Space> {
    let mut sets = BTreeSet::new();
    for subset in 0..1 << ps.len() {
        let mut h = 1usize;
        for (i, p) in ps.iter().enumerate() {
            if subset >> i & 1 == 1 {
                for w in 0..16 {
                    if h >> w & 1 == 1 {
                        h |= 1 << (w ^ p);
                    }
                }
            }
        }
        sets.insert(h);
    }
    sets.into_iter()
        .map(|h| {
            let cost = std::array::from_fn(|w| {
                (0..16)
                    .filter(|i| h >> i & 1 == 1)
                    .map(|i| md[w ^ i])
                    .min()
                    .unwrap()
            });
            Space {
                contains: h,
                dim: h.count_ones().ilog2() as usize,
                cost,
            }
        })
        .collect()
}
fn active(m: usize, t: usize, f: usize) -> bool {
    (0..m)
        .filter(|i| f >> i & 1 == 1)
        .fold(0, |z, i| z ^ ((t >> (4 * i)) & 15))
        != 0
}
// For each rank-one-generated pair space E, compute the image of the m slices mod E.
// Image dimension 0 or 1 is exactly the regime where E can contain a quotient.
fn test(m: usize, out: &mut String) {
    let ps = atoms();
    let moves = (1..1 << m)
        .flat_map(|x| ps.iter().map(move |&p| lift_atom(x, p, m)))
        .collect::<Vec<_>>();
    let md = bfs(16, &ps);
    let es = spaces(&ps, &md);
    let dr = bfs(1 << (4 * m), &moves);
    let mut gaps = 0;
    let mut mixed = 0;
    let mut masks = 0;
    let mut cases = 0;
    let mut strict = 0;
    let mut ex1 = false;
    let mut ex2 = false;
    let mut ex3 = false;
    for (t, &r) in dr.iter().enumerate() {
        let mut best = [99; 16];
        let mut one = [99; 16];
        let mut qbest = [99; 16];
        let mut qlow = [99; 16];
        let mut qhigh = [0; 16];
        for e in &es {
            let h = e.contains;
            let mut residue = 0;
            let mut x = 0;
            let mut bad = false;
            for i in 0..m {
                let p = (t >> (4 * i)) & 15;
                if h >> p & 1 == 1 {
                    continue;
                }
                if residue == 0 {
                    residue = p;
                }
                if h >> (p ^ residue) & 1 == 0 {
                    bad = true;
                    break;
                }
                x |= 1 << i;
            }
            if bad {
                continue;
            }
            let delta = e.cost[residue];
            let candidates = if x == 0 { 1..1 << m } else { x..x + 1 };
            for d in candidates {
                best[d] = best[d].min(e.dim + delta);
                if delta <= 1 {
                    one[d] = one[d].min(e.dim + 1);
                }
                if e.dim < qbest[d] {
                    qbest[d] = e.dim;
                    qlow[d] = delta;
                    qhigh[d] = delta;
                } else if e.dim == qbest[d] {
                    qlow[d] = qlow[d].min(delta);
                    qhigh[d] = qhigh[d].max(delta);
                }
            }
        }
        for x in 1usize..1 << m {
            cases += 1;
            let h = x.trailing_zeros();
            let q = t ^ lift_atom(x, (t >> (4 * h)) & 15, m);
            assert_eq!(qbest[x], dr[q]);
            assert_eq!(best[x], r);
            if qbest[x] + 1 < r {
                gaps += 1;
                if !ex1 && dr[q] != 0 {
                    writeln!(
                        out,
                        "strict quotient,{m},{t},{x},{q},{r},{},{},{},{}",
                        dr[q], qlow[x], qhigh[x], one[x]
                    )
                    .unwrap();
                    ex1 = true;
                }
            }
            if qlow[x] <= 1 && qhigh[x] > 1 {
                mixed += 1;
                if !ex2 {
                    writeln!(
                        out,
                        "mixed shortest lifts,{m},{t},{x},{q},{r},{},{},{},{}",
                        dr[q], qlow[x], qhigh[x], one[x]
                    )
                    .unwrap();
                    ex2 = true;
                }
            }
            if qbest[x] + qlow[x] > r {
                strict += 1;
                if !ex3 {
                    writeln!(
                        out,
                        "shortest suboptimal,{m},{t},{x},{q},{r},{},{},{},{}",
                        dr[q], qlow[x], qhigh[x], one[x]
                    )
                    .unwrap();
                    ex3 = true;
                }
            }
        }
        for f in 1usize..1 << m {
            if !active(m, t, f) {
                continue;
            }
            masks += 1;
            let hit = (1usize..1 << m)
                .filter(|&x| (f & x).count_ones() % 2 == 1)
                .map(|x| one[x])
                .min()
                .unwrap();
            assert_eq!(hit, r);
        }
    }
    println!("Shape {}x2x2 tensors {} spaces {} directions {} active covers {} quotient gap {} mixed shortest {} shortest suboptimal {} false cuts 0",m,dr.len(),es.len(),cases,masks,gaps,mixed,strict);
}
fn main() {
    let mut out =
        "event,m,t,x,q,rank,quotient_rank,min_delta_shortest,max_delta_shortest,one_budget\n"
            .to_string();
    for m in 2..=4 {
        test(m, &mut out);
    }
    std::fs::write("small.csv", out).unwrap();
    larger();
}

// For 2 by 3 by 3 tensors, enumerate all shortest decompositions of the
// quotient (one matrix), and compare exact residual ranges to full BFS.
fn larger() {
    let ps = (1usize..8)
        .flat_map(|x| {
            (1..8).map(move |y| {
                (0..3)
                    .filter(|i| x >> i & 1 == 1)
                    .fold(0, |t, i| t | (y << (3 * i)))
            })
        })
        .collect::<Vec<_>>();
    let moves = ps
        .iter()
        .flat_map(|&p| [p, p << 9, p | (p << 9)])
        .collect::<Vec<_>>();
    let md = bfs(512, &ps);
    let dist = bfs(512 * 512, &moves);
    let mut ds = vec![Vec::<Vec<usize>>::new(); 512];
    ds[0].push(Vec::new());
    for (i, &p) in ps.iter().enumerate() {
        ds[p].push(vec![p]);
        for (j, &q) in ps.iter().enumerate().take(i) {
            if md[p ^ q] == 2 {
                ds[p ^ q].push(vec![p, q]);
            }
            for &r in ps.iter().take(j) {
                if md[p ^ q ^ r] == 3 {
                    ds[p ^ q ^ r].push(vec![p, q, r]);
                }
            }
        }
    }
    let mut out =
        "event,residual,quotient,rank,quotient_rank,min_delta,max_delta,low_atoms,high_atoms\n"
            .to_string();
    let mut counts = [0usize; 3];
    let mut total = 0;
    for (q, items) in ds.iter().enumerate() {
        assert!(!items.is_empty());
        for r in 0..512 {
            let mut lo = 9;
            let mut hi = 0;
            let mut best = 0;
            let mut worst = 0;
            for (k, v) in items.iter().enumerate() {
                let cost = (0..1 << v.len())
                    .map(|i| {
                        let m =
                            v.iter()
                                .enumerate()
                                .fold(r, |p, (j, a)| if i >> j & 1 == 1 { p ^ a } else { p });
                        md[m]
                    })
                    .min()
                    .unwrap();
                if cost < lo {
                    lo = cost;
                    best = k;
                }
                if cost > hi {
                    hi = cost;
                    worst = k;
                }
                total += 1;
            }
            let d = dist[r | (q << 9)];
            assert!(md[q] + lo >= d);
            for (kind, yes) in [md[q] + 1 < d, lo <= 1 && hi >= 2, md[q] + lo > d]
                .into_iter()
                .enumerate()
            {
                if !yes {
                    continue;
                }
                if counts[kind] == 0 {
                    let fmt = |v: &Vec<usize>| {
                        v.iter()
                            .map(|w| w.to_string())
                            .collect::<Vec<_>>()
                            .join(" ")
                    };
                    writeln!(
                        out,
                        "{kind},{r},{q},{d},{},{lo},{hi},{},{}",
                        md[q],
                        fmt(&items[best]),
                        fmt(&items[worst])
                    )
                    .unwrap();
                }
                counts[kind] += 1;
            }
        }
    }
    std::fs::write("mixed.csv", out).unwrap();
    println!("Shape 2x3x3 tensors {} fixed direction shortest lifts {} quotient gap {} mixed shortest {} shortest suboptimal {} invalid constructions 0",dist.len(),total,counts[0],counts[1],counts[2]);
}
