//! Research controls only. Use shortest paths instead of importing a
//! pencil classification. This is feasible for at most 18 binary entries.
use std::collections::VecDeque;
use std::time::Duration;
use sudriter_core::*;

fn distances(a: usize, b: usize, c: usize) -> Vec<usize> {
    let mut moves = vec![];
    for x in 1..1 << a {
        for y in 1..1 << b {
            for z in 1..1 << c {
                let mut u = 0;
                for i in ones(x) {
                    for j in ones(y) {
                        u |= z << ((i * b + j) * c);
                    }
                }
                moves.push(u);
            }
        }
    }
    let mut d = vec![usize::MAX; 1 << (a * b * c)];
    d[0] = 0;
    let mut q = VecDeque::from([0]);
    while let Some(x) = q.pop_front() {
        for g in &moves {
            let y = x ^ g;
            if d[y] == usize::MAX {
                d[y] = d[x] + 1;
                q.push_back(y);
            }
        }
    }
    assert!(d.iter().all(|&x| x <= a * b));
    d
}
fn unpack(x: usize) -> TensorF2 {
    TensorF2 {
        dims: [3, 3, 2],
        bits: (0..9).map(|j| ((x >> (j * 2)) & 3) as u32).collect(),
    }
}

fn pencil_control(exact: &[usize]) {
    let mut gaps = [0; 7];
    let mut outcomes = std::collections::BTreeMap::new();
    for (x, &r) in exact.iter().enumerate() {
        let t = unpack(x);
        let point: usize = (1..4).map(|h| rank(t.contraction(2, h))).sum();
        let lower = point.div_ceil(2).max(*t.ranks().iter().max().unwrap());
        assert!(lower <= r);
        gaps[r - lower] += 1;
        if r > lower {
            let b = Budget::new(500_000, Duration::from_millis(100));
            let name = match rules::solve(&mut NodeState::new(t.clone(), r - 1), &b) {
                RuleOutcome::Excluded(p) => {
                    let f = sudriter_cert::encode(&t, r - 1, &p).unwrap().0;
                    assert_eq!(sudriter_cert::verify_bytes(&t, r - 1, &f).unwrap().0, p);
                    p.name()
                }
                RuleOutcome::Open if b.expired() => "timeout",
                RuleOutcome::Open => "open",
                RuleOutcome::Model(_) => panic!("conflict with pencil BFS"),
            };
            *outcomes.entry(name).or_insert(0usize) += 1;
        }
    }
    println!("Pencil gap histogram {gaps:?}, production replay {outcomes:?}");
}

type Row = [u8; 14];
fn evaluations(lines: &[(u32, u32)]) -> Vec<(usize, Row)> {
    fn add(start: u32, depth: usize, c: Row, out: &mut Vec<(usize, Row)>, lines: &[(u32, u32)]) {
        out.push((depth, c));
        if depth == 7 {
            return;
        }
        for v in start..8 {
            let mut d = c;
            for h in 1..8 {
                d[h - 1] += parity(v, h as u32) as u8;
            }
            for (i, &(x, y)) in lines.iter().enumerate() {
                d[i + 7] += (parity(x, v) | parity(y, v)) as u8;
            }
            add(v, depth + 1, d, out, lines);
        }
    }
    let mut out = vec![];
    add(1, 0, [0; 14], &mut out, lines);
    out.sort_unstable_by_key(|x| x.0);
    out
}
fn main() {
    let exact = distances(3, 3, 2);
    pencil_control(&exact);
    let restrict = distances(2, 3, 2);
    let lines: Vec<_> = (1..8u32)
        .flat_map(|x| (1..x).filter(move |&y| x ^ y < y).map(move |y| (x, y)))
        .collect();
    assert_eq!(lines.len(), 7);
    let candidates = evaluations(&lines);
    for width in [2, 3] {
        let mut point_gains = 0;
        let mut line_gains = 0;
        let mut tight = [0; 3];
        let mut missed = 0;
        let mut timeout = 0;
        for i in 0..4096 {
            let x = (i * 65559) & ((1 << 18) - 1);
            let t = if width == 2 {
                unpack(x)
            } else {
                let u = i * 19347827usize;
                TensorF2 {
                    dims: [3, 3, 3],
                    bits: (0..9).map(|j| ((u >> (3 * j)) & 7) as u32).collect(),
                }
            };
            let mut need = [0; 14];
            let mut slices = [0usize; 8];
            for h in 1..8 {
                let m = t.contraction(0, h as u32);
                slices[h] = m.iter().rev().fold(0, |v, &r| (v << width) | r as usize);
                need[h - 1] = rank(m) as u8;
            }
            let mut basic = 0;
            for (j, &(p, q)) in lines.iter().enumerate() {
                need[j + 7] = if width == 2 {
                    restrict[slices[p as usize] | (slices[q as usize] << 6)]
                } else {
                    let pair = (0..9)
                        .map(|k| {
                            ((slices[p as usize] >> k) & 1) << (k * 2)
                                | ((slices[q as usize] >> k) & 1) << (k * 2 + 1)
                        })
                        .sum::<usize>();
                    exact[pair]
                } as u8;
                let sum = need[p as usize - 1] + need[q as usize - 1] + need[(p ^ q) as usize - 1];
                basic += (sum as usize).div_ceil(2);
            }
            let geom = |end: usize| {
                candidates
                    .iter()
                    .find(|(_, a)| (0..end).all(|j| a[j] >= need[j]))
                    .unwrap()
                    .0
            };
            let bounds = [basic.div_ceil(6), geom(7), geom(14)];
            assert!(
                bounds[0] <= bounds[1]
                    && bounds[1] <= bounds[2]
                    && (width == 3 || bounds[2] <= exact[x])
            );
            point_gains += usize::from(bounds[1] > bounds[0]);
            line_gains += usize::from(bounds[2] > bounds[1]);
            for (k, v) in bounds.iter().enumerate() {
                tight[k] += usize::from(width == 2 && *v == exact[x]);
            }
            if bounds[2] > bounds[0] {
                let r = bounds[2] - 1;
                let b = Budget::new(500_000, Duration::from_millis(100));
                match rules::solve(&mut NodeState::new(t.clone(), r), &b) {
                    RuleOutcome::Excluded(p) => {
                        let f = sudriter_cert::encode(&t, r, &p).unwrap().0;
                        assert_eq!(sudriter_cert::verify_bytes(&t, r, &f).unwrap().0, p);
                    }
                    RuleOutcome::Open if b.expired() => timeout += 1,
                    RuleOutcome::Open => missed += 1,
                    RuleOutcome::Model(_) => panic!("conflict with BFS"),
                }
            }
        }
        println!(
            "3 x 3 x {width}, {} multisets, {point_gains} point improvements, {line_gains} additional line improvements, BFS matches (width two only) {tight:?}, {missed} new cuts, {timeout} timeouts",
            candidates.len()
        );
    }
}
