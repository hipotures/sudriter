use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
};
type Word = u16;
type Matrix = [[u8; 4]; 4];
fn matrix(x: Word) -> Matrix {
    std::array::from_fn(|i| std::array::from_fn(|j| ((x >> (4 * i + j)) & 1) as u8))
}
fn word(m: Matrix) -> Word {
    m.iter().flatten().rev().fold(0, |x, &v| 2 * x + v as Word)
}
fn symmetric(s: Word) -> Matrix {
    assert!(s < 1024);
    let mut m = [[0; 4]; 4];
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            m[i][j] = (s >> k & 1) as u8;
            m[j][i] = m[i][j];
            k += 1;
        }
    }
    m
}
fn upper(a: Matrix) -> Word {
    assert_eq!(a, transpose(a));
    let mut v = 0;
    for i in (0..4).rev() {
        for j in (i..4).rev() {
            v = 2 * v + a[i][j] as Word;
        }
    }
    v
}
fn transpose(a: Matrix) -> Matrix {
    std::array::from_fn(|i| std::array::from_fn(|j| a[j][i]))
}
fn product(a: Matrix, b: Matrix) -> Matrix {
    std::array::from_fn(|i| std::array::from_fn(|j| (0..4).fold(0, |t, k| t ^ (a[i][k] & b[k][j]))))
}
fn parity(a: Word, b: Word) -> Word {
    ((a & b).count_ones() % 2) as Word
}
fn coord(b: &[Word], x: Word) -> Word {
    b.iter().rev().fold(0, |s, &y| 2 * s + parity(x, y))
}
fn vanish(rows: &[Word], x: Word) -> bool {
    rows.iter().all(|&r| parity(r, x) == 0)
}
// Greedy basis of the annihilator, independent of generator pivot code.
fn complement(rows: &[Word]) -> Vec<Word> {
    let mut used = [false; 1024];
    used[0] = true;
    let mut all = vec![0];
    let mut basis = vec![];
    for x in 1..1024 {
        if !used[x as usize] && vanish(rows, x) {
            basis.push(x);
            for j in 0..all.len() {
                let y = x ^ all[j];
                assert!(!used[y as usize]);
                used[y as usize] = true;
                all.push(y);
            }
        }
    }
    assert_eq!(basis.len() + rows.len(), 10);
    basis
}
fn independent(b: &[Word]) {
    let mut all = BTreeSet::from([0]);
    for &v in b {
        let extra = all.iter().map(|x| x ^ v).collect::<Vec<_>>();
        for y in extra {
            assert!(all.insert(y));
        }
    }
}
enum Payload {
    Cover(usize, Word),
    Sdt(Vec<u8>),
}
struct Node {
    rows: [Vec<Word>; 2],
    basis: [Vec<Word>; 2],
    depth: usize,
    rule: Payload,
}
impl Node {
    fn new(rows: [Vec<Word>; 2], rule: Payload) -> Self {
        let basis = rows.each_ref().map(|r| complement(r));
        let depth = rows[0].len() + rows[1].len();
        assert!(depth <= 3);
        Self {
            rows,
            basis,
            depth,
            rule,
        }
    }
}
#[derive(Clone, Copy)]
struct Edge {
    direction: Word,
    target: usize,
    u: Word,
    v: Word,
    swap: usize,
}
type Nodes = BTreeMap<usize, Node>;
type Arcs = BTreeMap<usize, Vec<Edge>>;
fn parse(data: &str) -> (Nodes, Arcs) {
    let mut lines = data.lines();
    assert_eq!(lines.next(), Some("SS4_GL_DAG_V1"));
    let mut nodes = Nodes::new();
    let mut arcs = Arcs::new();
    for line in lines {
        let t = line.split_ascii_whitespace().collect::<Vec<_>>();
        let n = |i: usize| t[i].parse::<usize>().unwrap();
        let w = |i: usize| t[i].parse::<Word>().unwrap();
        match t[0] {
            "E" => {
                assert_eq!(t.len(), 7);
                assert!(w(2) > 0 && w(2) < 1024 && n(6) < 2);
                arcs.entry(n(1)).or_default().push(Edge {
                    direction: w(2),
                    target: n(3),
                    u: w(4),
                    v: w(5),
                    swap: n(6),
                });
            }
            "C" | "S" => {
                let rows = std::array::from_fn(|a| {
                    (2 + 4 * a..6 + 4 * a)
                        .map(w)
                        .filter(|&x| x != 0)
                        .inspect(|&x| assert!(x < 1024))
                        .collect::<Vec<_>>()
                });
                let rule = if t[0] == "C" {
                    assert_eq!(t.len(), 12);
                    assert!(n(10) < 2 && w(11) > 0 && w(11) < 1024);
                    Payload::Cover(n(10), w(11))
                } else {
                    assert_eq!(t.len(), 11);
                    let h = t[10];
                    assert!(h.is_ascii() && h.len() % 2 == 0);
                    Payload::Sdt(
                        (0..h.len())
                            .step_by(2)
                            .map(|p| u8::from_str_radix(&h[p..p + 2], 16).unwrap())
                            .collect(),
                    )
                };
                assert!(nodes.insert(n(1), Node::new(rows, rule)).is_none());
            }
            _ => panic!("unknown record"),
        }
    }
    assert_eq!(nodes[&0].depth, 0);
    assert!(arcs.keys().all(|x| nodes.contains_key(x)));
    (nodes, arcs)
}
fn verify_transport(parent: &Node, target: &Node, axis: usize, e: Edge) -> usize {
    assert_eq!(target.depth, parent.depth + 1);
    let (u, v) = (matrix(e.u), matrix(e.v));
    assert_eq!(word(product(u, v)), 0x8421);
    assert_eq!(word(product(v, u)), 0x8421);
    let image: [Vec<Word>; 2] = std::array::from_fn(|a| {
        let g = if a == 0 { u } else { transpose(v) };
        let src = &target.basis[a ^ e.swap];
        assert_eq!(src.len() + usize::from(axis == a), parent.basis[a].len());
        let mapped = src
            .iter()
            .map(|&x| {
                let y = upper(product(product(g, symmetric(x)), transpose(g)));
                assert!(vanish(&parent.rows[a], y));
                if a == axis {
                    assert_eq!(parity(e.direction, y), 0);
                }
                y
            })
            .collect::<Vec<_>>();
        independent(&mapped);
        mapped
    });
    // The operator on outputs is invertible by the preceding inverse checks.
    for (i, &s) in image[0].iter().enumerate() {
        for (j, &w) in image[1].iter().enumerate() {
            let x = symmetric(target.basis[e.swap][i]);
            let y = symmetric(target.basis[1 ^ e.swap][j]);
            let p = if e.swap == 0 {
                product(x, y)
            } else {
                transpose(product(y, x))
            };
            assert_eq!(
                product(symmetric(s), symmetric(w)),
                product(product(u, p), v)
            );
        }
    }
    image[0].len() * image[1].len()
}
fn verify_graph(nodes: &Nodes, arcs: &Arcs) -> (usize, usize, usize) {
    let mut reached = BTreeSet::from([0]);
    let (mut count, mut comparisons, mut swaps) = (0, 0, 0);
    for (&id, p) in nodes {
        let Payload::Cover(axis, mask) = p.rule else {
            assert!(!arcs.contains_key(&id));
            continue;
        };
        assert!(p.depth < 3);
        assert!(vanish(&p.rows[axis], mask));
        // The cover must expose a nonzero contraction of the actual tensor.
        assert!(p.basis[1 - axis].iter().any(|&b| {
            let x = symmetric(mask);
            let y = symmetric(b);
            let xy = if axis == 0 {
                product(x, y)
            } else {
                product(y, x)
            };
            word(xy) != 0
        }));
        let mut directions = BTreeSet::new();
        for x in 1..1024 {
            if parity(x, mask) == 1 {
                directions.insert(coord(&p.basis[axis], x));
            }
        }
        assert!(!directions.contains(&0));
        assert_eq!(directions.len(), 1 << (p.basis[axis].len() - 1));
        for &e in &arcs[&id] {
            assert_eq!(parity(mask, e.direction), 1);
            assert!(directions.remove(&coord(&p.basis[axis], e.direction)));
            let q = &nodes[&e.target];
            comparisons += verify_transport(p, q, axis, e);
            reached.insert(e.target);
            count += 1;
            swaps += e.swap;
        }
        assert!(directions.is_empty());
    }
    // All nonroot IDs have an incoming edge and depth decreases on reversal.
    assert_eq!(reached.len(), nodes.len());
    (count, comparisons, swaps)
}
