// Standalone SS4 over F2 rank lower bound 25. No dependencies or network.
// rustc --edition 2024 -O ss4_rank25.rs -o ss4_rank25
// Run the executable. Every assertion is enabled in optimized builds.
// Recompute the three established terminal rules with a second implementation.
// No dependencies on solver code, SDT traces, the orbit engine or a library.
use std::collections::{BTreeMap, BTreeSet};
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

mod spans {
    // For an additional quotient, a matrix of rank three becomes rank two exactly
    // on the seven directions of its support. Rank one becomes zero on one.
    type D = u16;
    type R = [D; 16];
    fn add(b: &mut R, mut x: D) -> bool {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if b[i] == 0 {
                b[i] = x;
                return true;
            }
            x ^= b[i];
        }
        false
    }
    fn dimension(b: &R) -> usize {
        b.iter().filter(|&&w| w != 0).count()
    }
    fn mask_rows(t: &[D], a: usize, b: usize) -> [[D; 10]; 16] {
        let mut m = [[0; 10]; 16];
        for i in 0..a {
            for j in 0..b {
                let mut x = t[i * b + j];
                while x != 0 {
                    m[x.trailing_zeros() as usize][i] |= 1 << j;
                    x &= x - 1;
                }
            }
        }
        m
    }
    fn span(rows: &[D]) -> Vec<D> {
        let mut rows_echelon = [0; 16];
        let mut list = vec![0];
        for &v in rows {
            if add(&mut rows_echelon, v) {
                for j in 0..list.len() {
                    list.push(list[j] ^ v);
                }
            }
        }
        list
    }
    fn transpose_rows(v: &[D; 10]) -> [D; 10] {
        let mut out = [0; 10];
        for (i, &w) in v.iter().enumerate() {
            let mut x = w;
            while x != 0 {
                out[x.trailing_zeros() as usize] |= 1 << i;
                x &= x - 1;
            }
        }
        out
    }
    pub fn low(t: &[D], a: usize, b: usize) -> [Vec<usize>; 2] {
        let unit = mask_rows(t, a, b);
        let mut rows = [0; 10];
        let mut base = [0; 16];
        let mut dirs = [vec![vec![]; 1 << a], vec![vec![]; 1 << b]];
        let mut bad = [vec![false; 1 << a], vec![false; 1 << b]];
        for j in 1usize..=65535 {
            let mask = (j ^ (j >> 1)) as D;
            let delta = &unit[j.trailing_zeros() as usize];
            for i in 0..a {
                rows[i] ^= delta[i];
            }
            let mut basis = [0; 16];
            let mut k = 0;
            for &v in &rows[..a] {
                k += usize::from(add(&mut basis, v));
                if k > 3 {
                    break;
                }
            }
            if k > 3 {
                continue;
            }
            assert!(k > 0);
            if k <= 2 {
                add(&mut base, mask);
            }
            if k == 1 || k == 3 {
                let col = transpose_rows(&rows);
                for (p, s) in [span(&col[..b]), span(&rows[..a])].into_iter().enumerate() {
                    assert_eq!(s.len(), 1 << k);
                    for x in s.into_iter().skip(1) {
                        if k == 1 {
                            bad[p][x as usize] = true;
                        } else {
                            dirs[p][x as usize].push(mask);
                        }
                    }
                }
            }
        }
        std::array::from_fn(|p| {
            dirs[p]
                .iter()
                .enumerate()
                .map(|(x, extra)| {
                    if bad[p][x] {
                        return 17;
                    }
                    let mut basis = base;
                    for &m in extra {
                        add(&mut basis, m);
                    }
                    dimension(&basis)
                })
                .collect()
        })
    }
}
use spans::low;

fn tensor(p: &Node) -> (Vec<u16>, usize, usize) {
    let [a, b] = p.basis.each_ref().map(|r| r.len());
    let mut t = vec![0; a * b];
    for i in 0..a {
        for j in 0..b {
            let k = if a > b { j * a + i } else { i * b + j };
            t[k] = word(product(symmetric(p.basis[0][i]), symmetric(p.basis[1][j])));
        }
    }
    (t, a.min(b), a.max(b))
}
fn project(t: &[u16], a: usize, b: usize, axis: usize, x: u16) -> (Vec<u16>, usize, usize) {
    let k = x.trailing_zeros() as usize;
    let mut v = vec![];
    for i in 0..a {
        for j in 0..b {
            let (p, q) = if axis == 0 {
                (i, k * b + j)
            } else {
                (j, i * b + k)
            };
            if p != k {
                v.push(t[i * b + j] ^ if x >> p & 1 == 1 { t[q] } else { 0 });
            }
        }
    }
    (v, a - usize::from(axis == 0), b - usize::from(axis == 1))
}
fn support(v: &[u16]) -> Vec<u16> {
    let mut piv = [0u16; 16];
    let mut space = vec![0u16];
    for &w in v {
        let mut x = w;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if piv[i] == 0 {
                piv[i] = x;
                if space.len() == 16 {
                    return vec![];
                }
                for j in 0..space.len() {
                    space.push(space[j] ^ w);
                }
                break;
            }
            x ^= piv[i];
        }
    }
    space
}
fn pairs(t: &[u16], a: usize, b: usize) -> (usize, usize) {
    assert_eq!((a, b), (9, 10));
    let mut votes = vec![0usize; 1 << (a + b)];
    let mut r4 = 0;
    for m in 1..=u16::MAX {
        let mut rows = [0; 10];
        for i in 0..a {
            for j in 0..b {
                rows[i] |= parity(m, t[i * b + j]) << j;
            }
        }
        let ys = support(&rows);
        if ys.is_empty() {
            continue;
        }
        assert_eq!(ys.len(), 16);
        let mut cols = [0; 10];
        for i in 0..a {
            for j in 0..b {
                cols[j] |= (rows[i] >> j & 1) << i;
            }
        }
        let xs = support(&cols);
        assert_eq!(xs.len(), 16);
        r4 += 1;
        for &x in &xs[1..] {
            for &y in &ys[1..] {
                votes[((x as usize) << b) | y as usize] += 1;
            }
        }
    }
    let j = votes.into_iter().max().unwrap();
    assert!(4 * (23 * 22 / 2 + 23 + 1) > 4 * (1 << (23 - 16)) + 3 * 23 * j);
    (r4, j)
}

#[derive(Clone, Copy)]
struct Space {
    piv: [u64; 64],
    rank: usize,
}
impl Space {
    fn new() -> Self {
        Self {
            piv: [0; 64],
            rank: 0,
        }
    }
    fn add(&mut self, mut x: u64) {
        while x != 0 {
            let i = 63 - x.leading_zeros() as usize;
            if self.piv[i] == 0 {
                self.piv[i] = x;
                self.rank += 1;
                return;
            }
            x ^= self.piv[i];
        }
    }
    fn reduce(&self, mut x: u64) -> u64 {
        let mut r = 0;
        while x != 0 {
            let i = 63 - x.leading_zeros() as usize;
            if self.piv[i] != 0 {
                x ^= self.piv[i];
            } else {
                r |= 1u64 << i;
                x ^= 1u64 << i;
            }
        }
        r
    }
}
struct Classes {
    // All nonzero labels in descending order of the rank of their product set.
    labels: Vec<(u64, usize, usize)>,
    sorted: Vec<(u64, u64)>,
    order: Vec<(u64, usize)>,
    sum: Vec<usize>,
    visits: usize,
}
impl Classes {
    fn build(t: &[u16], a: usize, b: usize) -> (Self, Space) {
        assert!(a * b <= 64);
        let mut slice = Space::new();
        for j in 0..16 {
            let x = t
                .iter()
                .rev()
                .fold(0u64, |z, w| 2 * z + u64::from(w >> j & 1));
            slice.add(x);
        }
        assert_eq!(slice.rank, 16);
        let mut sorted = Vec::with_capacity(((1 << a) - 1) * ((1 << b) - 1));
        let labels = (0..a * b)
            .map(|p| slice.reduce(1u64 << p))
            .collect::<Vec<_>>();
        let mut zero = Space::new();
        let mut map = vec![(0u64, 0u64); 1 << b];
        for x in 1usize..1 << a {
            for j in 0..b {
                let mut m = 0;
                let mut r = 0;
                for i in 0..a {
                    if x >> i & 1 == 1 {
                        m |= 1u64 << (i * b + j);
                        r ^= labels[i * b + j];
                    }
                }
                map[1 << j] = (r, m);
            }
            for y in 1usize..1 << b {
                let z = y & (y - 1);
                let (u, v) = map[z];
                let (w, k) = map[z ^ y];
                let p = (u ^ w, v ^ k);
                map[y] = p;
                if p.0 == 0 {
                    zero.add(p.1)
                } else {
                    sorted.push(p);
                }
            }
        }
        sorted.sort_unstable();
        let mut weights = vec![];
        let mut i = 0;
        while i < sorted.len() {
            let l = sorted[i].0;
            let mut j = i + 1;
            while j < sorted.len() && sorted[j].0 == l {
                j += 1;
            }
            let n = if j == i + 1 {
                1
            } else {
                let mut b = zero;
                for &(_, m) in &sorted[i..j] {
                    b.add(m);
                }
                b.rank - zero.rank
            };
            weights.push((std::cmp::Reverse(n), l, i, j));
            i = j;
        }
        weights.sort_unstable();
        let mut order = vec![];
        let mut labels = vec![];
        let mut sum = vec![0];
        for (i, (std::cmp::Reverse(w), l, p, q)) in weights.into_iter().enumerate() {
            order.push((l, i));
            labels.push((l, p, q));
            sum.push(sum[i] + w);
        }
        order.sort_unstable();
        (
            Self {
                labels,
                sorted,
                order,
                sum,
                visits: 0,
            },
            zero,
        )
    }
    fn rank_upper(&self, start: usize, take: usize) -> usize {
        self.sum[(start + take).min(self.labels.len())] - self.sum[start]
    }
    fn no_completion(&mut self, h: &mut [u64; 16], k: usize, start: usize, span: Space) -> bool {
        if span.rank >= 20 {
            return false;
        }
        for i in start..self.labels.len() {
            if span.rank + self.rank_upper(i, 16 - k) < 20 {
                return true;
            }
            self.visits += 1;
            let l = self.labels[i].0;
            if h[..k].contains(&l) {
                continue;
            }
            let mut next = span;
            let mut valid = true;
            for j in 0..k {
                let r = h[j] ^ l;
                h[k + j] = r;
                if let Ok(index) = self.order.binary_search_by_key(&r, |x| x.0) {
                    let pos = self.order[index].1;
                    if pos < i {
                        valid = false;
                        break;
                    }
                    let (_, p, q) = self.labels[pos];
                    for &(_, word) in &self.sorted[p..q] {
                        next.add(word);
                    }
                }
            }
            if valid && !self.no_completion(h, k * 2, i + 1, next) {
                return false;
            }
        }
        true
    }
}
fn four(t: &[u16], a: usize, b: usize) -> usize {
    let (mut c, s) = Classes::build(t, a, b);
    assert!(c.no_completion(&mut [0u64; 16], 1, 0, s));
    c.visits
}
fn data() -> String {
    let mut text = String::new();
    for line in PLAN.lines() {
        let t = line.split_ascii_whitespace().collect::<Vec<_>>();
        if t[0] == "SS4_REPLAY_V1" {
            text.push_str("SS4_GL_DAG_V1\n");
            continue;
        }
        if t[0] == "P" || t[0] == "Q" {
            let bytes = if t[0] == "P" {
                assert_eq!(t.len(), 10);
                "00".to_string()
            } else {
                assert_eq!(t.len(), 12);
                format!(
                    "01{:02x}{:04x}",
                    t[10].parse::<u8>().unwrap(),
                    t[11].parse::<u16>().unwrap()
                )
            };
            text.push_str(&format!("S {} {bytes}\n", t[1..10].join(" ")));
        } else {
            text.push_str(line);
            text.push('\n');
        }
    }
    text
}
fn main() {
    let (nodes, arcs) = parse(&data());
    let (edges, products, swaps) = verify_graph(&nodes, &arcs);
    let mut q4jobs = vec![];
    let mut n = [0usize; 4];
    for (&id, p) in &nodes {
        let Payload::Sdt(bytes) = &p.rule else {
            continue;
        };
        let (t, a, b) = tensor(p);
        if bytes == &[0] {
            assert_eq!(p.depth, 1);
            let (r4, j) = pairs(&t, a, b);
            println!("id={id} rank4={r4} J={j}");
            n[0] += 1;
        } else {
            assert_eq!(bytes.len(), 4);
            assert_eq!(bytes[0], 1);
            assert_eq!(p.depth, 3);
            let axis = bytes[1] as usize;
            let mask = u16::from_be_bytes([bytes[2], bytes[3]]);
            assert!(axis < 2 && mask > 0 && mask < (1 << [a, b][axis]));
            let low = low(&t, a, b);
            // The cover must have nonzero contraction even in an untrusted plan.
            let mut contraction = [0u16; 10];
            for i in 0..a {
                for j in 0..b {
                    if mask >> [i, j][axis] & 1 != 0 {
                        contraction[[j, i][axis]] ^= t[i * b + j];
                    }
                }
            }
            assert!(contraction.iter().any(|&v| v != 0));
            n[1] += 1;
            for x in 1..1 << [a, b][axis] {
                if parity(mask, x) == 0 {
                    continue;
                }
                let k = low[axis][x as usize];
                assert!(k <= 16);
                if k + 16 <= 20 {
                    n[2] += 1;
                } else {
                    let (u, v, w) = project(&t, a, b, axis, x);
                    q4jobs.push((id, x, u, v, w));
                    n[3] += 1;
                }
            }
        }
    }
    println!(
        "nodes={} references={edges} swaps={swaps} basis_products={products}",
        nodes.len()
    );
    println!(
        "PairPacking={} covers={} SpanCut={} Q4={}",
        n[0], n[1], n[2], n[3]
    );
    let results = std::thread::scope(|scope| {
        let handles = q4jobs
            .chunks(q4jobs.len().div_ceil(4).max(1))
            .map(|chunk| {
                scope.spawn(|| {
                    chunk
                        .iter()
                        .map(|(id, x, t, a, b)| (*id, *x, four(t, *a, *b)))
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .flat_map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    let total = results.iter().map(|x| x.2).sum::<usize>();
    let max = results.iter().map(|x| x.2).max().unwrap_or(0);
    println!("Q4_branches={total} Q4_max_branches={max} verified_lower_bound=25");
}

const PLAN: &str = r#"SS4_REPLAY_V1
C 0 0 0 0 0 0 0 0 0 0 40
C 1 2 0 0 0 0 0 0 0 0 256
C 117 2 256 0 0 0 0 0 0 1 657
C 118 2 268 0 0 0 0 0 0 0 640
C 119 2 284 0 0 0 0 0 0 0 1009
C 120 2 896 0 0 0 0 0 0 0 17
C 121 2 900 0 0 0 0 0 0 0 793
C 122 2 916 0 0 0 0 0 0 0 537
P 2 19 0 0 0 0 0 0 0
P 3 20 0 0 0 0 0 0 0
P 4 40 0 0 0 0 0 0 0
P 5 184 0 0 0 0 0 0 0
Q 1016 1 2 272 0 0 0 0 0 1 1
Q 1017 1 2 896 0 0 0 0 0 1 1
Q 1018 1 2 912 0 0 0 0 0 1 1
Q 1069 2 136 48 0 0 0 0 0 0 64
Q 1081 2 4 600 0 0 0 0 0 0 64
Q 1082 2 48 896 0 0 0 0 0 0 56
Q 1084 2 4 616 0 0 0 0 0 0 64
Q 1085 2 188 64 0 0 0 0 0 0 12
Q 1210 2 20 72 0 0 0 0 0 0 64
Q 1221 2 20 256 0 0 0 0 0 0 64
Q 1223 2 20 264 0 0 0 0 0 0 64
Q 1240 2 20 768 0 0 0 0 0 0 64
Q 1244 2 20 896 0 0 0 0 0 0 64
Q 1245 2 20 928 0 0 0 0 0 0 64
Q 1396 2 36 136 0 0 0 0 0 0 64
Q 1397 2 36 152 0 0 0 0 0 0 64
Q 1401 2 36 264 0 0 0 0 0 0 64
Q 1402 2 36 280 0 0 0 0 0 0 64
Q 1418 2 36 776 0 0 0 0 0 1 1
Q 1419 2 36 848 0 0 0 0 0 0 2
Q 1425 2 36 904 0 0 0 0 0 0 64
Q 1426 2 36 976 0 0 0 0 0 0 2
Q 1582 2 44 704 0 0 0 0 0 0 2
Q 1595 2 40 320 0 0 0 0 0 0 1
Q 1597 2 68 280 0 0 0 0 0 0 64
Q 1603 2 40 400 0 0 0 0 0 0 64
Q 1607 2 40 464 0 0 0 0 0 0 64
Q 1608 2 68 424 0 0 0 0 0 0 64
Q 1609 2 68 440 0 0 0 0 0 0 64
Q 1623 2 40 960 0 0 0 0 0 0 64
Q 1624 2 40 976 0 0 0 0 0 0 64
Q 1813 2 144 352 0 0 0 0 0 0 64
Q 1814 2 144 256 0 0 0 0 0 1 1
Q 1816 2 276 512 0 0 0 0 0 0 64
Q 1817 2 144 768 0 0 0 0 0 1 1
Q 1818 2 268 144 0 0 0 0 0 0 64
Q 1832 2 144 800 0 0 0 0 0 0 4
Q 1834 2 268 656 0 0 0 0 0 0 2
Q 1835 2 316 640 0 0 0 0 0 0 64
Q 1986 2 176 256 0 0 0 0 0 0 64
Q 1987 133 2 272 0 0 0 0 0 0 64
Q 1988 2 136 944 0 0 0 0 0 0 3
Q 1989 2 268 176 0 0 0 0 0 0 64
Q 2003 2 176 768 0 0 0 0 0 0 64
Q 2004 2 268 752 0 0 0 0 0 0 64
Q 2007 2 176 960 0 0 0 0 0 0 64
Q 2008 2 364 752 0 0 0 0 0 0 64
Q 2158 2 180 256 0 0 0 0 0 0 64
Q 2159 2 208 352 0 0 0 0 0 0 64
Q 2160 2 136 272 0 0 0 0 0 0 64
Q 2161 2 276 408 0 0 0 0 0 0 64
Q 2162 2 136 400 0 0 0 0 0 0 64
Q 2165 2 268 240 0 0 0 0 0 0 64
Q 2166 2 136 448 0 0 0 0 0 0 64
Q 2167 2 284 224 0 0 0 0 0 0 64
Q 2168 2 136 336 0 0 0 0 0 0 64
Q 2169 2 200 816 0 0 0 0 0 0 1
Q 2170 2 136 464 0 0 0 0 0 0 64
Q 2171 2 276 608 0 0 0 0 0 0 64
Q 2194 2 208 800 0 0 0 0 0 0 64
Q 2196 2 136 784 0 0 0 0 0 0 64
Q 2197 2 284 672 0 0 0 0 0 0 64
Q 2201 2 452 544 0 0 0 0 0 0 64
Q 2202 2 136 960 0 0 0 0 0 0 3
Q 2205 2 516 440 0 0 0 0 0 0 64
Q 2206 2 136 976 0 0 0 0 0 0 64
Q 2584 2 180 392 0 0 0 0 0 0 64
Q 2590 2 180 768 0 0 0 0 0 0 64
Q 2591 2 268 1008 0 0 0 0 0 0 64
Q 2592 2 180 792 0 0 0 0 0 0 64
Q 2593 2 180 960 0 0 0 0 0 0 64
Q 2695 2 196 272 0 0 0 0 0 0 64
Q 2696 2 196 304 0 0 0 0 0 0 64
Q 2697 2 168 272 0 0 0 0 0 0 64
Q 2698 2 196 424 0 0 0 0 0 0 64
Q 2699 2 168 400 0 0 0 0 0 0 64
Q 2700 2 196 408 0 0 0 0 0 0 64
Q 2707 2 196 784 0 0 0 0 0 0 64
Q 2709 2 168 912 0 0 0 0 0 0 3
Q 2710 2 168 784 0 0 0 0 0 0 64
Q 2711 2 196 944 0 0 0 0 0 0 64
Q 2937 181 2 280 0 0 0 0 0 0 64
Q 3009 2 184 256 0 0 0 0 0 0 64
Q 3010 2 276 424 0 0 0 0 0 0 64
Q 3011 2 184 448 0 0 0 0 0 0 64
Q 3012 185 2 268 0 0 0 0 0 0 64
Q 3013 2 188 448 0 0 0 0 0 0 64
Q 3014 2 184 768 0 0 0 0 0 0 64
Q 3015 2 188 256 0 0 0 0 0 0 64
Q 3016 185 2 284 0 0 0 0 0 0 64
Q 3020 2 596 392 0 0 0 0 0 0 64
Q 3021 2 260 1008 0 0 0 0 0 0 64
Q 3024 2 596 408 0 0 0 0 0 0 64
Q 3025 2 184 960 0 0 0 0 0 0 64
Q 3249 2 200 272 0 0 0 0 0 0 64
Q 3250 2 200 304 0 0 0 0 0 0 64
Q 3251 2 200 416 0 0 0 0 0 0 64
Q 3252 2 276 504 0 0 0 0 0 0 64
Q 3253 2 200 400 0 0 0 0 0 0 64
Q 3257 2 200 800 0 0 0 0 0 0 64
Q 3259 2 548 408 0 0 0 0 0 0 64
Q 3260 2 200 944 0 0 0 0 0 0 64
Q 3474 2 204 400 0 0 0 0 0 0 64
Q 3475 2 276 456 0 0 0 0 0 0 64
Q 3477 2 204 304 0 0 0 0 0 0 64
Q 3479 2 276 472 0 0 0 0 0 0 64
Q 3480 2 204 432 0 0 0 0 0 0 64
Q 3484 2 204 800 0 0 0 0 0 0 64
Q 3485 2 612 408 0 0 0 0 0 0 64
Q 3486 2 204 944 0 0 0 0 0 0 64
Q 3675 2 256 0 0 1 0 0 0 1 256
Q 3677 2 0 0 0 3 256 0 0 1 128
Q 3679 2 0 0 0 4 72 0 0 1 128
Q 3681 2 0 0 0 3 260 0 0 1 64
Q 3683 2 0 0 0 5 72 0 0 1 256
Q 3685 2 0 0 0 5 78 0 0 1 256
Q 3688 2 256 0 0 20 0 0 0 0 128
Q 3690 2 256 0 0 22 0 0 0 0 128
Q 3692 2 256 0 0 28 0 0 0 1 256
Q 3694 2 256 0 0 30 0 0 0 1 256
Q 3696 2 256 0 0 37 0 0 0 0 128
Q 3698 2 0 0 0 3 288 0 0 1 64
Q 3700 2 256 0 0 41 0 0 0 0 128
Q 3702 2 256 0 0 43 0 0 0 0 128
Q 3704 2 256 0 0 45 0 0 0 0 128
Q 3706 2 256 0 0 47 0 0 0 0 128
Q 3711 2 256 0 0 60 0 0 0 1 256
Q 3713 2 256 0 0 62 0 0 0 1 256
Q 3716 2 256 0 0 109 0 0 0 0 128
Q 3718 2 0 0 0 3 368 0 0 1 256
Q 3722 2 256 0 0 130 0 0 0 0 128
Q 3725 2 256 0 0 134 0 0 0 0 128
Q 3728 2 256 0 0 138 0 0 0 0 128
Q 3731 2 256 0 0 142 0 0 0 0 128
Q 3733 2 256 0 0 145 0 0 0 1 256
Q 3734 2 256 0 0 147 0 0 0 0 128
Q 3735 2 256 0 0 149 0 0 0 0 128
Q 3737 2 256 0 0 151 0 0 0 0 128
Q 3739 2 256 0 0 153 0 0 0 0 128
Q 3741 2 256 0 0 155 0 0 0 0 128
Q 3743 2 256 0 0 157 0 0 0 0 128
Q 3745 2 256 0 0 159 0 0 0 0 128
Q 3746 2 0 0 0 2 292 0 0 1 64
Q 3749 2 256 0 0 170 0 0 0 0 128
Q 3752 2 256 0 0 174 0 0 0 0 128
Q 3754 2 256 0 0 181 0 0 0 0 128
Q 3755 2 256 0 0 183 0 0 0 0 128
Q 3757 2 256 0 0 185 0 0 0 0 128
Q 3759 2 256 0 0 187 0 0 0 0 128
Q 3761 2 256 0 0 189 0 0 0 0 128
Q 3763 2 256 0 0 191 0 0 0 0 128
Q 3764 2 256 0 0 202 0 0 0 0 128
Q 3766 2 256 0 0 206 0 0 0 0 128
Q 3768 2 256 0 0 217 0 0 0 0 128
Q 3769 2 256 0 0 219 0 0 0 0 128
Q 3771 2 256 0 0 221 0 0 0 0 128
Q 3773 2 256 0 0 223 0 0 0 0 128
Q 3775 2 256 0 0 238 0 0 0 0 128
Q 3777 2 256 0 0 253 0 0 0 0 128
Q 3778 2 256 0 0 255 0 0 0 0 128
Q 3780 2 256 0 0 259 0 0 0 0 128
Q 3782 2 256 0 0 263 0 0 0 0 128
Q 3784 2 256 0 0 271 0 0 0 0 128
Q 3788 2 256 0 0 278 0 0 0 0 128
Q 3791 2 256 0 0 286 0 0 0 0 128
Q 3793 2 256 0 0 295 0 0 0 0 128
Q 3795 2 256 0 0 299 0 0 0 0 128
Q 3797 2 0 0 0 2 372 0 0 1 256
Q 3803 2 256 0 0 318 0 0 0 0 128
Q 3806 2 256 0 0 367 0 0 0 1 256
Q 3813 2 256 0 0 401 0 0 0 0 128
Q 3814 2 256 0 0 403 0 0 0 0 128
Q 3815 2 256 0 0 405 0 0 0 0 128
Q 3816 2 256 0 0 407 0 0 0 0 128
Q 3817 2 256 0 0 409 0 0 0 0 128
Q 3819 2 256 0 0 411 0 0 0 0 128
Q 3820 2 256 0 0 413 0 0 0 0 128
Q 3822 2 256 0 0 415 0 0 0 0 128
Q 3825 2 256 0 0 437 0 0 0 0 128
Q 3826 2 256 0 0 439 0 0 0 0 128
Q 3827 2 256 0 0 441 0 0 0 0 128
Q 3829 2 256 0 0 443 0 0 0 0 128
Q 3830 2 256 0 0 445 0 0 0 0 128
Q 3832 2 256 0 0 447 0 0 0 0 128
Q 3833 2 0 0 0 53 58 0 0 1 256
Q 3834 2 256 0 0 475 0 0 0 0 128
Q 3835 2 256 0 0 477 0 0 0 0 128
Q 3837 2 256 0 0 479 0 0 0 0 128
Q 3839 2 256 0 0 509 0 0 0 0 128
Q 3840 2 256 0 0 511 0 0 0 0 128
E 0 8 1 5250 9240 0
E 0 9 1 13441 9361 0
E 0 10 1 18514 18458 0
E 0 11 1 18545 18609 0
E 0 12 1 17794 10268 0
E 0 13 1 18305 10449 0
E 0 14 1 18642 18462 0
E 0 15 1 18673 18673 0
E 0 24 3 6180 16680 0
E 0 25 3 6244 16696 0
E 0 26 3 10293 19338 0
E 0 27 3 30753 19233 0
E 0 28 3 35108 33068 0
E 0 29 3 35172 33084 0
E 0 30 3 35381 36814 0
E 0 31 3 36641 36641 0
E 0 32 1 16680 6180 0
E 0 33 3 33090 33300 0
E 0 34 1 18458 18514 0
E 0 35 3 33363 34629 0
E 0 36 1 16778 10292 0
E 0 37 3 33122 33556 0
E 0 38 3 33334 34118 0
E 0 39 1 18617 18485 0
E 0 48 1 17176 6242 0
E 0 49 3 33094 33332 0
E 0 50 1 18459 18546 0
E 0 51 3 34578 34578 0
E 0 52 3 33062 33572 0
E 0 53 1 17289 10355 0
E 0 54 1 18587 18486 0
E 0 55 3 34595 34083 0
E 0 72 1 5258 9272 0
E 0 73 3 6242 17176 0
E 0 74 3 10294 18826 0
E 0 75 1 18549 18489 0
E 0 76 4 4804 12616 0
E 0 77 4 5794 13592 0
E 0 78 4 6565 51688 0
E 0 79 4 6387 18328 0
E 0 88 3 6182 17192 0
E 0 89 1 13449 9395 0
E 0 90 1 18519 18490 0
E 0 91 3 30755 18723 0
E 0 92 4 26408 6700 0
E 0 93 4 25000 6964 0
E 0 94 4 25183 31822 0
E 0 95 4 27441 27441 0
E 0 96 1 17704 6188 0
E 0 97 3 35138 33308 0
E 0 98 1 18462 18642 0
E 0 99 3 35411 36813 0
E 0 100 4 4748 9032 0
E 0 101 4 26530 14620 0
E 0 102 4 25148 56390 0
E 0 103 4 6650 52184 0
E 0 112 1 18200 6370 0
E 0 113 3 35142 33340 0
E 0 114 1 18463 18674 0
E 0 115 3 36626 36626 0
E 0 116 4 24874 14884 0
E 0 117 4 5770 10040 0
E 0 118 4 6319 19304 0
E 0 119 4 27427 23075 0
E 0 136 3 4740 8520 0
E 0 137 3 5764 8536 0
E 0 138 3 33428 33098 0
E 0 139 3 33489 35649 0
E 0 140 3 9093 11660 0
E 0 141 3 29313 11585 0
E 0 142 3 33460 33102 0
E 0 143 3 33521 36673 0
E 0 152 3 6308 16744 0
E 0 153 3 6372 16760 0
E 0 154 3 35477 35786 0
E 0 155 3 36756 33146 0
E 0 156 3 35237 36268 0
E 0 157 3 35316 33148 0
E 0 158 3 10421 20366 0
E 0 159 3 30881 20321 0
E 0 160 1 16696 6244 0
E 0 161 3 33091 33364 0
E 0 162 3 33302 34114 0
E 0 163 1 18489 18549 0
E 0 164 1 16779 10356 0
E 0 165 3 33138 34580 0
E 0 166 1 18586 18518 0
E 0 167 3 33395 33605 0
E 0 176 2 16680 6180 0
E 0 177 3 33095 33396 0
E 0 178 3 33303 34626 0
E 0 179 2 18458 18514 0
E 0 180 3 33063 34596 0
E 0 181 2 16778 10292 0
E 0 182 3 33335 33606 0
E 0 183 2 18586 18518 0
E 0 200 3 4748 9032 0
E 0 201 3 6378 17240 0
E 0 202 3 35484 35274 0
E 0 203 3 33497 33609 0
E 0 204 4 4823 32072 0
E 0 205 5 4804 12616 0
E 0 206 5 9338 38030 0
E 0 207 4 25303 31817 0
E 0 216 3 6318 17256 0
E 0 217 3 5772 9080 0
E 0 218 3 33437 33610 0
E 0 219 3 36764 35322 0
E 0 220 5 9033 53900 0
E 0 221 4 25017 23348 0
E 0 222 4 6327 18408 0
E 0 223 5 6565 51688 0
E 0 224 3 9048 7820 0
E 0 225 3 35147 33372 0
E 0 226 3 33310 36162 0
E 0 227 3 10331 20365 0
E 0 228 4 4750 10056 0
E 0 229 5 9172 61836 0
E 0 230 4 6317 19816 0
E 0 231 5 9431 46221 0
E 0 240 3 29208 7746 0
E 0 241 3 35151 33404 0
E 0 242 3 33311 36674 0
E 0 243 3 30746 20306 0
E 0 244 4 24875 31268 0
E 0 245 5 4748 9032 0
E 0 246 4 25149 48198 0
E 0 247 5 6588 52584 0
E 0 264 1 5254 9304 0
E 0 265 3 5762 9496 0
E 0 266 4 6196 16808 0
E 0 267 4 6258 19224 0
E 0 268 3 9094 10636 0
E 0 269 1 18309 10329 0
E 0 270 4 6324 16872 0
E 0 271 4 6386 20248 0
E 0 280 3 6188 17704 0
E 0 281 3 6380 17720 0
E 0 282 4 6454 52136 0
E 0 283 5 6452 49576 0
E 0 284 3 35244 35244 0
E 0 285 3 35180 35260 0
E 0 286 5 9337 62606 0
E 0 287 4 27447 25529 0
E 0 288 1 16744 6308 0
E 0 289 3 33218 35348 0
E 0 290 4 6188 17704 0
E 0 291 4 25235 31813 0
E 0 292 1 16782 10420 0
E 0 293 3 33250 35604 0
E 0 294 4 25146 23622 0
E 0 295 4 6378 17240 0
E 0 304 3 9528 7818 0
E 0 305 3 33230 35380 0
E 0 306 4 6190 18216 0
E 0 307 5 11572 61834 0
E 0 308 3 33070 35620 0
E 0 309 3 9611 12171 0
E 0 310 4 6318 17256 0
E 0 311 5 11591 53899 0
E 0 328 1 5262 9336 0
E 0 329 3 6370 18200 0
E 0 330 4 6453 51624 0
E 0 331 4 6259 17304 0
E 0 332 4 4821 14664 0
E 0 333 4 5795 48536 0
E 0 334 3 10422 18830 0
E 0 335 1 18677 18553 0
E 0 344 3 6190 18216 0
E 0 345 3 5770 10040 0
E 0 346 4 6199 17320 0
E 0 347 5 6453 51624 0
E 0 348 5 9034 37516 0
E 0 349 4 25001 24436 0
E 0 350 3 33469 34638 0
E 0 351 3 36649 34601 0
E 0 352 3 9064 6796 0
E 0 353 3 35274 35484 0
E 0 354 4 6189 19752 0
E 0 355 5 9367 62605 0
E 0 356 4 4749 11080 0
E 0 357 5 9157 64908 0
E 0 358 3 33342 36166 0
E 0 359 3 10459 19341 0
E 0 368 1 18264 6250 0
E 0 369 3 35270 35516 0
E 0 370 4 6191 20264 0
E 0 371 4 27507 21434 0
E 0 372 4 24876 47652 0
E 0 373 4 5786 44984 0
E 0 374 1 18591 18614 0
E 0 375 3 36771 36267 0
E 0 392 3 4742 9544 0
E 0 393 1 13445 9429 0
E 0 394 4 25208 7242 0
E 0 395 4 25329 48193 0
E 0 396 1 17799 10332 0
E 0 397 3 29315 10565 0
E 0 398 4 25176 7246 0
E 0 399 4 25297 64577 0
E 0 408 3 6316 17768 0
E 0 409 3 6252 17784 0
E 0 410 5 9273 46218 0
E 0 411 4 27417 15698 0
E 0 412 3 35117 34092 0
E 0 413 3 35324 35324 0
E 0 414 4 6566 53224 0
E 0 415 5 6564 49640 0
E 0 416 1 16760 6372 0
E 0 417 3 33219 35412 0
E 0 418 4 25114 23618 0
E 0 419 4 6250 18264 0
E 0 420 1 16783 10484 0
E 0 421 3 33266 36628 0
E 0 422 4 6316 17768 0
E 0 423 4 25267 15429 0
E 0 432 3 28968 7716 0
E 0 433 3 33231 35444 0
E 0 434 4 25115 31810 0
E 0 435 5 6188 17704 0
E 0 436 3 33071 36644 0
E 0 437 3 29066 12084 0
E 0 438 4 25147 15430 0
E 0 439 5 6316 17768 0
E 0 456 3 4750 10056 0
E 0 457 3 6250 18264 0
E 0 458 5 9274 38026 0
E 0 459 4 25335 15433 0
E 0 460 4 4806 30024 0
E 0 461 5 4805 47432 0
E 0 462 3 35388 35278 0
E 0 463 3 33529 34633 0
E 0 472 3 6310 18280 0
E 0 473 1 13453 9463 0
E 0 474 4 25215 15434 0
E 0 475 4 27416 8050 0
E 0 476 4 26415 23084 0
E 0 477 4 25016 8052 0
E 0 478 1 18647 18558 0
E 0 479 3 30883 18791 0
E 0 480 1 17784 6252 0
E 0 481 3 35267 35548 0
E 0 482 4 25116 56386 0
E 0 483 4 6506 53208 0
E 0 484 4 4751 12104 0
E 0 485 4 26547 13788 0
E 0 486 1 18590 18646 0
E 0 487 3 35571 35789 0
E 0 496 3 29240 6726 0
E 0 497 3 35279 35580 0
E 0 498 4 25117 64578 0
E 0 499 5 6444 52520 0
E 0 500 4 24877 64036 0
E 0 501 5 4764 43848 0
E 0 502 3 33343 35654 0
E 0 503 3 30874 19286 0
E 0 520 1 5251 9368 0
E 0 521 2 5250 9240 0
E 0 522 3 10292 16778 0
E 0 523 3 10353 19329 0
E 0 524 3 9092 8588 0
E 0 525 3 10113 11649 0
E 0 526 3 10420 16782 0
E 0 527 3 10481 20353 0
E 0 536 3 6181 18728 0
E 0 537 3 6260 16824 0
E 0 538 1 18515 18618 0
E 0 539 2 18514 18458 0
E 0 540 3 35236 33196 0
E 0 541 3 35300 33212 0
E 0 542 3 33461 36686 0
E 0 543 3 34721 36769 0
E 0 544 3 8520 4740 0
E 0 545 3 33098 33428 0
E 0 546 3 10268 17794 0
E 0 547 3 35419 34757 0
E 0 548 3 8588 9092 0
E 0 549 3 33258 33684 0
E 0 550 3 35518 34246 0
E 0 551 3 10457 17285 0
E 0 560 3 9496 5762 0
E 0 561 3 33102 33460 0
E 0 562 3 10269 18306 0
E 0 563 3 36634 34706 0
E 0 564 3 33198 33700 0
E 0 565 3 9609 10115 0
E 0 566 3 10397 17286 0
E 0 567 3 36779 34211 0
E 0 584 1 5259 9400 0
E 0 585 3 6258 19224 0
E 0 586 1 18518 18586 0
E 0 587 3 10355 17289 0
E 0 588 4 4820 45384 0
E 0 589 4 5810 46360 0
E 0 590 4 6325 18920 0
E 0 591 4 6627 51096 0
E 0 600 3 6183 19240 0
E 0 601 2 5258 9272 0
E 0 602 3 10295 17290 0
E 0 603 2 18518 18586 0
E 0 604 5 9032 4748 0
E 0 605 5 8648 4996 0
E 0 606 5 9339 29838 0
E 0 607 5 11601 25473 0
E 0 608 3 9032 4748 0
E 0 609 3 35146 33436 0
E 0 610 3 10270 19842 0
E 0 611 3 33371 36685 0
E 0 612 4 4765 41800 0
E 0 613 5 9156 12684 0
E 0 614 5 9310 54406 0
E 0 615 4 6379 19416 0
E 0 624 3 10008 7810 0
E 0 625 3 35150 33468 0
E 0 626 3 10271 20354 0
E 0 627 3 34586 36754 0
E 0 628 5 8524 12932 0
E 0 629 4 5787 42808 0
E 0 630 4 6590 52072 0
E 0 631 5 11589 21123 0
E 0 648 3 4741 10568 0
E 0 649 3 6020 8664 0
E 0 650 3 35476 33226 0
E 0 651 3 35537 35777 0
E 0 652 1 17795 10460 0
E 0 653 2 17794 10268 0
E 0 654 3 35380 33230 0
E 0 655 3 35441 36801 0
E 0 664 3 6309 18792 0
E 0 665 3 6388 16888 0
E 0 666 3 33429 35658 0
E 0 667 3 34708 33274 0
E 0 668 3 35109 36140 0
E 0 669 3 35188 33276 0
E 0 670 1 18643 18686 0
E 0 671 2 18642 18462 0
E 0 672 3 8536 5764 0
E 0 673 3 33099 33492 0
E 0 674 3 35358 34242 0
E 0 675 3 10329 18309 0
E 0 676 3 8589 10116 0
E 0 677 3 33274 34708 0
E 0 678 3 10396 17798 0
E 0 679 3 35579 33733 0
E 0 688 3 29000 4836 0
E 0 689 3 33103 33524 0
E 0 690 3 35359 34754 0
E 0 691 3 30748 17906 0
E 0 692 3 33199 34724 0
E 0 693 3 29068 9204 0
E 0 694 3 35519 33734 0
E 0 695 3 30876 17846 0
E 0 712 3 4749 11080 0
E 0 713 3 6394 19288 0
E 0 714 3 33436 35146 0
E 0 715 3 35545 33737 0
E 0 716 4 4807 64840 0
E 0 717 5 4820 45384 0
E 0 718 4 25182 40014 0
E 0 719 5 9459 29833 0
E 0 728 3 6319 19304 0
E 0 729 3 6028 9208 0
E 0 730 3 35485 33738 0
E 0 731 3 34716 35194 0
E 0 732 4 26409 55852 0
E 0 733 5 8665 21380 0
E 0 734 4 6567 51176 0
E 0 735 5 6325 18920 0
E 0 736 1 17720 6380 0
E 0 737 3 35139 33500 0
E 0 738 3 35350 36290 0
E 0 739 1 18493 18685 0
E 0 740 4 4767 42824 0
E 0 741 4 26546 63772 0
E 0 742 4 6588 52584 0
E 0 743 4 25269 48205 0
E 0 752 2 17704 6188 0
E 0 753 3 35143 33532 0
E 0 754 3 35351 36802 0
E 0 755 2 18462 18642 0
E 0 756 5 8525 29316 0
E 0 757 5 4765 41800 0
E 0 758 5 9311 46214 0
E 0 759 5 6317 19816 0
E 0 776 1 5255 9432 0
E 0 777 3 6018 11544 0
E 0 778 4 6452 49576 0
E 0 779 4 6514 51992 0
E 0 780 1 17798 10396 0
E 0 781 3 10115 9609 0
E 0 782 4 6564 49640 0
E 0 783 4 6626 53016 0
E 0 792 3 6189 19752 0
E 0 793 3 6396 17848 0
E 0 794 4 6198 19368 0
E 0 795 5 6196 16808 0
E 0 796 3 35116 35116 0
E 0 797 3 35308 35132 0
E 0 798 4 25177 64590 0
E 0 799 5 11603 27529 0
E 0 800 3 8552 6788 0
E 0 801 3 33226 35476 0
E 0 802 4 6445 50472 0
E 0 803 5 9365 29829 0
E 0 804 3 8590 11140 0
E 0 805 3 33130 35732 0
E 0 806 5 9308 21638 0
E 0 807 4 6651 50008 0
E 0 816 1 17240 6378 0
E 0 817 3 33222 35508 0
E 0 818 4 6447 50984 0
E 0 819 4 27506 63770 0
E 0 820 3 33190 35748 0
E 0 821 1 17293 10491 0
E 0 822 4 6591 50024 0
E 0 823 4 27429 55851 0
E 0 840 1 5263 9464 0
E 0 841 3 6386 20248 0
E 0 842 4 6197 18856 0
E 0 843 4 6515 50072 0
E 0 844 4 4805 47432 0
E 0 845 4 5811 15768 0
E 0 846 1 18646 18590 0
E 0 847 3 10483 18313 0
E 0 856 3 6191 20264 0
E 0 857 3 6026 12088 0
E 0 858 4 6455 50088 0
E 0 859 5 6197 18856 0
E 0 860 4 26414 39468 0
E 0 861 5 8649 22404 0
E 0 862 3 35389 34766 0
E 0 863 3 34729 34729 0
E 0 864 1 17768 6316 0
E 0 865 3 35266 35356 0
E 0 866 4 6444 52520 0
E 0 867 4 25237 64589 0
E 0 868 4 4764 43848 0
E 0 869 4 26531 62940 0
E 0 870 3 35510 36294 0
E 0 871 1 18621 18621 0
E 0 880 3 10040 5770 0
E 0 881 3 35278 35388 0
E 0 882 4 6446 53032 0
E 0 883 5 11573 23434 0
E 0 884 5 8526 45700 0
E 0 885 4 5771 12216 0
E 0 886 3 10399 19334 0
E 0 887 3 34603 36139 0
E 0 904 3 4743 11592 0
E 0 905 2 5254 9304 0
E 0 906 5 9272 5258 0
E 0 907 5 9393 46209 0
E 0 908 3 9095 9612 0
E 0 909 2 17798 10396 0
E 0 910 5 9336 5262 0
E 0 911 5 9457 62593 0
E 0 920 3 6317 19816 0
E 0 921 3 6268 17912 0
E 0 922 4 25209 48202 0
E 0 923 5 11545 13698 0
E 0 924 3 35245 34220 0
E 0 925 3 35196 35196 0
E 0 926 4 6326 20456 0
E 0 927 5 6324 16872 0
E 0 928 3 8568 7812 0
E 0 929 3 33227 35540 0
E 0 930 5 9244 21634 0
E 0 931 4 6507 51032 0
E 0 932 3 8591 12164 0
E 0 933 3 33146 36756 0
E 0 934 4 6589 50536 0
E 0 935 5 9429 13445 0
E 0 944 2 16744 6308 0
E 0 945 3 33223 35572 0
E 0 946 5 9245 29826 0
E 0 947 5 6445 50472 0
E 0 948 3 33191 36772 0
E 0 949 2 16782 10420 0
E 0 950 5 9309 13446 0
E 0 951 5 6589 50536 0
E 0 968 3 4751 12104 0
E 0 969 3 6266 20312 0
E 0 970 4 25214 40010 0
E 0 971 5 9395 13449 0
E 0 972 4 4822 62792 0
E 0 973 5 4821 14664 0
E 0 974 3 33468 35150 0
E 0 975 3 35449 34761 0
E 0 984 3 6311 20328 0
E 0 985 2 5262 9336 0
E 0 986 5 9275 13450 0
E 0 987 5 11544 6018 0
E 0 988 5 9035 21132 0
E 0 989 5 8664 6020 0
E 0 990 3 10423 18318 0
E 0 991 2 18646 18590 0
E 0 992 3 9080 5772 0
E 0 993 3 35275 35420 0
E 0 994 5 9246 54402 0
E 0 995 4 6251 20440 0
E 0 996 4 4766 44872 0
E 0 997 5 9173 15756 0
E 0 998 3 10398 19846 0
E 0 999 3 33403 35661 0
E 0 1008 2 17768 6316 0
E 0 1009 3 35271 35452 0
E 0 1010 5 9247 62594 0
E 0 1011 5 6189 19752 0
E 0 1012 5 8527 62084 0
E 0 1013 5 4749 11080 0
E 0 1014 3 35511 35782 0
E 0 1015 2 18590 18646 0
E 1 256 117 4680 4680 0
E 1 257 118 22817 22817 0
E 1 260 117 21124 8521 0
E 1 261 118 18721 22561 0
E 1 264 117 5764 8536 0
E 1 265 118 22561 18721 0
E 1 268 118 18465 18465 0
E 1 269 117 22148 8537 0
E 1 272 118 22802 27154 0
E 1 273 119 22802 27154 0
E 1 276 118 30994 27410 0
E 1 277 119 18721 22561 0
E 1 280 118 23314 31250 0
E 1 281 119 22561 18721 0
E 1 284 119 18465 18465 0
E 1 285 118 31506 31506 0
E 1 288 117 21064 4682 0
E 1 289 118 31009 23329 0
E 1 292 117 30738 19218 0
E 1 293 118 26913 23073 0
E 1 296 117 23058 23058 0
E 1 297 118 30753 19233 0
E 1 300 118 26657 18977 0
E 1 301 117 31009 23329 0
E 1 304 118 18706 26642 0
E 1 305 119 18706 26642 0
E 1 308 118 26898 26898 0
E 1 309 119 26898 26898 0
E 1 312 118 19218 30738 0
E 1 313 119 19218 30738 0
E 1 316 119 26657 18977 0
E 1 317 118 27410 30994 0
E 1 320 117 5704 4712 0
E 1 321 118 23329 31009 0
E 1 324 117 23073 26913 0
E 1 325 118 19233 30753 0
E 1 328 117 7752 4728 0
E 1 329 118 23073 26913 0
E 1 332 118 18977 26657 0
E 1 333 117 23329 31009 0
E 1 336 118 22546 18962 0
E 1 337 119 22546 18962 0
E 1 340 118 30738 19218 0
E 1 341 119 19233 30753 0
E 1 344 118 23058 23058 0
E 1 345 119 23058 23058 0
E 1 348 119 18977 26657 0
E 1 349 118 31250 23314 0
E 1 352 118 18450 18450 0
E 1 353 119 18450 18450 0
E 1 356 118 26642 18706 0
E 1 357 119 26642 18706 0
E 1 360 118 18962 22546 0
E 1 361 119 18962 22546 0
E 1 364 119 27154 22802 0
E 1 365 118 27154 22802 0
E 1 368 117 22088 4714 0
E 1 369 118 31521 31521 0
E 1 372 117 30994 27410 0
E 1 373 118 27425 31265 0
E 1 376 117 23314 31250 0
E 1 377 118 31265 27425 0
E 1 380 118 27169 27169 0
E 1 381 117 31506 31506 0
E 1 384 117 12616 4804 0
E 1 385 118 50465 54561 0
E 1 388 117 29060 8660 0
E 1 389 118 54561 50465 0
E 1 392 118 50209 50209 0
E 1 393 117 13700 8661 0
E 1 396 117 30084 8645 0
E 1 397 118 54305 54305 0
E 1 400 118 50450 58898 0
E 1 401 119 50450 58898 0
E 1 404 118 58642 62994 0
E 1 405 119 54561 50465 0
E 1 408 119 50209 50209 0
E 1 409 118 50962 63250 0
E 1 412 118 59154 59154 0
E 1 413 119 54305 54305 0
E 1 416 117 29000 4836 0
E 1 417 118 58657 62753 0
E 1 420 117 61768 4852 0
E 1 421 118 62753 58657 0
E 1 424 118 58401 58401 0
E 1 425 117 31048 4853 0
E 1 428 117 62753 58657 0
E 1 429 118 62497 62497 0
E 1 432 118 54546 50706 0
E 1 433 119 54546 50706 0
E 1 436 118 62738 54802 0
E 1 437 119 62738 54802 0
E 1 440 119 55058 55058 0
E 1 441 118 55058 55058 0
E 1 444 118 63250 50962 0
E 1 445 119 62497 62497 0
E 1 448 118 50194 50194 0
E 1 449 119 50194 50194 0
E 1 452 118 58386 54290 0
E 1 453 119 55073 59169 0
E 1 456 119 50706 54546 0
E 1 457 118 50706 54546 0
E 1 460 118 58898 50450 0
E 1 461 119 54817 63009 0
E 1 464 117 13640 4838 0
E 1 465 118 50977 63265 0
E 1 468 117 31108 8694 0
E 1 469 118 55073 59169 0
E 1 472 118 50721 58913 0
E 1 473 117 15688 4855 0
E 1 476 117 32132 8679 0
E 1 477 118 54817 63009 0
E 1 480 117 30024 4806 0
E 1 481 118 59169 55073 0
E 1 484 117 62738 54802 0
E 1 485 118 63265 50977 0
E 1 488 118 58913 50721 0
E 1 489 117 32072 4823 0
E 1 492 117 63250 50962 0
E 1 493 118 63009 54817 0
E 1 496 118 54290 58386 0
E 1 497 119 54290 58386 0
E 1 500 118 62482 62482 0
E 1 501 119 62482 62482 0
E 1 504 119 54802 62738 0
E 1 505 118 54802 62738 0
E 1 508 118 62994 58642 0
E 1 509 119 62994 58642 0
E 1 768 117 4936 4808 0
E 1 769 118 23585 55585 0
E 1 772 118 19489 51233 0
E 1 773 117 21380 8665 0
E 1 776 117 6020 8664 0
E 1 777 118 23841 51489 0
E 1 780 117 22404 8649 0
E 1 781 118 19745 55329 0
E 1 784 118 23570 59922 0
E 1 785 119 23570 59922 0
E 1 788 119 19489 51233 0
E 1 789 118 31762 64274 0
E 1 792 118 24082 64018 0
E 1 793 119 23841 51489 0
E 1 796 118 32274 60178 0
E 1 797 119 19745 55329 0
E 1 800 118 19474 51218 0
E 1 801 119 19474 51218 0
E 1 804 119 27666 55570 0
E 1 805 118 27666 55570 0
E 1 808 118 19986 55314 0
E 1 809 119 19986 55314 0
E 1 812 118 28178 51474 0
E 1 813 119 27937 64033 0
E 1 816 117 21320 4842 0
E 1 817 118 31777 64289 0
E 1 820 118 27681 59937 0
E 1 821 117 31762 64274 0
E 1 824 117 23368 4858 0
E 1 825 118 32033 60193 0
E 1 828 117 32033 60193 0
E 1 829 118 27937 64033 0
E 1 832 117 5960 4840 0
E 1 833 118 24097 63777 0
E 1 836 118 20001 59425 0
E 1 837 117 23428 8697 0
E 1 840 117 8008 4856 0
E 1 841 118 24353 59681 0
E 1 844 117 24353 59681 0
E 1 845 118 20257 63521 0
E 1 848 118 23826 51730 0
E 1 849 119 23826 51730 0
E 1 852 119 20001 59425 0
E 1 853 118 32018 56082 0
E 1 856 118 24338 55826 0
E 1 857 119 24338 55826 0
E 1 860 118 32530 51986 0
E 1 861 119 20257 63521 0
E 1 864 117 22344 4810 0
E 1 865 118 32289 56097 0
E 1 868 118 28193 51745 0
E 1 869 117 32018 56082 0
E 1 872 117 24338 55826 0
E 1 873 118 32545 52001 0
E 1 876 117 32530 51986 0
E 1 877 118 28449 55841 0
E 1 880 118 19730 59410 0
E 1 881 119 19730 59410 0
E 1 884 119 27922 63762 0
E 1 885 118 27922 63762 0
E 1 888 118 20242 63506 0
E 1 889 119 20242 63506 0
E 1 892 118 28434 59666 0
E 1 893 119 28434 59666 0
E 1 896 120 18450 18450 0
E 1 897 121 18721 22561 0
E 1 900 121 22817 22817 0
E 1 901 120 22561 18721 0
E 1 904 121 18465 18465 0
E 1 905 120 18721 22561 0
E 1 908 121 22561 18721 0
E 1 909 120 22817 22817 0
E 1 912 121 18706 26642 0
E 1 913 122 18706 26642 0
E 1 916 122 22817 22817 0
E 1 917 121 26898 26898 0
E 1 920 122 18465 18465 0
E 1 921 121 19218 30738 0
E 1 924 122 22561 18721 0
E 1 925 121 27410 30994 0
E 1 928 121 22802 27154 0
E 1 929 122 22802 27154 0
E 1 932 122 30994 27410 0
E 1 933 121 30994 27410 0
E 1 936 122 23314 31250 0
E 1 937 121 23314 31250 0
E 1 940 122 30753 19233 0
E 1 941 121 31506 31506 0
E 1 944 120 22546 18962 0
E 1 945 121 26913 23073 0
E 1 948 121 31009 23329 0
E 1 949 120 30738 19218 0
E 1 952 121 26657 18977 0
E 1 953 120 23058 23058 0
E 1 956 121 30753 19233 0
E 1 957 120 31009 23329 0
E 1 960 121 18450 18450 0
E 1 961 122 18450 18450 0
E 1 964 122 23329 31009 0
E 1 965 121 26642 18706 0
E 1 968 122 18962 22546 0
E 1 969 121 18962 22546 0
E 1 972 122 23073 26913 0
E 1 973 121 27154 22802 0
E 1 976 120 18706 26642 0
E 1 977 121 19233 30753 0
E 1 980 121 23329 31009 0
E 1 981 120 23073 26913 0
E 1 984 121 18977 26657 0
E 1 985 120 19218 30738 0
E 1 988 121 23073 26913 0
E 1 989 120 23329 31009 0
E 1 992 121 22546 18962 0
E 1 993 122 22546 18962 0
E 1 996 122 30738 19218 0
E 1 997 121 30738 19218 0
E 1 1000 122 23058 23058 0
E 1 1001 121 23058 23058 0
E 1 1004 122 31250 23314 0
E 1 1005 121 31250 23314 0
E 1 1008 120 22802 27154 0
E 1 1009 121 27425 31265 0
E 1 1012 121 31521 31521 0
E 1 1013 120 30994 27410 0
E 1 1016 121 27169 27169 0
E 1 1017 120 23314 31250 0
E 1 1020 121 31265 27425 0
E 1 1021 120 31506 31506 0
E 117 1 3675 18465 18465 0
E 117 3 3677 18451 18482 1
E 117 5 3679 16771 10324 1
E 117 7 3681 18707 26674 1
E 117 9 3679 5251 9368 1
E 117 11 3681 37907 42034 1
E 117 13 3683 5507 11416 1
E 117 15 3685 5523 44184 1
E 117 16 3675 18450 18450 0
E 117 18 3677 18481 18481 1
E 117 20 3688 33825 33825 0
E 117 22 3690 33825 33825 0
E 117 24 3688 18465 18465 0
E 117 26 3690 18465 18465 0
E 117 28 3692 18465 18465 0
E 117 30 3694 18465 18465 0
E 117 33 3688 33810 33810 0
E 117 35 3690 33810 33810 0
E 117 37 3696 33825 33825 0
E 117 39 3698 18963 30770 1
E 117 41 3700 33825 33825 0
E 117 43 3702 33825 33825 0
E 117 45 3704 33825 33825 0
E 117 47 3706 33825 33825 0
E 117 48 3679 16696 6244 1
E 117 50 3681 18737 22577 1
E 117 52 3696 33810 33810 0
E 117 54 3698 18993 30769 1
E 117 56 3700 18450 18450 0
E 117 58 3702 18450 18450 0
E 117 60 3711 33825 33825 0
E 117 62 3713 33825 33825 0
E 117 65 3688 18450 18450 0
E 117 67 3690 18450 18450 0
E 117 69 3700 18465 18465 0
E 117 71 3702 18465 18465 0
E 117 73 3696 18465 18465 0
E 117 75 3698 42003 46130 1
E 117 77 3704 18465 18465 0
E 117 79 3706 18465 18465 0
E 117 80 3679 5176 5288 1
E 117 82 3681 37937 37937 1
E 117 84 3700 33810 33810 0
E 117 86 3702 33810 33810 0
E 117 88 3696 18450 18450 0
E 117 90 3698 42033 46129 1
E 117 92 3711 18465 18465 0
E 117 94 3713 18465 18465 0
E 117 97 3692 18450 18450 0
E 117 99 3694 18450 18450 0
E 117 101 3711 33810 33810 0
E 117 103 3713 33810 33810 0
E 117 105 3711 18450 18450 0
E 117 107 3713 18450 18450 0
E 117 109 3716 18465 18465 0
E 117 111 3718 27155 31538 1
E 117 112 3683 5432 7336 1
E 117 114 3685 5433 40104 1
E 117 116 3704 33810 33810 0
E 117 118 3706 33810 33810 0
E 117 120 3704 18450 18450 0
E 117 122 3706 18450 18450 0
E 117 124 3716 18450 18450 0
E 117 126 3718 27185 31537 1
E 117 128 3675 8520 4740 0
E 117 130 3722 33810 33810 0
E 117 132 3679 33601 33361 1
E 117 134 3725 33825 33825 0
E 117 136 3688 4740 8520 0
E 117 138 3728 33825 33825 0
E 117 140 3696 8580 8580 0
E 117 142 3731 33825 33825 0
E 117 145 3733 33810 33810 0
E 117 147 3734 33810 33810 0
E 117 149 3735 33825 33825 0
E 117 151 3737 33825 33825 0
E 117 153 3739 33825 33825 0
E 117 155 3741 33825 33825 0
E 117 157 3743 33825 33825 0
E 117 159 3745 33825 33825 0
E 117 160 3679 33556 33122 1
E 117 162 3725 33810 33810 0
E 117 164 3683 33557 33634 1
E 117 166 3746 19218 30738 1
E 117 168 3700 8580 8580 0
E 117 170 3749 33825 33825 0
E 117 172 3704 8580 8580 0
E 117 174 3752 33825 33825 0
E 117 177 3735 33810 33810 0
E 117 179 3737 33810 33810 0
E 117 181 3754 33810 33810 0
E 117 183 3755 33810 33810 0
E 117 185 3757 33825 33825 0
E 117 187 3759 33825 33825 0
E 117 189 3761 33825 33825 0
E 117 191 3763 33825 33825 0
E 117 192 3688 4680 4680 0
E 117 194 3728 33810 33810 0
E 117 196 3700 8520 4740 0
E 117 198 3749 33810 33810 0
E 117 200 3692 4680 4680 0
E 117 202 3764 33810 33810 0
E 117 204 3711 4740 8520 0
E 117 206 3766 33825 33825 0
E 117 209 3739 33810 33810 0
E 117 211 3741 33810 33810 0
E 117 213 3757 33810 33810 0
E 117 215 3759 33810 33810 0
E 117 217 3768 33810 33810 0
E 117 219 3769 33810 33810 0
E 117 221 3771 33825 33825 0
E 117 223 3773 33825 33825 0
E 117 224 3696 8520 4740 0
E 117 226 3731 33810 33810 0
E 117 228 3704 8520 4740 0
E 117 230 3752 33810 33810 0
E 117 232 3711 4680 4680 0
E 117 234 3766 33810 33810 0
E 117 236 3716 8520 4740 0
E 117 238 3775 33810 33810 0
E 117 241 3743 33810 33810 0
E 117 243 3745 33810 33810 0
E 117 245 3761 33810 33810 0
E 117 247 3763 33810 33810 0
E 117 249 3771 33810 33810 0
E 117 251 3773 33810 33810 0
E 117 253 3777 33810 33810 0
E 117 255 3778 33810 33810 0
E 117 257 3722 4740 8520 0
E 117 259 3780 18465 18465 0
E 117 261 3725 8580 8580 0
E 117 263 3782 33825 33825 0
E 117 265 3725 4740 8520 0
E 117 267 3782 18465 18465 0
E 117 269 3746 4683 53832 1
E 117 271 3784 18465 18465 0
E 117 272 3722 4680 4680 0
E 117 274 3780 18450 18450 0
E 117 276 3728 8520 4740 0
E 117 278 3788 33825 33825 0
E 117 280 3728 4680 4680 0
E 117 282 3788 18465 18465 0
E 117 284 3764 4680 4680 0
E 117 286 3791 18465 18465 0
E 117 289 3728 8580 8580 0
E 117 291 3788 33810 33810 0
E 117 293 3731 8580 8580 0
E 117 295 3793 33825 33825 0
E 117 297 3749 8580 8580 0
E 117 299 3795 33825 33825 0
E 117 301 3752 8580 8580 0
E 117 303 3797 8555 55940 1
E 117 304 3725 8520 4740 0
E 117 306 3782 33810 33810 0
E 117 308 3731 8520 4740 0
E 117 310 3793 33810 33810 0
E 117 312 3749 4680 4680 0
E 117 314 3795 18450 18450 0
E 117 316 3766 8520 4740 0
E 117 318 3803 33825 33825 0
E 117 321 3728 4740 8520 0
E 117 323 3788 18450 18450 0
E 117 325 3749 4740 8520 0
E 117 327 3795 18465 18465 0
E 117 329 3731 4740 8520 0
E 117 331 3793 18465 18465 0
E 117 333 3752 4740 8520 0
E 117 335 3797 4715 54856 1
E 117 336 3725 4680 4680 0
E 117 338 3782 18450 18450 0
E 117 340 3749 8520 4740 0
E 117 342 3795 33810 33810 0
E 117 344 3731 4680 4680 0
E 117 346 3793 18450 18450 0
E 117 348 3766 4680 4680 0
E 117 350 3803 18465 18465 0
E 117 353 3764 4740 8520 0
E 117 355 3791 18450 18450 0
E 117 357 3766 8580 8580 0
E 117 359 3803 33810 33810 0
E 117 361 3766 4740 8520 0
E 117 363 3803 18450 18450 0
E 117 365 3775 4740 8520 0
E 117 367 3806 18465 18465 0
E 117 368 3746 4788 57672 1
E 117 370 3784 18450 18450 0
E 117 372 3752 8520 4740 0
E 117 374 3797 8630 59780 1
E 117 376 3752 4680 4680 0
E 117 378 3797 4790 58696 1
E 117 380 3775 4680 4680 0
E 117 382 3806 18450 18450 0
E 117 384 3677 4936 4808 1
E 117 386 3780 8520 4740 0
E 117 388 3681 4937 37576 1
E 117 390 3782 8580 8580 0
E 117 392 3690 4740 8520 0
E 117 394 3788 4740 8520 0
E 117 396 3698 4938 53960 1
E 117 398 3793 8580 8580 0
E 117 401 3813 33810 33810 0
E 117 403 3814 33810 33810 0
E 117 405 3815 33825 33825 0
E 117 407 3816 33825 33825 0
E 117 409 3817 33825 33825 0
E 117 411 3819 33825 33825 0
E 117 413 3820 33825 33825 0
E 117 415 3822 33825 33825 0
E 117 416 3681 5012 41416 1
E 117 418 3782 8520 4740 0
E 117 420 3685 37653 41826 1
E 117 422 3784 8520 4740 0
E 117 424 3702 8580 8580 0
E 117 426 3795 8580 8580 0
E 117 428 3706 8580 8580 0
E 117 430 3797 27425 31265 1
E 117 433 3815 33810 33810 0
E 117 435 3816 33810 33810 0
E 117 437 3825 33810 33810 0
E 117 439 3826 33810 33810 0
E 117 441 3827 33825 33825 0
E 117 443 3829 33825 33825 0
E 117 445 3830 33825 33825 0
E 117 447 3832 33825 33825 0
E 117 448 3690 4680 4680 0
E 117 450 3788 4680 4680 0
E 117 452 3702 8520 4740 0
E 117 454 3795 8520 4740 0
E 117 456 3694 4680 4680 0
E 117 458 3791 4680 4680 0
E 117 460 3713 4740 8520 0
E 117 462 3803 4740 8520 0
E 117 465 3817 33810 33810 0
E 117 467 3819 33810 33810 0
E 117 469 3827 33810 33810 0
E 117 471 3829 33810 33810 0
E 117 473 3833 7991 21416 1
E 117 475 3834 33810 33810 0
E 117 477 3835 33825 33825 0
E 117 479 3837 33825 33825 0
E 117 480 3698 5028 57800 1
E 117 482 3793 8520 4740 0
E 117 484 3706 8520 4740 0
E 117 486 3797 27410 30994 1
E 117 488 3713 4680 4680 0
E 117 490 3803 4680 4680 0
E 117 492 3718 4970 57032 1
E 117 494 3806 8520 4740 0
E 117 497 3820 33810 33810 0
E 117 499 3822 33810 33810 0
E 117 501 3830 33810 33810 0
E 117 503 3832 33810 33810 0
E 117 505 3835 33810 33810 0
E 117 507 3837 33810 33810 0
E 117 509 3839 33810 33810 0
E 117 511 3840 33810 33810 0
E 117 512 3675 4680 4680 0
E 117 514 3722 18450 18450 0
E 117 516 3688 8580 8580 0
E 117 518 3728 18465 18465 0
E 117 520 3679 14401 17041 1
E 117 522 3725 18465 18465 0
E 117 524 3696 4740 8520 0
E 117 526 3731 18465 18465 0
E 117 529 3733 18450 18450 0
E 117 531 3734 18450 18450 0
E 117 533 3739 18465 18465 0
E 117 535 3741 18465 18465 0
E 117 537 3735 18465 18465 0
E 117 539 3737 18465 18465 0
E 117 541 3743 18465 18465 0
E 117 543 3745 18465 18465 0
E 117 544 3688 8520 4740 0
E 117 546 3728 18450 18450 0
E 117 548 3692 8520 4740 0
E 117 550 3764 18450 18450 0
E 117 552 3700 4680 4680 0
E 117 554 3749 18450 18450 0
E 117 556 3711 8580 8580 0
E 117 558 3766 18465 18465 0
E 117 561 3739 18450 18450 0
E 117 563 3741 18450 18450 0
E 117 565 3768 18450 18450 0
E 117 567 3769 18450 18450 0
E 117 569 3757 18450 18450 0
E 117 571 3759 18450 18450 0
E 117 573 3771 18465 18465 0
E 117 575 3773 18465 18465 0
E 117 576 3679 14356 16802 1
E 117 578 3725 18450 18450 0
E 117 580 3700 4740 8520 0
E 117 582 3749 18465 18465 0
E 117 584 3683 14357 17314 1
E 117 586 3746 46098 46098 1
E 117 588 3704 4740 8520 0
E 117 590 3752 18465 18465 0
E 117 593 3735 18450 18450 0
E 117 595 3737 18450 18450 0
E 117 597 3757 18465 18465 0
E 117 599 3759 18465 18465 0
E 117 601 3754 18450 18450 0
E 117 603 3755 18450 18450 0
E 117 605 3761 18465 18465 0
E 117 607 3763 18465 18465 0
E 117 608 3696 4680 4680 0
E 117 610 3731 18450 18450 0
E 117 612 3711 8520 4740 0
E 117 614 3766 18450 18450 0
E 117 616 3704 4680 4680 0
E 117 618 3752 18450 18450 0
E 117 620 3716 4680 4680 0
E 117 622 3775 18450 18450 0
E 117 625 3743 18450 18450 0
E 117 627 3745 18450 18450 0
E 117 629 3771 18450 18450 0
E 117 631 3773 18450 18450 0
E 117 633 3761 18450 18450 0
E 117 635 3763 18450 18450 0
E 117 637 3777 18450 18450 0
E 117 639 3778 18450 18450 0
E 117 641 3733 4740 8520 0
E 117 643 3813 4740 8520 0
E 117 645 3735 8580 8580 0
E 117 647 3815 8580 8580 0
E 117 649 3735 4740 8520 0
E 117 651 3815 4740 8520 0
E 117 653 3754 4740 8520 0
E 117 655 3825 4740 8520 0
E 117 656 3733 4680 4680 0
E 117 658 3813 4680 4680 0
E 117 660 3739 8520 4740 0
E 117 662 3817 8520 4740 0
E 117 664 3739 4680 4680 0
E 117 666 3817 4680 4680 0
E 117 668 3768 4680 4680 0
E 117 670 3833 14321 27793 1
E 117 673 3739 8580 8580 0
E 117 675 3817 8580 8580 0
E 117 677 3743 8580 8580 0
E 117 679 3820 8580 8580 0
E 117 681 3757 8580 8580 0
E 117 683 3827 8580 8580 0
E 117 685 3761 8580 8580 0
E 117 687 3830 8580 8580 0
E 117 688 3735 8520 4740 0
E 117 690 3815 8520 4740 0
E 117 692 3743 8520 4740 0
E 117 694 3820 8520 4740 0
E 117 696 3757 4680 4680 0
E 117 698 3827 4680 4680 0
E 117 700 3771 8520 4740 0
E 117 702 3835 8520 4740 0
E 117 705 3739 4740 8520 0
E 117 707 3817 4740 8520 0
E 117 709 3757 4740 8520 0
E 117 711 3827 4740 8520 0
E 117 713 3743 4740 8520 0
E 117 715 3820 4740 8520 0
E 117 717 3761 4740 8520 0
E 117 719 3830 4740 8520 0
E 117 720 3735 4680 4680 0
E 117 722 3815 4680 4680 0
E 117 724 3757 8520 4740 0
E 117 726 3827 8520 4740 0
E 117 728 3743 4680 4680 0
E 117 730 3820 4680 4680 0
E 117 732 3771 4680 4680 0
E 117 734 3835 4680 4680 0
E 117 737 3768 4740 8520 0
E 117 739 3833 14111 23714 1
E 117 741 3771 8580 8580 0
E 117 743 3835 8580 8580 0
E 117 745 3771 4740 8520 0
E 117 747 3835 4740 8520 0
E 117 749 3777 4740 8520 0
E 117 751 3839 4740 8520 0
E 117 752 3754 4680 4680 0
E 117 754 3825 4680 4680 0
E 117 756 3761 8520 4740 0
E 117 758 3830 8520 4740 0
E 117 760 3761 4680 4680 0
E 117 762 3830 4680 4680 0
E 117 764 3777 4680 4680 0
E 117 766 3839 4680 4680 0
E 117 768 3677 12616 4804 1
E 117 770 3780 4680 4680 0
E 117 772 3690 8580 8580 0
E 117 774 3788 8580 8580 0
E 117 776 3681 12617 21188 1
E 117 778 3782 4740 8520 0
E 117 780 3698 12618 53956 1
E 117 782 3793 4740 8520 0
E 117 785 3813 18450 18450 0
E 117 787 3814 18450 18450 0
E 117 789 3817 18465 18465 0
E 117 791 3819 18465 18465 0
E 117 793 3815 18465 18465 0
E 117 795 3816 18465 18465 0
E 117 797 3820 18465 18465 0
E 117 799 3822 18465 18465 0
E 117 800 3690 8520 4740 0
E 117 802 3788 8520 4740 0
E 117 804 3694 8520 4740 0
E 117 806 3791 8520 4740 0
E 117 808 3702 4680 4680 0
E 117 810 3795 4680 4680 0
E 117 812 3713 8580 8580 0
E 117 814 3803 8580 8580 0
E 117 817 3817 18450 18450 0
E 117 819 3819 18450 18450 0
E 117 821 3833 61751 37732 1
E 117 823 3834 18450 18450 0
E 117 825 3827 18450 18450 0
E 117 827 3829 18450 18450 0
E 117 829 3835 18465 18465 0
E 117 831 3837 18465 18465 0
E 117 832 3681 12692 25028 1
E 117 834 3782 4680 4680 0
E 117 836 3702 4740 8520 0
E 117 838 3795 4740 8520 0
E 117 840 3685 14613 25506 1
E 117 842 3784 4680 4680 0
E 117 844 3706 4740 8520 0
E 117 846 3797 46625 46625 1
E 117 849 3815 18450 18450 0
E 117 851 3816 18450 18450 0
E 117 853 3827 18465 18465 0
E 117 855 3829 18465 18465 0
E 117 857 3825 18450 18450 0
E 117 859 3826 18450 18450 0
E 117 861 3830 18465 18465 0
E 117 863 3832 18465 18465 0
E 117 864 3698 12708 57796 1
E 117 866 3793 4680 4680 0
E 117 868 3713 8520 4740 0
E 117 870 3803 8520 4740 0
E 117 872 3706 4680 4680 0
E 117 874 3797 46610 46354 1
E 117 876 3718 12650 57028 1
E 117 878 3806 4680 4680 0
E 117 881 3820 18450 18450 0
E 117 883 3822 18450 18450 0
E 117 885 3835 18450 18450 0
E 117 887 3837 18450 18450 0
E 117 889 3830 18450 18450 0
E 117 891 3832 18450 18450 0
E 117 893 3839 18450 18450 0
E 117 895 3840 18450 18450 0
E 117 897 3734 4740 8520 0
E 117 899 3814 4740 8520 0
E 117 901 3737 8580 8580 0
E 117 903 3816 8580 8580 0
E 117 905 3737 4740 8520 0
E 117 907 3816 4740 8520 0
E 117 909 3755 4740 8520 0
E 117 911 3826 4740 8520 0
E 117 912 3734 4680 4680 0
E 117 914 3814 4680 4680 0
E 117 916 3741 8520 4740 0
E 117 918 3819 8520 4740 0
E 117 920 3741 4680 4680 0
E 117 922 3819 4680 4680 0
E 117 924 3769 4680 4680 0
E 117 926 3834 4680 4680 0
E 117 929 3741 8580 8580 0
E 117 931 3819 8580 8580 0
E 117 933 3745 8580 8580 0
E 117 935 3822 8580 8580 0
E 117 937 3759 8580 8580 0
E 117 939 3829 8580 8580 0
E 117 941 3763 8580 8580 0
E 117 943 3832 8580 8580 0
E 117 944 3737 8520 4740 0
E 117 946 3816 8520 4740 0
E 117 948 3745 8520 4740 0
E 117 950 3822 8520 4740 0
E 117 952 3759 4680 4680 0
E 117 954 3829 4680 4680 0
E 117 956 3773 8520 4740 0
E 117 958 3837 8520 4740 0
E 117 961 3741 4740 8520 0
E 117 963 3819 4740 8520 0
E 117 965 3759 4740 8520 0
E 117 967 3829 4740 8520 0
E 117 969 3745 4740 8520 0
E 117 971 3822 4740 8520 0
E 117 973 3763 4740 8520 0
E 117 975 3832 4740 8520 0
E 117 976 3737 4680 4680 0
E 117 978 3816 4680 4680 0
E 117 980 3759 8520 4740 0
E 117 982 3829 8520 4740 0
E 117 984 3745 4680 4680 0
E 117 986 3822 4680 4680 0
E 117 988 3773 4680 4680 0
E 117 990 3837 4680 4680 0
E 117 993 3769 4740 8520 0
E 117 995 3834 4740 8520 0
E 117 997 3773 8580 8580 0
E 117 999 3837 8580 8580 0
E 117 1001 3773 4740 8520 0
E 117 1003 3837 4740 8520 0
E 117 1005 3778 4740 8520 0
E 117 1007 3840 4740 8520 0
E 117 1008 3755 4680 4680 0
E 117 1010 3826 4680 4680 0
E 117 1012 3763 8520 4740 0
E 117 1014 3832 8520 4740 0
E 117 1016 3763 4680 4680 0
E 117 1018 3832 4680 4680 0
E 117 1020 3778 4680 4680 0
E 117 1022 3840 4680 4680 0
E 118 128 1814 30340 8540 0
E 118 129 1813 33810 33810 0
E 118 136 2158 29316 8525 0
E 118 137 2159 33810 33810 0
E 118 144 1818 33825 33825 0
E 118 145 1816 27410 30994 0
E 118 152 2165 58642 62994 0
E 118 153 2167 58642 62994 0
E 118 160 1401 41268 57700 0
E 118 161 1396 50484 37237 0
E 118 168 2695 41718 50511 0
E 118 169 2696 34322 34066 0
E 118 176 1989 33825 33825 0
E 118 177 1987 42514 38162 0
E 118 184 3010 58401 58401 0
E 118 185 3012 33825 33825 0
E 118 192 2168 42002 37906 0
E 118 193 2160 42514 38162 0
E 118 200 3249 42514 38162 0
E 118 201 3250 34322 34066 0
E 118 208 2170 42258 38418 0
E 118 209 2162 42770 38674 0
E 118 216 3251 31972 20847 0
E 118 217 3253 42258 38418 0
E 118 224 2166 50194 50194 0
E 118 225 2162 58898 50450 0
E 118 232 2709 28410 50646 0
E 118 233 3477 34322 34066 0
E 118 240 2165 33825 33825 0
E 118 241 2161 46610 46354 0
E 118 248 3479 46610 46354 0
E 118 249 3475 46610 46354 0
E 118 384 1221 12932 8524 0
E 118 385 2159 50706 54546 0
E 118 392 1210 17027 10309 0
E 118 393 1986 13956 8541 0
E 118 400 2168 58913 50721 0
E 118 401 2171 27410 30994 0
E 118 408 1402 34371 33383 0
E 118 409 1989 50962 63250 0
E 118 416 1595 21096 5710 0
E 118 417 2696 62482 62482 0
E 118 424 1582 19678 51286 0
E 118 425 2158 54802 62738 0
E 118 432 3013 42529 42529 0
E 118 433 3016 58657 62753 0
E 118 440 2584 50209 50209 0
E 118 441 2937 42770 38674 0
E 118 448 3480 42529 42529 0
E 118 449 3474 58898 50450 0
E 118 456 2697 42514 38162 0
E 118 457 3013 50194 50194 0
E 118 464 1607 13422 13422 0
E 118 465 3477 58642 62994 0
E 118 472 2699 34578 34578 0
E 118 473 3015 50962 63250 0
E 118 480 2170 21614 13420 0
E 118 481 3253 58898 50450 0
E 118 488 2699 58898 50450 0
E 118 489 3011 50194 50194 0
E 118 496 3249 58913 50721 0
E 118 497 3252 46610 46354 0
E 118 504 2698 58401 58401 0
E 118 505 3010 46610 46354 0
E 118 512 1814 26500 8604 0
E 118 513 1813 18450 18450 0
E 118 520 1210 9347 9353 0
E 118 521 1986 25476 8605 0
E 118 528 1818 18465 18465 0
E 118 529 1816 46610 46354 0
E 118 536 1402 26691 17067 0
E 118 537 1989 31762 64274 0
E 118 544 2168 18962 22546 0
E 118 545 2160 27154 22802 0
E 118 552 2697 27154 22802 0
E 118 553 3013 19474 51218 0
E 118 560 2170 23058 23058 0
E 118 561 2162 31250 23314 0
E 118 568 2699 30738 19218 0
E 118 569 3015 31762 64274 0
E 118 576 1401 6708 57768 0
E 118 577 1396 23604 20921 0
E 118 584 1582 50398 50330 0
E 118 585 2158 27922 63762 0
E 118 592 1989 18465 18465 0
E 118 593 1987 27154 22802 0
E 118 600 2584 19489 51233 0
E 118 601 2937 20257 63521 0
E 118 608 2166 19474 51218 0
E 118 609 2162 28178 51474 0
E 118 616 2699 28178 51474 0
E 118 617 3011 19474 51218 0
E 118 624 2165 18465 18465 0
E 118 625 2161 27410 30994 0
E 118 632 2698 20001 59425 0
E 118 633 3010 27410 30994 0
E 118 768 1221 9092 8588 0
E 118 769 2159 27666 55570 0
E 118 776 2158 10116 8589 0
E 118 777 2159 18450 18450 0
E 118 784 2168 28193 51745 0
E 118 785 2171 46610 46354 0
E 118 792 2165 24082 64018 0
E 118 793 2167 24082 64018 0
E 118 800 3480 27169 27169 0
E 118 801 3474 28178 51474 0
E 118 808 3249 27154 22802 0
E 118 809 3250 26642 18706 0
E 118 816 1607 17262 14510 0
E 118 817 3477 24082 64018 0
E 118 824 3251 22546 18962 0
E 118 825 3253 23058 23058 0
E 118 832 1595 9576 6798 0
E 118 833 2696 20242 63506 0
E 118 840 2695 10998 51599 0
E 118 841 2696 26642 18706 0
E 118 848 3013 27169 27169 0
E 118 849 3016 24097 63777 0
E 118 856 3010 20001 59425 0
E 118 857 3012 18465 18465 0
E 118 864 2170 17774 14508 0
E 118 865 3253 28178 51474 0
E 118 872 2709 59130 51674 0
E 118 873 3477 26642 18706 0
E 118 880 3249 28193 51745 0
E 118 881 3252 27410 30994 0
E 118 888 3479 27410 30994 0
E 118 889 3475 27410 30994 0
E 119 1 1016 22817 22817 0
E 119 9 1069 14434 17177 0
E 119 16 1016 27154 22802 0
E 119 24 1223 18465 18465 0
E 119 32 1069 50727 58917 0
E 119 40 1597 26657 18977 0
E 119 49 1223 46866 46866 0
E 119 57 1597 46354 46610 0
E 119 64 1069 27687 59945 0
E 119 72 1402 18977 26657 0
E 119 81 1223 31506 31506 0
E 119 89 1402 30994 27410 0
E 119 97 1240 48914 48146 0
E 119 105 1603 32018 56082 0
E 119 112 1085 18216 6190 0
E 119 120 1609 20001 59425 0
E 119 128 1816 51233 19489 0
E 119 136 2161 50209 50209 0
E 119 145 1816 64274 31762 0
E 119 153 2171 63762 27922 0
E 119 161 1397 54580 49525 0
E 119 169 2700 46354 46610 0
E 119 176 1988 28335 50917 0
E 119 184 3014 29384 4943 0
E 119 193 2161 63250 50962 0
E 119 201 3252 62738 54802 0
E 119 208 2171 51745 28193 0
E 119 216 3252 50721 58913 0
E 119 224 2167 33825 33825 0
E 119 232 3475 58913 50721 0
E 119 241 2160 63250 50962 0
E 119 249 3474 46354 46610 0
E 119 256 1240 35873 35873 0
E 119 264 1223 33825 33825 0
E 119 273 1085 53122 10781 0
E 119 281 1069 33634 33557 0
E 119 289 1609 55058 55058 0
E 119 297 1402 38674 42770 0
E 119 304 1603 58401 58401 0
E 119 312 1402 42017 42017 0
E 119 321 1609 32018 56082 0
E 119 329 1597 23314 31250 0
E 119 336 1603 20001 59425 0
E 119 344 1597 34337 34337 0
E 119 352 1419 44065 44577 0
E 119 360 1609 58401 58401 0
E 119 369 1419 40722 44306 0
E 119 377 1603 55058 55058 0
E 119 385 2167 46866 46866 0
E 119 393 1988 15354 50901 0
E 119 400 2160 50209 50209 0
E 119 408 1397 33347 33349 0
E 119 416 3009 29256 4686 0
E 119 424 2584 42017 42017 0
E 119 433 2700 63250 50962 0
E 119 441 2584 38674 42770 0
E 119 448 3474 34337 34337 0
E 119 456 2700 34337 34337 0
E 119 465 3475 54546 50706 0
E 119 473 3014 13964 9087 0
E 119 481 3250 62738 54802 0
E 119 489 3009 48772 8573 0
E 119 496 3250 50721 58913 0
E 119 504 2700 50209 50209 0
E 119 512 1816 35873 35873 0
E 119 520 1397 10307 17033 0
E 119 529 1816 48914 48146 0
E 119 537 1988 46074 51929 0
E 119 545 2161 32530 51986 0
E 119 553 3014 25484 9151 0
E 119 560 2171 44065 44577 0
E 119 568 2700 26657 18977 0
E 119 577 1397 23860 49593 0
E 119 585 2584 30994 27410 0
E 119 592 1988 59055 51945 0
E 119 600 2584 18977 26657 0
E 119 608 2167 18465 18465 0
E 119 616 2700 19489 51233 0
E 119 625 2160 32530 51986 0
E 119 633 3009 32018 56082 0
E 119 641 1835 30994 27410 0
E 119 649 2197 31506 31506 0
E 119 656 1835 18977 26657 0
E 119 664 2205 20001 59425 0
E 119 672 2197 33825 33825 0
E 119 680 3485 19489 51233 0
E 119 689 2205 55058 55058 0
E 119 697 3485 63250 50962 0
E 119 704 2197 18465 18465 0
E 119 712 3259 19489 51233 0
E 119 721 2205 32018 56082 0
E 119 729 3259 32530 51986 0
E 119 737 1426 40756 29151 0
E 119 745 2711 40722 44306 0
E 119 752 2008 27169 27169 0
E 119 760 3024 19489 51233 0
E 119 769 2167 31506 31506 0
E 119 777 2171 40722 44306 0
E 119 784 2160 19489 51233 0
E 119 792 2161 19489 51233 0
E 119 800 3474 26657 18977 0
E 119 808 3252 27681 59937 0
E 119 817 3475 23826 51730 0
E 119 825 3252 24338 55826 0
E 119 832 3009 10056 4750 0
E 119 840 3014 10184 5007 0
E 119 849 2700 32530 51986 0
E 119 857 2700 23314 31250 0
E 119 865 3250 24338 55826 0
E 119 873 3474 23314 31250 0
E 119 880 3250 27681 59937 0
E 119 888 3475 28193 51745 0
E 119 896 1426 36419 33519 0
E 119 904 2205 58401 58401 0
E 119 913 2008 22802 27154 0
E 119 921 2197 46866 46866 0
E 119 929 3024 63250 50962 0
E 119 937 3259 63250 50962 0
E 119 944 2711 51745 28193 0
E 119 952 3259 50209 50209 0
E 119 961 3024 32530 51986 0
E 119 969 3485 32530 51986 0
E 119 976 2711 44065 44577 0
E 119 984 3485 50209 50209 0
E 119 992 2593 44065 44577 0
E 119 1000 3024 50209 50209 0
E 119 1009 2593 40722 44306 0
E 119 1017 2711 63762 27922 0
E 120 1 1017 18465 18465 0
E 120 5 1082 33810 33810 0
E 120 9 1082 18450 18450 0
E 120 13 1082 35858 35858 0
E 120 16 1017 18450 18450 0
E 120 20 1244 33825 33825 0
E 120 24 1244 18465 18465 0
E 120 28 1244 35873 35873 0
E 120 33 1244 33810 33810 0
E 120 37 1426 34322 34066 0
E 120 41 1624 26642 18706 0
E 120 45 1624 59410 19730 0
E 120 48 1082 33825 33825 0
E 120 52 1426 34337 34337 0
E 120 56 1624 34337 34337 0
E 120 60 1624 58913 50721 0
E 120 65 1244 18450 18450 0
E 120 69 1624 34322 34066 0
E 120 73 1426 26642 18706 0
E 120 77 1624 36370 36114 0
E 120 80 1082 18465 18465 0
E 120 84 1624 26657 18977 0
E 120 88 1426 26657 18977 0
E 120 92 1624 28193 51745 0
E 120 97 1244 35858 35858 0
E 120 101 1624 58898 50450 0
E 120 105 1624 28178 51474 0
E 120 109 1426 36370 36114 0
E 120 112 1082 35873 35873 0
E 120 116 1624 59425 20001 0
E 120 120 1624 36385 36385 0
E 120 124 1426 36385 36385 0
E 120 257 1832 44562 39954 0
E 120 261 2194 51730 23826 0
E 120 265 2194 44050 40210 0
E 120 269 2003 44562 39954 0
E 120 272 1832 44577 44065 0
E 120 276 2206 59425 20001 0
E 120 280 2206 36385 36385 0
E 120 284 1426 36419 33519 0
E 120 289 2206 59410 19730 0
E 120 293 3260 59922 23570 0
E 120 297 3486 44562 39954 0
E 120 301 3021 42514 38162 0
E 120 304 2194 51745 28193 0
E 120 308 3260 59937 27681 0
E 120 312 3486 59937 27681 0
E 120 316 2711 59937 27681 0
E 120 321 2206 36370 36114 0
E 120 325 3486 59922 23570 0
E 120 329 3260 44562 39954 0
E 120 333 3021 27154 22802 0
E 120 336 2194 44065 44577 0
E 120 340 3486 44577 44065 0
E 120 344 3260 44577 44065 0
E 120 348 2711 44577 44065 0
E 120 353 1426 36404 33247 0
E 120 357 2711 59922 23570 0
E 120 361 2711 44562 39954 0
E 120 365 2591 27154 22802 0
E 120 368 2003 44577 44065 0
E 120 372 3021 42529 42529 0
E 120 376 3021 27169 27169 0
E 120 380 2591 27169 27169 0
E 120 513 1832 18962 22546 0
E 120 517 2194 27154 22802 0
E 120 521 2003 18962 22546 0
E 120 525 2194 27666 55570 0
E 120 528 1832 18977 26657 0
E 120 532 2206 26657 18977 0
E 120 536 1426 26691 17067 0
E 120 540 2206 28193 51745 0
E 120 545 2206 26642 18706 0
E 120 549 3260 18962 22546 0
E 120 553 3021 42644 53599 0
E 120 557 3486 19986 55314 0
E 120 560 2194 27169 27169 0
E 120 564 3260 18977 26657 0
E 120 568 2711 18977 26657 0
E 120 572 3486 18977 26657 0
E 120 577 1426 26676 16795 0
E 120 581 2711 18962 22546 0
E 120 585 2591 50706 54546 0
E 120 589 2711 19986 55314 0
E 120 592 2003 18977 26657 0
E 120 596 3021 42569 57967 0
E 120 600 2591 50721 58913 0
E 120 604 3021 44105 25319 0
E 120 609 2206 28178 51474 0
E 120 613 3486 18962 22546 0
E 120 617 3021 44180 20951 0
E 120 621 3260 19986 55314 0
E 120 624 2194 27681 59937 0
E 120 628 3486 20001 59425 0
E 120 632 2711 20001 59425 0
E 120 636 3260 20001 59425 0
E 120 769 1832 42002 37906 0
E 120 773 2003 42002 37906 0
E 120 777 2194 42514 38162 0
E 120 781 2194 50706 54546 0
E 120 784 1832 42017 42017 0
E 120 788 1426 34371 33383 0
E 120 792 2206 34337 34337 0
E 120 796 2206 58913 50721 0
E 120 801 1426 34356 33111 0
E 120 805 2591 27666 55570 0
E 120 809 2711 42002 37906 0
E 120 813 2711 58386 54290 0
E 120 816 2003 42017 42017 0
E 120 820 2591 27681 59937 0
E 120 824 3021 27209 58031 0
E 120 828 3021 44065 44577 0
E 120 833 2206 34322 34066 0
E 120 837 3021 27284 53663 0
E 120 841 3260 42002 37906 0
E 120 845 3486 58386 54290 0
E 120 848 2194 42529 42529 0
E 120 852 2711 42017 42017 0
E 120 856 3260 42017 42017 0
E 120 860 3486 42017 42017 0
E 120 865 2206 58898 50450 0
E 120 869 3021 44050 40210 0
E 120 873 3486 42002 37906 0
E 120 877 3260 58386 54290 0
E 120 880 2194 50721 58913 0
E 120 884 2711 58401 58401 0
E 120 888 3486 58401 58401 0
E 120 892 3260 58401 58401 0
E 121 1 1017 22561 18721 0
E 121 8 1081 10305 17025 0
E 121 16 1018 26642 18706 0
E 121 25 1245 23329 31009 0
E 121 33 1245 33810 33810 0
E 121 40 1623 18450 18450 0
E 121 48 1085 17193 30758 0
E 121 57 1624 46881 46881 0
E 121 65 1245 27154 22802 0
E 121 72 1425 18465 18465 0
E 121 80 1085 44073 44587 0
E 121 89 1426 31521 31521 0
E 121 97 1245 36370 36114 0
E 121 104 1623 19986 55314 0
E 121 112 1085 20009 59439 0
E 121 121 1624 48417 48673 0
E 121 129 1817 42002 37906 0
E 121 136 1223 18053 10441 0
E 121 144 1835 20001 59425 0
E 121 153 2205 19233 30753 0
E 121 161 1419 42548 53591 0
E 121 168 2710 46369 46369 0
E 121 176 2004 27681 59937 0
E 121 185 3020 26913 23073 0
E 121 193 2202 42514 38162 0
E 121 200 2169 46881 46881 0
E 121 208 2197 20001 59425 0
E 121 217 3259 19233 30753 0
E 121 225 2202 23439 9661 0
E 121 232 3011 52858 54731 0
E 121 240 2197 44577 44065 0
E 121 249 3485 27425 31265 0
E 121 256 1223 8581 9604 0
E 121 265 2007 44562 39954 0
E 121 273 2205 62753 58657 0
E 121 280 1425 36419 33519 0
E 121 288 2169 51745 28193 0
E 121 297 3025 51218 19474 0
E 121 305 3259 62753 58657 0
E 121 312 2707 59681 24353 0
E 121 320 3011 9850 40070 0
E 121 329 3025 44562 39954 0
E 121 337 3485 55073 59169 0
E 121 344 2707 36641 36641 0
E 121 352 2710 59937 27681 0
E 121 361 2593 44562 39954 0
E 121 369 3020 63265 50977 0
E 121 376 2590 44833 44321 0
E 121 384 1223 12677 9668 0
E 121 393 1223 14213 11357 0
E 121 401 2205 42273 42273 0
E 121 408 2205 44577 44065 0
E 121 416 2169 27169 27169 0
E 121 425 3011 18554 18527 0
E 121 433 3259 42273 42273 0
E 121 440 3485 44065 44577 0
E 121 448 2710 18977 26657 0
E 121 457 2710 20257 63521 0
E 121 465 3020 34593 34593 0
E 121 472 3020 36385 36385 0
E 121 480 3011 18042 55494 0
E 121 489 2169 27937 64033 0
E 121 497 3485 42785 42785 0
E 121 504 3259 44577 44065 0
E 121 512 1817 26642 18706 0
E 121 521 2007 18450 18450 0
E 121 529 1835 62753 58657 0
E 121 536 1425 27459 21163 0
E 121 544 2202 16783 10484 0
E 121 553 3025 18450 18450 0
E 121 561 2197 62753 58657 0
E 121 568 2707 31009 23329 0
E 121 576 1419 10292 16778 0
E 121 585 2593 18450 18450 0
E 121 593 2004 55073 59169 0
E 121 600 2590 23329 31009 0
E 121 608 2202 19087 10349 0
E 121 617 3025 19986 55314 0
E 121 625 2197 64289 31777 0
E 121 632 2707 32545 52001 0
E 121 640 1817 44050 40210 0
E 121 649 1223 18309 10329 0
E 121 657 1835 19233 30753 0
E 121 664 2205 20001 59425 0
E 121 672 2202 20879 11444 0
E 121 681 3011 51322 19547 0
E 121 689 2197 42273 42273 0
E 121 696 3485 27681 59937 0
E 121 704 2202 44562 39954 0
E 121 713 2169 48417 48673 0
E 121 721 2197 19233 30753 0
E 121 728 3259 20001 59425 0
E 121 736 1419 43060 16846 0
E 121 745 2710 48929 48161 0
E 121 753 2004 27425 31265 0
E 121 760 3020 28193 51745 0
E 121 769 2007 42514 38162 0
E 121 776 1223 9861 11405 0
E 121 784 1425 34115 33398 0
E 121 793 2205 64289 31777 0
E 121 801 2593 42514 38162 0
E 121 808 2710 58657 62753 0
E 121 816 2590 42017 42017 0
E 121 825 3020 63777 24097 0
E 121 833 3025 42514 38162 0
E 121 840 3011 11898 38287 0
E 121 848 2707 34337 34337 0
E 121 857 3485 56097 32289 0
E 121 865 3025 50706 54546 0
E 121 872 2169 50977 63265 0
E 121 880 2707 58913 50721 0
E 121 889 3259 64289 31777 0
E 121 897 1081 33601 33361 0
E 121 904 1081 35393 33473 0
E 121 912 1245 42017 42017 0
E 121 921 1245 44833 44321 0
E 121 929 1425 38177 38177 0
E 121 936 1623 51218 19474 0
E 121 944 1426 42529 42529 0
E 121 953 1624 50977 63265 0
E 121 961 1623 42514 38162 0
E 121 968 1623 44562 39954 0
E 121 976 1624 27169 27169 0
E 121 985 1624 27937 64033 0
E 121 993 1623 50706 54546 0
E 121 1000 1425 40225 39969 0
E 121 1008 1624 51745 28193 0
E 121 1017 1426 44321 44833 0
E 122 1 1018 22561 18721 0
E 122 8 1084 11361 60033 0
E 122 16 1018 26642 18706 0
E 122 25 1244 22817 22817 0
E 122 33 1244 46098 46098 0
E 122 40 1623 23058 23058 0
E 122 48 1084 33558 34658 0
E 122 57 1623 46881 46881 0
E 122 65 1244 26898 26898 0
E 122 72 1425 19233 30753 0
E 122 80 1084 23574 60082 0
E 122 89 1425 31506 31506 0
E 122 97 1244 48402 48402 0
E 122 104 1623 23826 51730 0
E 122 112 1084 36118 36594 0
E 122 121 1623 48417 48673 0
E 122 129 1834 31762 64274 0
E 122 136 2196 38177 38177 0
E 122 144 1834 19489 51233 0
E 122 153 2201 19218 30738 0
E 122 161 1418 42292 61813 0
E 122 168 1608 40828 26558 0
E 122 176 2008 19489 51233 0
E 122 185 3024 26913 23073 0
E 122 193 2201 31521 31521 0
E 122 200 3257 46881 46881 0
E 122 208 2196 42258 38418 0
E 122 217 3257 34578 34578 0
E 122 225 2201 52001 32545 0
E 122 232 3484 55073 59169 0
E 122 240 2196 62738 54802 0
E 122 249 3484 38674 42770 0
E 122 257 2201 62994 58642 0
E 122 264 1418 36419 33519 0
E 122 272 2196 51233 19489 0
E 122 281 2008 30994 27410 0
E 122 289 3257 64018 24082 0
E 122 296 1608 54727 52826 0
E 122 304 3257 51745 28193 0
E 122 313 3024 50962 63250 0
E 122 321 3484 60178 32274 0
E 122 328 1608 10951 52871 0
E 122 336 3484 44065 44577 0
E 122 345 3024 24082 64018 0
E 122 353 3024 63265 50977 0
E 122 360 2592 44577 44065 0
E 122 368 1608 25980 65130 0
E 122 377 2592 40466 44818 0
E 122 385 2201 38418 42258 0
E 122 392 2201 40210 44050 0
E 122 400 2196 18465 18465 0
E 122 409 2196 19745 55329 0
E 122 417 3257 23058 23058 0
E 122 424 3484 23570 59922 0
E 122 432 3257 27169 27169 0
E 122 441 3484 27425 31265 0
E 122 449 3024 34593 34593 0
E 122 456 3024 36385 36385 0
E 122 464 1608 13692 47726 0
E 122 473 1608 14972 47863 0
E 122 481 3484 23314 31250 0
E 122 488 3257 23826 51730 0
E 122 496 3484 27681 59937 0
E 122 505 3257 27937 64033 0
E 122 512 1834 58642 62994 0
E 122 521 2008 58642 62994 0
E 122 529 1834 54561 50465 0
E 122 536 1418 27459 21163 0
E 122 544 2201 42529 42529 0
E 122 553 3024 46866 46866 0
E 122 561 2196 30738 19218 0
E 122 568 1608 34247 35422 0
E 122 576 1418 6964 25000 0
E 122 585 2592 31506 31506 0
E 122 593 2008 54561 50465 0
E 122 600 2592 19233 30753 0
E 122 608 2201 44321 44833 0
E 122 617 3024 48658 48658 0
E 122 625 2196 32018 56082 0
E 122 632 1608 35527 35527 0
E 122 640 1834 30994 27410 0
E 122 649 2196 40225 39969 0
E 122 657 1834 18721 22561 0
E 122 664 2201 19730 59410 0
E 122 672 2201 50721 58913 0
E 122 681 3484 56097 32289 0
E 122 689 2196 63506 20242 0
E 122 696 3484 39954 44562 0
E 122 704 2201 32033 60193 0
E 122 713 3257 48417 48673 0
E 122 721 2196 44306 40722 0
E 122 728 3257 36114 36370 0
E 122 736 1418 43828 25068 0
E 122 745 1608 39548 65207 0
E 122 753 2008 18721 22561 0
E 122 760 3024 28193 51745 0
E 122 768 1418 34115 33398 0
E 122 777 2201 64274 31762 0
E 122 785 2008 31762 64274 0
E 122 792 2196 50465 54561 0
E 122 800 2592 42273 42273 0
E 122 809 3024 63777 24097 0
E 122 817 2592 38162 42514 0
E 122 824 1608 28540 26618 0
E 122 832 1608 12231 22414 0
E 122 841 3484 59154 59154 0
E 122 849 3024 22802 27154 0
E 122 856 3484 42785 42785 0
E 122 864 1608 57287 22474 0
E 122 873 3257 63250 50962 0
E 122 881 3024 51474 28178 0
E 122 888 3257 50977 63265 0
E 122 896 1244 33825 33825 0
E 122 905 1244 36129 36129 0
E 122 913 1084 50017 63313 0
E 122 920 1084 52833 28353 0
E 122 928 1425 38162 42514 0
E 122 937 1623 50977 63265 0
E 122 945 1425 42273 42273 0
E 122 952 1623 64018 24082 0
E 122 960 1623 27169 27169 0
E 122 969 1623 27937 64033 0
E 122 977 1623 34578 34578 0
E 122 984 1623 36114 36370 0
E 122 992 1623 51745 28193 0
E 122 1001 1425 40466 44818 0
E 122 1009 1623 63250 50962 0
E 122 1016 1425 44577 44065 0
"#;
