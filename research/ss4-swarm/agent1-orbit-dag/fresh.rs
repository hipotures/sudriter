// Recompute the three established terminal rules with a second implementation.
// No dependencies on solver code, SDT traces, the orbit engine or a library.
include!("top.rs");
mod spans;
use spans::low;
use std::io::Write;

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
fn data(path: &str) -> String {
    let mut text = String::new();
    for line in fs::read_to_string(path).unwrap().lines() {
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
    #[rustfmt::skip]
    let path=env::args().nth(1).unwrap_or_else(||"SS4-rank25.plan".into());
    let (nodes, arcs) = parse(&data(&path));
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
    if let Some(path) = env::args().nth(2) {
        let mut f = std::io::BufWriter::new(fs::File::create(path).unwrap());
        writeln!(f, "node,x,branches").unwrap();
        for (id, x, j) in results {
            writeln!(f, "{id},{x},{j}").unwrap();
        }
    }
    println!("Q4_branches={total} Q4_max_branches={max} verified_lower_bound=25");
}
