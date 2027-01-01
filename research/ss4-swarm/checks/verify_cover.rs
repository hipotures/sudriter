//! Independent verification of the full cover and mixed-distance rule.
fn rank(m: &[u16]) -> usize {
    let mut t = [0u16; 16];
    let mut n = 0;
    for mut x in m.iter().copied() {
        while x != 0 {
            let j = x.trailing_zeros() as usize;
            if t[j] != 0 {
                x ^= t[j];
            } else {
                t[j] = x;
                n += 1;
                break;
            }
        }
    }
    n
}
fn outer(a: usize, b: usize) -> u16 {
    let mut x = 0;
    for i in 0..4 {
        for j in 0..4 {
            if ((a >> i) & (b >> j)) & 1 != 0 {
                x |= 1 << (4 * i + j)
            }
        }
    }
    x
}
fn products() -> Vec<u16> {
    let mut basis = vec![];
    for i in 0..4 {
        for j in i..4 {
            basis.push(outer(1 << i, 1 << j) | outer(1 << j, 1 << i));
        }
    }
    let mut output = vec![];
    for &a in &basis {
        for &b in &basis {
            let mut ab = 0;
            for i in 0..4 {
                for j in 0..4 {
                    for k in 0..4 {
                        ab ^= (((a >> (i * 4 + k)) & (b >> (k * 4 + j))) & 1) << (4 * i + j);
                    }
                }
            }
            output.push(ab);
        }
    }
    output
}
fn span(rows: &[u16]) -> Vec<u16> {
    let mut span = vec![0];
    for &row in rows {
        if !span.contains(&row) {
            for k in 0..span.len() {
                span.push(span[k] ^ row);
            }
        }
    }
    span.swap_remove(0);
    span
}

// Keep the redundant zero row so the quotient map needs no relabeling.
type Matrix = [u16; 10];
fn quotient(m: &mut Matrix, mut x: u16) {
    let pivot = m[x.trailing_zeros() as usize];
    while x != 0 {
        m[x.trailing_zeros() as usize] ^= pivot;
        x &= x - 1;
    }
}
fn contractions(p: &[u16], a: usize, b: usize, n: usize) -> Vec<Matrix> {
    assert_eq!(p.len(), a * b);
    let mut cs = vec![[0u16; 10]; 1 << n];
    for h in 1usize..(1 << n) {
        if h.is_power_of_two() {
            for (i, row) in p.chunks_exact(b).enumerate() {
                for (j, &mask) in row.iter().enumerate() {
                    if mask & h as u16 != 0 {
                        cs[h][i] |= 1 << j;
                    }
                }
            }
        } else {
            let low = h & h.wrapping_neg();
            for i in 0..a {
                cs[h][i] = cs[low][i] ^ cs[h - low][i];
            }
        }
    }
    cs
}
fn insert(p: &mut Matrix, mut x: u16) {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if p[i] == 0 {
            p[i] = x;
            break;
        }
        x ^= p[i];
    }
}
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Facts {
    n: usize,
    threes: usize,
    fours: usize,
    max_joint: usize,
    heavy_dim: usize,
    projected_distance: usize,
}

const THRESHOLD: usize = 4;
fn facts(cs: &[Matrix]) -> Option<Facts> {
    let n = cs.len().ilog2() as usize;
    let mut threes = 0;
    let mut fours = 0;
    let mut max_joint = 0;
    let mut votes: std::collections::HashMap<(u16, u16), usize> = Default::default();
    let mut heavy = [0; 10];
    let mut d = usize::MAX;
    for m in &cs[1..] {
        let weight = rank(m);
        d = d.min(weight);
        match weight {
            0..=2 => return None,
            3 => threes += 1,
            4 => {
                fours += 1;
                let cols: Vec<_> = (0..10)
                    .map(|j| {
                        m.iter()
                            .enumerate()
                            .fold(0, |v, (i, x)| v | (((x >> j) & 1) << i))
                    })
                    .collect();
                let ys = span(m);
                let xs = span(&cols);
                assert_eq!((xs.len(), ys.len()), (15, 15));
                for x in xs {
                    for &y in &ys {
                        let vote = votes.entry((x, y)).or_default();
                        *vote += 1;
                        max_joint = max_joint.max(*vote);
                        if *vote == THRESHOLD + 1 {
                            insert(&mut heavy, x);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let heavy_dim = heavy.iter().filter(|&&v| v != 0).count();
    let projected_distance = if heavy_dim == 0 {
        d
    } else {
        cs[1..]
            .iter()
            .copied()
            .map(|mut m| {
                for &x in &heavy {
                    if x != 0 {
                        quotient(&mut m, x);
                    }
                }
                rank(&m)
            })
            .min()
            .unwrap()
    };
    Some(Facts {
        n,
        threes,
        fours,
        max_joint,
        heavy_dim,
        projected_distance,
    })
}

// E nonempty errors occupy K nonzero cosets. Moving one error from a load
// to one at least two smaller reduces the number of colliding pairs.
fn collision_floor(n: usize, r: usize) -> usize {
    assert!(r > n && r <= 31);
    let e = r * (r + 1) / 2;
    let k = (1usize << (r - n)) - 1;
    let q = e / k;
    k * q * q.saturating_sub(1) / 2 + q * (e % k)
}
fn packing(n: usize) -> usize {
    (n..).find(|&r| (1usize << (r - n)) > r).unwrap()
}
impl Facts {
    fn max_short_words(&self, r: usize) -> usize {
        let outside = if self.projected_distance >= 3 {
            packing(self.n).min(r)
        } else {
            0
        };
        let incidences = outside * self.max_joint.min(THRESHOLD) + (r - outside) * self.max_joint;
        self.threes + self.fours.min(incidences / 4)
    }
    fn excludes(&self, r: usize) -> bool {
        assert!(r <= 31);
        r < packing(self.n) || collision_floor(self.n, r) > 3 * self.max_short_words(r)
    }
    fn old_pair(&self, r: usize) -> bool {
        self.threes == 0
            && r >= self.n
            && 4 * (1 + r * (r + 1) / 2) > 4 * (1usize << (r - self.n)) + 3 * r * self.max_joint
    }
}

fn verify_cover() {
    let root = contractions(&products(), 10, 10, 16);
    let root_facts = facts(&root).unwrap();
    println!("Root {root_facts:?}");
    assert_eq!((root_facts.fours, root_facts.max_joint), (226, 4));
    assert_eq!(packing(16), 21);
    assert_eq!(collision_floor(16, 23), 171);
    const H: u16 = 40;
    let mut census = std::collections::BTreeMap::<Facts, usize>::new();
    let mut covered = 0;
    let mut old = 0;
    for x in 1u16..1024 {
        if (H & x).count_ones() % 2 == 0 && x != 2 {
            continue;
        }
        let mut cs = root.clone();
        for m in &mut cs {
            quotient(m, x);
        }
        let f = facts(&cs).expect("A contracted rank below three");
        assert!(f.excludes(23), "Unresolved x={x} {f:?}");
        if x == 2 {
            println!(
                "Separate representative x=2 {f:?}, max collisions {}",
                3 * f.max_short_words(23)
            );
            assert_eq!(
                (
                    f.threes,
                    f.fours,
                    f.max_joint,
                    f.heavy_dim,
                    f.projected_distance
                ),
                (30, 196, 8, 2, 3)
            );
            assert_eq!(f.max_short_words(23), 55);
            continue;
        }
        covered += 1;
        if f.old_pair(23) {
            old += 1
        }
        *census.entry(f).or_default() += 1;
    }
    for (f, n) in census {
        println!(
            "count={n}, max collisions={}, {f:?}",
            3 * f.max_short_words(23)
        );
    }
    assert_eq!((covered, old), (512, 452));
    // Some term survives this contraction, hence its A factor lies in the cover.
    let mut contraction = [0u16; 10];
    for (i, p) in products().chunks(10).enumerate() {
        if H >> i & 1 != 0 {
            for (v, &w) in contraction.iter_mut().zip(p) {
                *v ^= w;
            }
        }
    }
    assert_ne!(rank(&contraction), 0);
    println!(
        "h=40 has contraction rank {}. Checked {covered} quotients, {old} baseline cuts. SS4 rank >= 25.",
        rank(&contraction)
    );
}

// Optional depth-two census for the next cap. Use all nine A coordinates
// except the deleted bit 1 and all ten B coordinates.
fn depth_two(axis: &str) {
    let base = products();
    let p: Vec<u16> = base
        .chunks(10)
        .enumerate()
        .filter(|(i, _)| *i != 1)
        .flat_map(|(_, m)| m.iter().copied())
        .collect();
    let dim = if axis == "A" {
        9
    } else {
        assert_eq!(axis, "B");
        10
    };
    for h in 1usize..(1 << dim) {
        let mut m = [0; 10];
        for i in 0..9 {
            for j in 0..10 {
                let (s, t) = if axis == "A" { (i, j) } else { (j, i) };
                if (h >> s) & 1 == 1 {
                    m[t] ^= p[i * 10 + j];
                }
            }
        }
        assert_ne!(rank(&m), 0);
    }
    let mut low = 0;
    let mut misses = [vec![], vec![]];
    for x in 1u16..(1 << dim) {
        let mut q = p.clone();
        let pivot = x.trailing_zeros() as usize;
        for i in 0..9 {
            for j in 0..10 {
                let (s, refpos) = if axis == "A" {
                    (i, pivot * 10 + j)
                } else {
                    (j, i * 10 + pivot)
                };
                if (x >> s) & 1 != 0 {
                    q[i * 10 + j] ^= p[refpos];
                }
            }
        }
        let f = facts(&contractions(&q, 9, 10, 16));
        if f.is_none() {
            low += 1;
        }
        for (r, miss) in [22, 23].into_iter().zip(&mut misses) {
            if !f.as_ref().is_some_and(|f| f.excludes(r)) {
                miss.push(x);
            }
        }
    }
    for (r, miss) in [22, 23].into_iter().zip(&misses) {
        let mut scores = Vec::new();
        for h in 1u16..(1 << dim) {
            scores.push((
                miss.iter()
                    .filter(|&&x| (x & h).count_ones() % 2 == 1)
                    .count(),
                h,
            ));
        }
        scores.sort_unstable();
        println!(
            "T1 axis {axis} child cap {r} directions {} distance_below_three {low} open {} best_open {} of {} first_mask {} ties {}",
            (1 << dim) - 1,
            miss.len(),
            scores[0].0,
            1 << (dim - 1),
            scores[0].1,
            scores.iter().filter(|p| p.0 == scores[0].0).count()
        );
    }
}

// Every edge adds a nonzero pure tensor. FIFO distance is exact tensor rank.
fn exact_bfs(a: usize, b: usize, n: usize) {
    let total = 1usize << (a * b * n);
    let mut atoms = vec![];
    for x in 1..1usize << a {
        for y in 1..1usize << b {
            for z in 1..1usize << n {
                let mut word = 0;
                for i in 0..a {
                    for j in 0..b {
                        if (x >> i) & (y >> j) & 1 != 0 {
                            word |= z << ((i * b + j) * n);
                        }
                    }
                }
                atoms.push(word);
            }
        }
    }
    let mut dist = vec![u8::MAX; total];
    dist[0] = 0;
    let mut q = Vec::with_capacity(total);
    q.push(0usize);
    for i in 0..total {
        let x = q[i];
        for &t in &atoms {
            let y = x ^ t;
            if dist[y] == u8::MAX {
                dist[y] = dist[x] + 1;
                q.push(y);
            }
        }
    }
    assert_eq!(q.len(), total);
    let (mut eligible, mut excluded, mut positive, mut false_cuts, mut strict) = (0, 0, 0, 0, 0);
    for (t, &d) in dist.iter().enumerate() {
        let p: Vec<u16> = (0..a * b)
            .map(|i| ((t >> (n * i)) & ((1 << n) - 1)) as u16)
            .collect();
        let cs = contractions(&p, a, b, n);
        if let Some(f) = facts(&cs) {
            if f.threes == 0 {
                direct26::check_bfs(&cs, n, f.fours, d as usize, a * b + 1);
            }
            eligible += 1;
            for r in 0..=a * b + 1 {
                if f.threes == 0
                    && r >= packing(n)
                    && output_quotients::pair_floor(n, r) > 3 * f.max_short_words(r)
                {
                    strict += 1;
                    assert!(r < d as usize);
                }
                if f.excludes(r) {
                    excluded += 1;
                    if r >= packing(n) {
                        positive += 1;
                    }
                    if r >= d as usize {
                        false_cuts += 1;
                    }
                }
            }
        }
    }
    println!(
        "BFS {a}x{b}x{n} full={total} eligible={eligible} cuts={excluded} beyond_basic_packing={positive} false_cuts={false_cuts} distance_four_pair_cuts={strict}"
    );
    assert_eq!(false_cuts, 0);
}

mod direct26;
mod output_quotients;
#[cfg(cert_probe)]
mod replay;
fn main() {
    #[cfg(cert_probe)]
    if std::env::args().nth(1).as_deref() == Some("--replay") {
        return replay::probe();
    }
    if let Some(axis) = std::env::args().nth(1) {
        if axis == "--direct" {
            return direct26::prove();
        }
        if axis == "--output" {
            return output_quotients::verify_all();
        }
        depth_two(&axis);
        return;
    }
    for (a, b, n) in [
        (2, 2, 2),
        (2, 2, 3),
        (2, 3, 2),
        (3, 2, 2),
        (3, 3, 2),
        (3, 2, 3),
        (2, 3, 3),
        (4, 4, 1),
    ] {
        exact_bfs(a, b, n);
    }
    direct26::nontrivial_bfs();
    verify_cover();
}
