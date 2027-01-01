// Standalone SS4 rank lower bound checker. All vectors are over F2.
// rustc -O --edition 2021 certify.rs -o certify
use std::collections::BTreeMap;

type Matrix = [usize; 10]; // row masks
#[derive(Default, Clone, Copy)]
struct Space([usize; 10]);
impl Space {
    fn add(&mut self, mut x: usize) {
        while x != 0 {
            let at = &mut self.0[x.trailing_zeros() as usize];
            if *at == 0 {
                *at = x;
                return;
            }
            x ^= *at;
        }
    }
    fn dim(&self) -> usize {
        self.0.iter().filter(|&&x| x != 0).count()
    }
    fn elements(&self) -> Vec<usize> {
        let mut v = vec![0];
        for &x in &self.0 {
            if x != 0 {
                for i in 0..v.len() {
                    v.push(v[i] ^ x)
                }
            }
        }
        v
    }
}
fn rows(m: Matrix) -> Space {
    let mut s = Space::default();
    for row in m {
        s.add(row)
    }
    s
}
fn columns(m: Matrix) -> Space {
    let mut s = Space::default();
    for j in 0..10 {
        let mut v = 0;
        for i in 0..10 {
            v |= ((m[i] >> j) & 1) << i;
        }
        s.add(v)
    }
    s
}
// Kill x, keep the 9 nonpivot rows in their original bit positions.
fn project(mut m: Matrix, x: usize) -> Matrix {
    let row = m[x.trailing_zeros() as usize];
    for i in 0..10 {
        if x >> i & 1 != 0 {
            m[i] ^= row
        }
    }
    m
}
fn ss4() -> Vec<Matrix> {
    let mut sym = vec![];
    for i in 0..4 {
        for j in i..4 {
            let mut a = [[0usize; 4]; 4];
            a[i][j] = 1;
            a[j][i] = 1;
            sym.push(a);
        }
    }
    let mut slices = [[0usize; 10]; 16];
    for (a, l) in sym.iter().enumerate() {
        for (b, r) in sym.iter().enumerate() {
            for i in 0..4 {
                for j in 0..4 {
                    for k in 0..4 {
                        slices[4 * i + j][a] ^= (l[i][k] & r[k][j]) << b;
                    }
                }
            }
        }
    }
    let mut v = vec![[0usize; 10]];
    for slice in slices {
        for i in 0..v.len() {
            v.push(std::array::from_fn(|j| v[i][j] ^ slice[j]))
        }
    }
    v
}
fn tensor_product(u: usize, v: usize) -> usize {
    let mut h = 0;
    for i in 0..4 {
        if u >> i & 1 != 0 {
            h |= v << (4 * i)
        }
    }
    h
}
fn main() {
    let all = ss4();
    assert_eq!(all.len(), 65536);
    let mut low = vec![];
    let mut roots = [0; 11];
    for (h, &m) in all.iter().enumerate().skip(1) {
        let d = rows(m).dim();
        assert!(d == 4 || d >= 6);
        roots[d] += 1;
        if d == 4 {
            low.push(h)
        }
    }
    println!("Root ranks 4 to 10 = {:?}", &roots[4..]);
    let r = 23;
    let q = 1usize << (r - 16);
    let errors = 1 + r + r * (r - 1) / 2;
    let need = 2 * errors - 3 * q; // choose(m,2) >= 2m - 3
    let mut stats = BTreeMap::new();
    let mut counts = vec![0usize; 1 << 20];
    let mut touched = vec![];
    for x in 1..1024 {
        let mut threes = vec![];
        let mut high = Space::default();
        let mut jmax = 0;
        for &h in &low {
            let m = project(all[h], x);
            let b = rows(m);
            if b.dim() == 3 {
                threes.push(h);
                continue;
            }
            assert_eq!(b.dim(), 4);
            let avec = columns(m).elements();
            let bvec = b.elements();
            assert_eq!(avec.len(), 16);
            for &a in &avec[1..] {
                for &b in &bvec[1..] {
                    let id = (a << 10) + b;
                    if counts[id] == 0 {
                        touched.push(id)
                    }
                    counts[id] += 1;
                    jmax = jmax.max(counts[id]);
                    if counts[id] == 5 {
                        high.add(a)
                    }
                }
            }
        }
        let nhigh = touched.iter().filter(|&&id| counts[id] > 4).count();
        for id in touched.drain(..) {
            counts[id] = 0
        }
        let mut small = threes.len();
        if small == 30 {
            let mut covered = vec![];
            for u in 1..16 {
                let space: Vec<_> = (1..16).map(|v| tensor_product(u, v)).collect();
                if space.iter().all(|h| threes.contains(h)) {
                    let mut b = Space::default();
                    for &h in &space {
                        for row in project(all[h], x) {
                            b.add(row)
                        }
                    }
                    assert!(b.dim() >= 9);
                    // Of 15 nonzero words on L >= 9 active positions,
                    // s of weight <= 4 imply s <= 7L/(L-4) <= 12.
                    small -= 3;
                    covered.extend(space);
                }
            }
            covered.sort_unstable();
            assert_eq!(threes, covered);
        }
        // If high has dimension <= 2 then the C flattening stays
        // injective modulo high, leaving >=16 positions outside high.
        let tight = if jmax > 4 && high.dim() <= 2 {
            ((r - 16) * jmax + 16 * 4) / 4
        } else {
            r * jmax / 4
        };
        let available = 3 * (small + tight);
        if x <= 2 {
            println!("x={x} N3={} raw_J4={jmax} exceptional_pairs={nhigh} exceptional_A_dim={} support_basis={:?} short_cap={small} tight_cap={tight} collisions={available} required={need}",threes.len(),high.dim(),high.0)
        }
        assert!(available < need, "unresolved A direction {x}");
        *stats
            .entry((threes.len(), jmax, small, tight, available))
            .or_insert(0usize) += 1;
    }
    for ((n, j, s, t, c), m) in &stats {
        println!("N3={n} J4={j} short_cap={s} tight_cap={t} collisions={c} directions={m}")
    }
    assert_eq!(stats.values().sum::<usize>(), 1023);
    println!("Certified A quotients 1023 / 1023, SS4 tensor rank >= 25");
}
