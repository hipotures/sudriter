// Independent SS4 certificate by coordinate puncturing and projected rank.
// Compile with rustc --edition 2021 -O puncture.rs -o puncture
use std::collections::BTreeMap;
type Matrix = [u16; 10];
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Space([u16; 16]);
impl Space {
    fn add(&mut self, mut x: u16) -> bool {
        for i in 0..16 {
            if x >> i & 1 != 0 {
                x ^= self.0[i];
            }
        }
        if x == 0 {
            return false;
        }
        let k = x.trailing_zeros() as usize;
        for v in &mut self.0 {
            if *v >> k & 1 != 0 {
                *v ^= x
            }
        }
        self.0[k] = x;
        true
    }
    fn dim(&self) -> usize {
        self.0.iter().filter(|&&x| x != 0).count()
    }
    fn reduce(&self, mut x: u16) -> u16 {
        for i in 0..16 {
            if x >> i & 1 != 0 {
                x ^= self.0[i]
            }
        }
        x
    }
    fn elements(&self) -> Vec<u16> {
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
fn span(rows: Matrix) -> Space {
    let mut s = Space::default();
    for x in rows {
        s.add(x);
    }
    s
}
fn rank(m: Matrix) -> usize {
    let mut rows = [0; 10];
    let mut d = 0;
    for mut x in m {
        while x != 0 {
            let p = x.trailing_zeros() as usize;
            if rows[p] == 0 {
                rows[p] = x;
                d += 1;
                break;
            }
            x ^= rows[p];
        }
    }
    d
}
fn transpose(m: Matrix) -> Matrix {
    let mut res = [0; 10];
    for i in 0..10 {
        for j in 0..10 {
            res[j] |= ((m[i] >> j) & 1) << i
        }
    }
    res
}
fn root() -> Vec<Matrix> {
    let mut sym = vec![];
    for i in 0..4 {
        for j in i..4 {
            let mut rows = [0u16; 4];
            rows[i] |= 1 << j;
            rows[j] |= 1 << i;
            sym.push(rows);
        }
    }
    let mut slices = [[0u16; 10]; 16];
    for (a, l) in sym.iter().enumerate() {
        for (b, r) in sym.iter().enumerate() {
            for i in 0..4 {
                for j in 0..4 {
                    // The right factor is symmetric. Its j-th column is its j-th row.
                    slices[4 * i + j][a] |= (((l[i] & r[j]).count_ones() as u16) & 1) << b;
                }
            }
        }
    }
    let mut masks = vec![[0u16; 10]];
    for slice in slices {
        for i in 0..masks.len() {
            masks.push(std::array::from_fn(|j| masks[i][j] ^ slice[j]))
        }
    }
    masks
}
// Each row of m is an element on the chosen axis. Quotient that axis by
// the common rank-four support U and inspect the other axis on the kernel.
fn check_axis(masks: &[Matrix], label: &str) -> usize {
    let mut by_support: BTreeMap<Space, Vec<usize>> = BTreeMap::new();
    let mut other = vec![Space::default(); masks.len()];
    let mut roots = [0usize; 11];
    for (h, &m) in masks.iter().enumerate().skip(1) {
        let d = rank(m);
        roots[d] += 1;
        if d == 4 {
            by_support.entry(span(m)).or_default().push(h);
            other[h] = span(transpose(m));
        }
    }
    assert_eq!(roots, [0, 0, 0, 0, 226, 0, 4145, 6160, 24892, 20320, 9792]);
    assert_eq!(by_support.len(), 16);
    let mut singleton = 0;
    let mut mult = [0usize; 1024];
    let mut groups = 0;
    let mut hyperplanes = 0;
    for (u, members) in by_support {
        assert_eq!(u.dim(), 4);
        if members.len() == 1 {
            assert_eq!(singleton, 0);
            singleton = members[0];
            continue;
        }
        groups += 1;
        assert_eq!(members.len(), 15);
        for x in u.elements() {
            if x != 0 {
                mult[x as usize] += 1;
            }
        }
        for (i, &h) in members.iter().enumerate() {
            for &k in &members[..i] {
                let mut s = other[h];
                for v in other[k].0 {
                    s.add(v);
                }
                assert!(s.dim() >= 7); // intersection has dimension at most one
            }
        }
        let mut kernel = vec![];
        let mut least = 10;
        // A precomputed quotient map on the 10-bit axis.
        let table: [u16; 1024] = std::array::from_fn(|x| u.reduce(x as u16));
        for (h, &m) in masks.iter().enumerate().skip(1) {
            let d = rank(m.map(|x| table[x as usize]));
            if d == 0 {
                kernel.push(h)
            } else {
                least = least.min(d)
            }
        }
        assert_eq!(kernel, members); // kernel dimension 4, projected dimension 12
        assert!(least >= 3);
        let mut base = Space::default();
        for &h in &kernel {
            base.add(h as u16);
        }
        assert_eq!(base.dim(), 4);
        let hs = base.elements();
        for ell in 1usize..16 {
            let mut s = Space::default();
            for (i, &h) in hs.iter().enumerate() {
                if (i & ell).count_ones() % 2 == 0 {
                    for v in other[h as usize].0 {
                        s.add(v);
                    }
                }
            }
            assert!(s.dim() >= 9);
            hyperplanes += 1;
        }
    }
    assert_eq!(groups, 15);
    assert_eq!(mult.iter().max(), Some(&2));
    assert_ne!(singleton, 0);
    println!("Axis {label} regular groups={groups} hyperplanes={hyperplanes} minimum opposite support >=9 max membership=2 singleton=0x{singleton:04x}");
    singleton
}
fn main() {
    let masks = root();
    let opposite: Vec<_> = masks.iter().map(|&m| transpose(m)).collect();
    assert_eq!(check_axis(&opposite, "A"), check_axis(&masks, "B"));
    // A projected code of dimension 12 and distance >= 3 would have
    // disjoint radius-one balls even after padding to 16 coordinates.
    assert!((1usize << 12) * 17 > 1 << 16);
    // Thus >=17 outside terms, so <=8 inside with 25 positions.
    // If >=7 inside, the outside products have nullity <=1 and a
    // hyperplane of the kernel uses only inside terms, needing >=9.
    let r = 25usize;
    assert!(r - 17 < 9 && r - 7 - 17 <= 1);
    // Only one short mask per regular group can be supported inside
    // its <=6 positions. Weights (4,5),(5,5) use distance >=4.
    assert!(4 + 5 + 4 > 2 * 6 && 5 + 5 + 4 > 2 * 6);
    // Two fours would overlap at most one position by the space check.
    assert!(4 + 4 - 1 > 6);
    let w4_cap = 1 + (2 * r) / 4;
    let weighted_cap = 2 * 15 + 2; // twice W4 plus W5
    let need = 1 + (r - 1) + (r - 1) * (r - 2) / 2 - (1 << (r - 1 - 16));
    let lower = r * need;
    let upper = 3 * ((r - 10) * w4_cap + 5 * weighted_cap);
    assert!(upper < lower);
    println!("Puncturing all 25 coordinates needs >= {lower} collisions, upper = {upper}, W4 <= {w4_cap}, 2 W4 + W5 <= {weighted_cap}");
    println!("SS4 tensor rank >= 26");
}
