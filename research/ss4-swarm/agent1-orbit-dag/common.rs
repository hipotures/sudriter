// Row-major 4x4 matrices. The short coordinates are upper triangular.
#![allow(dead_code)]
use std::{
    fs::File,
    io::{BufWriter, Write},
};
pub type D = u16;
pub type Basis = [D; 4];
pub const PAIRS: [(usize, usize); 10] = [
    (0, 0),
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 1),
    (1, 2),
    (1, 3),
    (2, 2),
    (2, 3),
    (3, 3),
];
pub fn dot(a: D, b: D) -> bool {
    (a & b).count_ones() % 2 == 1
}
pub fn mul(a: D, b: D) -> D {
    let mut res = 0;
    for i in 0..4 {
        let mut v = (a >> (4 * i)) & 15;
        let mut row = 0;
        while v != 0 {
            row ^= b >> (4 * v.trailing_zeros());
            v &= v - 1;
        }
        res |= (row & 15) << (4 * i);
    }
    res
}
pub fn tr(mut a: D) -> D {
    let mut b = 0;
    while a != 0 {
        let i = a.trailing_zeros();
        b |= 1 << (4 * (i % 4) + i / 4);
        a &= a - 1;
    }
    b
}
pub fn inv(a: D) -> Option<D> {
    let mut rows: [D; 4] = std::array::from_fn(|i| ((a >> (4 * i)) & 15) | (16 << i));
    for i in 0..4 {
        let j = (i..4).find(|&j| rows[j] >> i & 1 != 0)?;
        rows.swap(i, j);
        for j in 0..4 {
            if j != i && rows[j] >> i & 1 != 0 {
                rows[j] ^= rows[i];
            }
        }
    }
    let b = (0..4).fold(0, |acc, i| acc | (rows[i] >> 4) << (4 * i));
    assert_eq!(mul(a, b), 0x8421);
    assert_eq!(mul(b, a), 0x8421);
    Some(b)
}
pub fn unpack(x: D) -> D {
    PAIRS.iter().enumerate().fold(0, |s, (k, &(i, j))| {
        s | (((x >> k) & 1) << (4 * i + j)) | (((x >> k) & 1) << (4 * j + i))
    })
}
pub fn pack(m: D) -> D {
    PAIRS
        .iter()
        .enumerate()
        .fold(0, |s, (k, &(i, j))| s | ((m >> (4 * i + j)) & 1) << k)
}
pub fn xpair(a: D, b: D) -> D {
    let mut x = 0;
    for i in 0..10 {
        if dot(mul(a, unpack(1 << i)), b) {
            x |= 1 << i;
        }
    }
    x
}
pub fn rank(mut xs: impl Iterator<Item = D>) -> usize {
    let mut piv = [0; 16];
    xs.by_ref()
        .filter(|&x| {
            let mut v = x;
            while v != 0 {
                let i = v.trailing_zeros() as usize;
                if piv[i] == 0 {
                    piv[i] = v;
                    return true;
                }
                v ^= piv[i];
            }
            false
        })
        .count()
}
pub fn file(path: &str, header: &str) -> BufWriter<File> {
    let mut f = BufWriter::new(File::create(path).unwrap());
    writeln!(f, "{header}").unwrap();
    f
}
pub fn verify_products() {
    let bits = include_str!("ss4.json")
        .split_once('[')
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0;
    let archive: Vec<D> = bits.split(',').map(|s| s.trim().parse().unwrap()).collect();
    assert_eq!(archive.len(), 100);
    for i in 0..10 {
        for j in 0..10 {
            assert_eq!(mul(unpack(1 << i), unpack(1 << j)), archive[10 * i + j]);
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Default)]
pub struct State(pub [Basis; 2]);
pub const FIRST: State = State([[2, 0, 0, 0], [0; 4]]);
pub fn extend(b: &mut Basis, mut v: D) {
    let mut n = 0;
    for &w in b.iter() {
        if w == 0 {
            break;
        }
        if v >> (w.trailing_zeros()) & 1 != 0 {
            v ^= w;
        }
        n += 1;
    }
    assert!(n < 4 && v != 0);
    let pivot = v.trailing_zeros();
    for w in &mut b[..n] {
        if *w >> pivot & 1 != 0 {
            *w ^= v;
        }
    }
    while n > 0 && b[n - 1].trailing_zeros() > pivot {
        b[n] = b[n - 1];
        n -= 1;
    }
    b[n] = v;
}
pub fn span(b: &Basis) -> Vec<D> {
    let mut v = vec![0];
    for &r in b.iter().take_while(|&&r| r != 0) {
        for j in 0..v.len() {
            v.push(r ^ v[j])
        }
    }
    v
}
pub fn free(b: &Basis) -> D {
    b.iter().fold(1023, |m, &w| m ^ (w & w.wrapping_neg()))
}
pub fn basis(b: &Basis) -> Vec<D> {
    let mask = free(b);
    (0..10)
        .filter(|&i| mask >> i & 1 == 1)
        .map(|i| {
            b.iter().fold(1 << i, |x, &w| {
                if w >> i & 1 == 1 {
                    x | (w & w.wrapping_neg())
                } else {
                    x
                }
            })
        })
        .collect()
}
pub fn masks(b: &Basis) -> impl Iterator<Item = D> + '_ {
    (1..1024).filter(|&x| b.iter().all(|&y| !dot(x, y)))
}
pub fn dirs(b: &Basis) -> impl Iterator<Item = D> {
    let mask = free(b);
    (1..1024).filter(move |&x| x & mask == x)
}
pub fn expand(mut mask: D, b: &[D]) -> D {
    let mut x = 0;
    while mask != 0 {
        x ^= b[mask.trailing_zeros() as usize];
        mask &= mask - 1;
    }
    x
}
impl State {
    pub fn from_csv(s: &str) -> Self {
        let mut it = s.split(',').map(|x| x.parse::<D>().unwrap());
        Self(std::array::from_fn(|_| {
            std::array::from_fn(|_| it.next().unwrap())
        }))
    }
    pub fn csv(&self) -> String {
        self.0
            .iter()
            .flatten()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
    pub fn dim(&self, a: usize) -> usize {
        free(&self.0[a]).count_ones() as usize
    }
    pub fn child(mut self, a: usize, x: D) -> Self {
        extend(&mut self.0[a], x);
        self
    }
    pub fn swap(mut self) -> Self {
        self.0.swap(0, 1);
        self
    }
    pub fn product(&self) -> Vec<D> {
        let (a, b) = (basis(&self.0[0]), basis(&self.0[1]));
        let mut bits = Vec::with_capacity(a.len() * b.len());
        for x in a {
            for &y in &b {
                bits.push(mul(unpack(x), unpack(y)));
            }
        }
        bits
    }
}
pub const HEADER: &str = "a0,a1,a2,a3,b0,b1,b2,b3";
pub fn read_states(path: &str) -> Vec<State> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .skip(1)
        .map(State::from_csv)
        .collect()
}
