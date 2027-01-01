// Count the union of the 60 transported copies of T1 without storing all
// expanded nodes. A state is charged to its smallest generating root x.
use super::*;
fn restore(z: u64) -> State {
    let na = 10 - (z >> 40) as usize;
    let mut s = State::default();
    for j in 0..4 {
        let w = ((z >> (10 * (3 - j))) & 1023) as D;
        if j < na {
            s.0[0][j] = w
        } else {
            s.0[1][j - na] = w
        }
    }
    s
}
struct Membership {
    pair: [Vec<usize>; 2],
    next: [usize; 2],
    bits: [Vec<u64>; 3],
}
impl Membership {
    fn new() -> Self {
        Self {
            pair: std::array::from_fn(|_| vec![usize::MAX; 1 << 20]),
            next: [0, 0],
            bits: [vec![0; 1 << 21], vec![0; 43435 * 16], vec![0; 174251 * 16]],
        }
    }
    fn key(&self, s: State) -> (usize, usize) {
        let mut a = [0usize; 3];
        let mut k = 0;
        for &v in &s.0[0] {
            if v != 0 && v != 2 {
                a[k] = v as usize;
                k += 1;
            }
        }
        let b = s.0[1];
        match k {
            3 => {
                let d = a.map(|x| (x >> 2 << 1) | (x & 1));
                (0, (d[0] << 18) | (d[1] << 9) | d[2])
            }
            2 => (1, (((a[0] << 10) | a[1]) << 10) | b[0] as usize),
            1 => (
                2,
                (((b[0] as usize) << 20) | ((b[1] as usize) << 10)) | a[0],
            ),
            _ => unreachable!(),
        }
    }
    fn put(&mut self, s: State) {
        let (p, mut x) = self.key(s);
        if p > 0 {
            let i = &mut self.pair[p - 1][x >> 10];
            if *i == usize::MAX {
                *i = self.next[p - 1];
                self.next[p - 1] += 1;
            }
            x = (*i << 10) | (x & 1023);
        }
        let v = &mut self.bits[p][x >> 6];
        let bit = 1u64 << (x & 63);
        assert_eq!(*v & bit, 0);
        *v |= bit;
    }
    fn contains(&self, s: State) -> bool {
        let (p, mut x) = self.key(s);
        if p > 0 {
            let i = self.pair[p - 1][x >> 10];
            if i == usize::MAX {
                return false;
            }
            x = (i << 10) | (x & 1023);
        }
        (self.bits[p][x >> 6] >> (x & 63)) & 1 != 0
    }
}
pub fn root_count(g: &Group, list: &[u64]) -> usize {
    let mut seen = Membership::new();
    let mut rel = vec![Vec::<(Act, u64)>::new(); 1024];
    let mut roots = BTreeMap::new();
    for x in 1..1024 {
        if dot(x, 40) {
            if let Some(&t) = g.anchors[0][x as usize].first() {
                roots.insert(x, t);
            }
        }
    }
    assert_eq!(roots.len(), 60);
    for (i, (&x, &t)) in roots.iter().enumerate() {
        for (&y, &u) in &roots {
            if y >= x {
                break;
            }
            let q = g.all[t.0].img[0][y as usize];
            let matrix = mul(g.all[t.0].v, g.all[u.0].u);
            let j = g.all.binary_search_by_key(&matrix, |z| z.u).unwrap();
            assert_eq!(g.all[j].img[0][q as usize], 2);
            let choices = &mut rel[q as usize];
            if let Some(entry) = choices.iter_mut().find(|p| p.0.0 == j) {
                entry.1 |= 1u64 << i;
            } else {
                choices.push(((j, false), 1u64 << i));
            }
        }
    }
    for &z in list {
        seen.put(restore(z));
    }
    let mut buckets = [0u64; 3];
    let mut checks = 0u64;
    let seen = &seen;
    let rel = &rel;
    let results = std::thread::scope(|scope| {
        let handles = list
            .chunks(list.len().div_ceil(4))
            .map(|chunk| {
                scope.spawn(move || {
                    let mut buckets = [0u64; 3];
                    let mut checks = 0u64;
                    for &z in chunk {
                        let s = restore(z);
                        assert!(seen.contains(s));
                        let mut span = [0; 16];
                        let mut n = 1;
                        for &w in &s.0[0] {
                            if w == 0 {
                                break;
                            }
                            for j in 0..n {
                                span[n + j] = span[j] ^ w;
                            }
                            n *= 2;
                        }
                        let mut excluded = 0u64;
                        for &q in &span[1..n] {
                            for &(t, mask) in &rel[q as usize] {
                                if mask & !excluded == 0 {
                                    continue;
                                }
                                checks += 1;
                                if seen.contains(g.map(s, t)) {
                                    excluded |= mask;
                                }
                            }
                        }
                        buckets[10 - s.dim(1)] += 60 - u64::from(excluded.count_ones());
                    }
                    (buckets, checks)
                })
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    for (v, c) in results {
        for j in 0..3 {
            buckets[j] += v[j];
        }
        checks += c;
    }
    println!(
        "root_no_symmetry_d4={} buckets={buckets:?} cross_checks={checks}",
        buckets.iter().sum::<u64>()
    );
    buckets.iter().sum::<u64>() as usize
}
