#![allow(dead_code)]
include!("certificate.rs");
fn tab(terms: &[(u16, u16, u16)]) -> Table {
    let mut p = [[0; 10]; 10];
    for &(a, b, c) in terms {
        for i in 0..10 {
            for j in 0..10 {
                if a >> i & b >> j & 1 == 1 {
                    p[i][j] ^= c
                }
            }
        }
    }
    p
}
fn block3() -> Vec<(u16, u16, u16)> {
    for i in 1..8 {
        for j in 1..8 {
            for k in 1..8 {
                for l in 1..8 {
                    let terms = vec![(1, 1, 1), (2, 2, 1), (4, 4, 3), (i, j, 2), (k, l, 2)];
                    let p = tab(&terms);
                    if (1..=3).all(|h| rank(contraction(&p, h)) == 3) {
                        return terms;
                    }
                }
            }
        }
    }
    panic!()
}
fn control(k: usize) {
    let mut terms = if k == 5 { block3() } else { vec![] };
    for t in (if k == 5 { 3 } else { 0 }..k).step_by(2) {
        for (a, c) in [(1, 3), (2, 1), (3, 2)] {
            terms.push((a << t, a << t, c))
        }
    }
    let r = terms.len();
    assert_eq!(r, (3 * k + 1) / 2);
    let p = tab(&terms);
    let s = checked(&p, 2, k);
    assert!(s.iter().all(|x| x.k == k));
    let active = |h: u16| terms.iter().filter(|z| dot(z.2, h)).count();
    let tight = s.iter().filter(|x| active(x.h) == k).count();
    let mut count = census(&s, k);
    let list = inv(&s, &count, 0);
    let map: HashMap<_, _> = s.iter().map(|s| (s.h, *s)).collect();
    for i in 0..1 << 20 {
        if count[i] > 0 {
            count[i] = bill(&list[i], &map, i, r).0
        }
    }
    for &(a, b, c) in &terms {
        let h = s.iter().filter(|x| dot(x.h, c) && active(x.h) == k).count();
        assert!(count[(a as usize) << 10 | b as usize] >= h)
    }
    let vals = s.iter().map(|x| price(x, &count).0).collect::<Vec<_>>();
    let cap = bound(&vals, r);
    assert!(tight <= cap);
    println!("k={k} exact rank {r}, witness {terms:?}, actual tight {tight}, allowed {cap}, prices {vals:?}, no false cut");
}
fn main() {
    for k in [5, 6] {
        control(k)
    }
    let p = qtable(primary(), 0, 1);
    let data = checked(&p, 16, 3);
    let cap = price_limit(&data, 5, 24, 7, &[]);
    println!("A1 cap 24 tight rank-five upper bound {cap}");
}
