// An element is the pullback on factor directions followed by optional exchange.
#![allow(dead_code)]
use crate::common::*;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
pub type Act = (usize, bool);
pub struct Action {
    pub u: D,
    pub v: D,
    pub img: [[D; 1024]; 2],
}
pub struct Group {
    pub all: Vec<Action>,
    pub inv_id: Vec<usize>,
    pub anchors: [Vec<Vec<Act>>; 2],
    pub h: Vec<Act>,
}
impl Group {
    pub fn new(verify: bool) -> Self {
        let mut out = if verify {
            Some(file(
                "automorphisms.csv",
                "U,U_inverse,A_pullback,B_pullback",
            ))
        } else {
            None
        };
        let mut all = Vec::with_capacity(20160);
        let mut anchors: [Vec<Vec<Act>>; 2] = std::array::from_fn(|_| vec![vec![]; 1024]);
        let mut index = vec![0; 65536];
        let mut tested = 0;
        let mut t1 = 0;
        for u in 0..=u16::MAX {
            let Some(v) = inv(u) else { continue };
            let id = all.len();
            index[u as usize] = id;
            let mut img = [[0; 1024]; 2];
            let mut basis = [[0; 10]; 2];
            for (a, g) in [u, tr(v)].into_iter().enumerate() {
                for i in 0..10 {
                    let m = mul(mul(g, unpack(1 << i)), tr(g));
                    assert_eq!(m, tr(m));
                    basis[a][i] = m;
                    for k in 0..10 {
                        img[a][1 << k] |= ((pack(m) >> k) & 1) << i;
                    }
                }
                for x in 1usize..1024 {
                    let low = x & x.wrapping_neg();
                    img[a][x] = img[a][x ^ low] ^ img[a][low];
                    if img[a][x] == 2 {
                        anchors[a][x].push((id, a == 1));
                    }
                }
            }
            if verify {
                let fixes = img[0][2] == 2;
                if fixes {
                    let s = |a: usize| {
                        (0..10)
                            .map(|i| img[a][1 << i].to_string())
                            .collect::<Vec<_>>()
                            .join(" ")
                    };
                    writeln!(out.as_mut().unwrap(), "{u},{v},{},{}", s(0), s(1)).unwrap();
                    assert!(matches!((u & 15, (u >> 4) & 15), (1, 2) | (2, 1)));
                }
                for i in 0..10 {
                    for j in 0..10 {
                        let p = mul(unpack(1 << i), unpack(1 << j));
                        let lhs = mul(basis[0][i], basis[1][j]);
                        assert_eq!(lhs, mul(mul(u, p), v));
                        assert_eq!(tr(lhs), mul(basis[1][j], basis[0][i]));
                        tested += 1;
                        if fixes && i != 1 {
                            assert_eq!(pack(basis[0][i]) & 2, 0);
                            t1 += 1;
                        }
                    }
                }
            }
            all.push(Action { u, v, img });
        }
        let h = anchors[0][2].clone();
        assert_eq!(all.len(), 20160);
        assert_eq!(h.len(), 192);
        let inv_id = all.iter().map(|x| index[x.v as usize]).collect();
        if verify {
            println!(
                "ambient_GL=20160 basis_products={tested} swapped_products={tested} T1_group=192 T1_products={t1}"
            );
        }
        Self {
            all,
            inv_id,
            anchors,
            h,
        }
    }
    pub fn map(&self, s: State, g: Act) -> State {
        let mut q = State::default();
        for a in 0..2 {
            for &v in &s.0[a] {
                if v == 0 {
                    break;
                }
                extend(
                    &mut q.0[a ^ (g.1 as usize)],
                    self.all[g.0].img[a][v as usize],
                );
            }
        }
        q
    }
    pub fn inverse(&self, g: Act) -> Act {
        if g.1 {
            let u = tr(self.all[g.0].u);
            (self.all.binary_search_by_key(&u, |x| x.u).unwrap(), true)
        } else {
            (self.inv_id[g.0], false)
        }
    }
    pub fn local(&self, s: State, sub: &[Act]) -> State {
        sub.iter().map(|&g| self.map(s, g)).min().unwrap()
    }
    // A full orbit can intersect the anchored domain only if one nonzero killed
    // direction goes to bit 2 on A. Such a source direction is unique per map.
    pub fn transports(&self, s: State, mut f: impl FnMut(Act, State)) {
        for a in 0..2 {
            for x in span(&s.0[a]) {
                for &g in &self.anchors[a][x as usize] {
                    f(g, self.map(s, g));
                }
            }
        }
    }
    pub fn canon(&self, s: State) -> (State, Act) {
        let mut best = None;
        self.transports(s, |g, q| {
            if best.is_none_or(|b| (q, g) < b) {
                best = Some((q, g))
            }
        });
        let (q, g) = best.unwrap();
        assert_eq!(self.map(q, self.inverse(g)), s);
        (q, g)
    }
    pub fn stabilizer(&self, s: State) -> Vec<Act> {
        let mut stab = vec![];
        self.transports(s, |g, q| {
            if q == s {
                stab.push(g)
            }
        });
        assert!(!stab.is_empty());
        stab
    }
    pub fn check(&self) {
        let t = basis(&FIRST.0[0]);
        let mut vr = vec![];
        let mut good = BTreeSet::new();
        for w in 1..1024 {
            let d = rank(t.iter().map(|&s| mul(unpack(s), unpack(w))));
            let v = (1..16).find(|&v| mul(tr(v), v) == unpack(w));
            assert_eq!(v.is_some(), d <= 4);
            if let Some(v) = v {
                assert_eq!(d, if v < 3 { 3 } else { 4 });
                vr.push((v, w));
                if d == 4 {
                    good.insert(v);
                }
            }
        }
        assert_eq!(vr.len(), 15);
        assert_eq!(rank(vr.iter().map(|&(_, w)| w)), 10);
        let mut deps = BTreeSet::new();
        for subset in 0u16..32768 {
            if subset.count_ones() == 7
                && expand(subset, &vr.iter().map(|&(_, x)| x).collect::<Vec<_>>()) == 0
            {
                deps.insert(subset);
            }
        }
        let planes = (1..16)
            .map(|h| {
                vr.iter()
                    .enumerate()
                    .fold(0, |m, (i, &(x, _))| m | ((!dot(x, h)) as u16) << i)
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(deps, planes);
        assert_eq!(planes.len(), 15);
        assert_eq!(good.len(), 13);
        assert_eq!(rank(good.iter().copied()), 4);
        let mut connected = BTreeSet::from([3]);
        for _ in 0..13 {
            for &v in &good {
                if connected.iter().any(|&u| good.contains(&(u ^ v))) {
                    connected.insert(v);
                }
            }
        }
        assert_eq!(good, connected);
        let mut easy_orbits = BTreeMap::<D, usize>::new();
        let hard = (1..16)
            .flat_map(|x| (x..16).map(move |y| xpair(x, y)))
            .collect::<BTreeSet<_>>();
        let mut n = 0;
        let mut root = file("root.csv", "x,GL_rep,U,to_x2");
        for x in 1..1024 {
            if !dot(x, 40) {
                continue;
            }
            let (r, u) = self
                .all
                .iter()
                .map(|z| (z.img[0][x as usize], z.u))
                .min()
                .unwrap();
            assert_eq!(r == 2, hard.contains(&x));
            if r == 2 {
                n += 1;
            } else {
                *easy_orbits.entry(r).or_default() += 1;
            }
            writeln!(root, "{x},{r},{u},{}", usize::from(r == 2)).unwrap();
        }
        assert_eq!(n, 60);
        println!(
            "T1_low_B=15 rank3_B=2 seven_dependencies={} good_connected={} root_hard={n} easy_orbits={} easy_profile={easy_orbits:?}",
            deps.len(),
            good.len(),
            easy_orbits.len()
        );
    }
}
