mod common;
mod group;
use common::*;
use group::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Write;
type Reg = BTreeMap<State, usize>;
fn put(r: &mut Reg, s: State) -> usize {
    let n = r.len() + 1;
    *r.entry(s).or_insert(n)
}
fn ids(r: &Reg) -> Vec<State> {
    let mut list = vec![State::default(); r.len()];
    for (&s, &i) in r {
        list[i - 1] = s;
    }
    list
}
fn survey(g: &Group, parents: &[State], h: &mut Reg, big: &mut Reg, level: usize) {
    let mut cuts = file(
        &format!("covers{level}.csv"),
        "parent,axis,mask,width,local_H,local_G,global_H,global_G",
    );
    let mut opts = file(
        &format!("min{level}.csv"),
        "parent,axis,width,local_H,h1,ties1,local_G,h2,ties2,global_H,h3,ties3,global_G,h4,ties4",
    );
    let mut edges = file(
        &format!("edges{level}.csv"),
        "parent,axis,x,local_H,local_G,global_H,global_G,U,swap",
    );
    let mut stabs = file(&format!("stabilizers{level}.csv"), "parent,U,swap,in_H");
    let mut count = 0usize;
    for (pi, &p) in parents.iter().enumerate() {
        let pid = if level == 1 { 0 } else { pi + 1 };
        let stab = g.stabilizer(p);
        let path = stab
            .iter()
            .copied()
            .filter(|&t| g.map(FIRST, t) == FIRST)
            .collect::<Vec<_>>();
        for &t in &stab {
            writeln!(
                stabs,
                "{pid},{},{},{}",
                g.all[t.0].u,
                t.1 as u8,
                path.contains(&t) as u8
            )
            .unwrap();
        }
        let mut local: [HashMap<State, usize>; 2] = Default::default();
        for a in 0..2 {
            let dirs = dirs(&p.0[a]).collect::<Vec<_>>();
            let width = 1usize << (p.dim(a) - 1);
            let mut rows = Vec::new();
            for x in dirs {
                let s = p.child(a, x);
                let mut row = [0; 4];
                for (i, k) in [&path, &stab].iter().enumerate() {
                    let v = g.local(s, k);
                    let l = local[i].len() + 1;
                    row[i] = *local[i].entry(v).or_insert(l);
                }
                let hr = g.local(s, &g.h);
                let (br, t) = g.canon(s);
                row[2] = put(h, hr);
                row[3] = put(big, br);
                writeln!(
                    edges,
                    "{pid},{a},{x},{},{},{},{},{},{}",
                    row[0], row[1], row[2], row[3], g.all[t.0].u, t.1 as u8
                )
                .unwrap();
                rows.push((x, row));
            }
            let mut seen = vec![
                [0u16; 4];
                1 + big
                    .len()
                    .max(h.len())
                    .max(local[0].len())
                    .max(local[1].len())
            ];
            let mut best = [(usize::MAX, 0, 0); 4];
            for m in masks(&p.0[a]) {
                count += 1;
                let mut n = [0usize; 4];
                let mut w = 0;
                for &(x, r) in &rows {
                    if !dot(m, x) {
                        continue;
                    }
                    w += 1;
                    for k in 0..4 {
                        let id = r[k];
                        if seen[id][k] != m {
                            seen[id][k] = m;
                            n[k] += 1;
                        }
                    }
                }
                assert_eq!(width, w);
                assert!(n[0] >= n[1] && n[0] >= n[2] && n[1] >= n[3] && n[2] >= n[3]);
                writeln!(
                    cuts,
                    "{pid},{a},{m},{w},{},{},{},{}",
                    n[0], n[1], n[2], n[3]
                )
                .unwrap();
                for k in 0..4 {
                    if n[k] < best[k].0 {
                        best[k] = (n[k], m, 1);
                    } else if n[k] == best[k].0 {
                        best[k].2 += 1;
                    }
                }
            }
            write!(opts, "{pid},{a},{width}").unwrap();
            for (n, m, c) in best {
                write!(opts, ",{n},{m},{c}").unwrap();
            }
            writeln!(opts).unwrap();
            if level == 1 {
                println!(
                    "axis={a} width={width} H_min={} H_mask={} G_min={} G_mask={} H_classes={} G_classes={}",
                    best[2].0,
                    best[2].1,
                    best[3].0,
                    best[3].1,
                    rows.iter().map(|x| x.1[2]).collect::<BTreeSet<_>>().len(),
                    rows.iter().map(|x| x.1[3]).collect::<BTreeSet<_>>().len()
                );
            }
        }
    }
    println!(
        "level={level} parents={} masks={count} children_H={} children_G={}",
        parents.len(),
        h.len(),
        big.len()
    );
}
fn write_states(g: &Group, h: &Reg, big: &Reg, level: usize) {
    let mut out = file(
        &format!("states{level}.csv"),
        &format!("{HEADER},H_id,G_id,H_order,G_order,swap_maps,is_G_rep,d1,d2"),
    );
    let mut counts = BTreeMap::new();
    for (j, p) in ids(h).into_iter().enumerate() {
        let stab = g.stabilizer(p);
        let small = stab.iter().filter(|&&t| g.map(FIRST, t) == FIRST).count();
        let sw = stab.iter().filter(|t| t.1).count();
        let q = g.canon(p).0;
        let rep = usize::from(q == p);
        assert!(h.contains_key(&q));
        let m = counts
            .entry((p.dim(0), p.dim(1)))
            .or_insert((0usize, 0usize, 0usize));
        m.0 += 192 / small;
        m.1 += 1;
        m.2 += rep;
        writeln!(
            out,
            "{},{},{},{},{},{},{},{},{}",
            p.csv(),
            j + 1,
            big[&q],
            small,
            stab.len(),
            sw,
            rep,
            p.dim(0),
            p.dim(1)
        )
        .unwrap();
    }
    let mut out = file(
        &format!("reps{level}.csv"),
        &format!("{HEADER},G_id,H_id,H_order,G_order,swap_maps,d1,d2"),
    );
    for (j, p) in ids(big).into_iter().enumerate() {
        let stab = g.stabilizer(p);
        let small = stab.iter().filter(|&&t| g.map(FIRST, t) == FIRST).count();
        let sw = stab.iter().filter(|t| t.1).count();
        writeln!(
            out,
            "{},{},{},{},{},{},{},{}",
            p.csv(),
            j + 1,
            h[&p],
            small,
            stab.len(),
            sw,
            p.dim(0),
            p.dim(1)
        )
        .unwrap();
    }
    for ((a, b), (raw, n, m)) in counts {
        println!("depth={level} a={a} b={b} raw_subspaces={raw} H={n} G_reps={m}");
    }
}
fn main() {
    verify_products();
    let g = Group::new(true);
    g.check();
    let (mut h2, mut b2) = (Reg::new(), Reg::new());
    survey(&g, &[FIRST], &mut h2, &mut b2, 1);
    write_states(&g, &h2, &b2, 2);
    let (mut h3, mut b3) = (Reg::new(), Reg::new());
    survey(&g, &ids(&h2), &mut h3, &mut b3, 2);
    write_states(&g, &h3, &b3, 3);
}
