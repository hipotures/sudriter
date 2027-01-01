mod common;
mod factor;
mod group;
mod root4;
use common::*;
use group::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::Write;
fn transform(g: &Group, s: State, t: Act) -> State {
    g.map(s, g.inverse(t))
}
fn parse(g: &Group) -> (Vec<State>, Vec<Vec<(usize, Act)>>, Vec<Vec<State>>) {
    let mut list = vec![State::default(); 7000];
    let mut edges = vec![vec![]; 7000];
    let mut kids = vec![vec![]; 7000];
    for line in std::fs::read_to_string("SS4-rank25.dag")
        .unwrap()
        .lines()
        .skip(1)
    {
        let t = line.split_whitespace().collect::<Vec<_>>();
        let p = t[1].parse::<usize>().unwrap();
        if t[0] == "E" {
            let u = t[4].parse::<D>().unwrap();
            let id = g.all.binary_search_by_key(&u, |x| x.u).unwrap();
            edges[p].push((t[3].parse().unwrap(), (id, t[6] == "1")));
        } else {
            list[p] = State::from_csv(&t[2..10].join(","));
        }
    }
    for line in std::fs::read_to_string("sdt-parts.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let v = line
            .split(',')
            .map(|s| s.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        let pid = v[8] + 1000;
        let s = list[pid];
        assert_eq!(s, State::from_csv(line));
        let axis = v[9] ^ usize::from(s.dim(0) > s.dim(1));
        let m = v[10] as u16;
        let pivot = free(&s.0[axis]);
        for x in dirs(&s.0[axis]) {
            let mut j = 0;
            let mut y = 0u16;
            for k in 0..10 {
                if pivot >> k & 1 != 0 {
                    y |= (x >> k & 1) << j;
                    j += 1;
                }
            }
            if dot(m, y) {
                kids[pid].push(s.child(axis, x));
            }
        }
        assert_eq!(kids[pid].len(), v[12] + v[13] + v[14]);
    }
    (list, edges, kids)
}
fn counts(g: &Group) {
    let (list, edges, kids) = parse(g);
    let mut raw = [0usize; 5];
    raw[0] = 1;
    raw[1] = edges[0].len();
    let mut d2 = HashSet::new();
    let mut d3 = HashSet::new();
    let mut p3 = HashSet::new();
    let mut d4 = HashSet::new();
    let mut h4 = HashSet::new();
    let mut g4 = HashSet::new();
    let mut h3 = HashSet::new();
    let mut gl3 = HashSet::new();
    let mut mult = BTreeMap::<usize, (usize, usize, usize)>::new();
    let mut expanded4 = Vec::new();
    let mut weights = BTreeMap::<usize, usize>::new();
    for &(j, t2) in &edges[1] {
        let d = transform(g, list[j], t2);
        d2.insert(d);
        raw[2] += 1;
        *weights.entry(j).or_default() += 1;
        for &(k, t3) in &edges[j] {
            let s = transform(g, transform(g, list[k], t3), t2);
            raw[3] += 1;
            raw[4] += kids[k].len();
            for &s in &kids[k] {
                expanded4.push(factor::compact(transform(g, transform(g, s, t3), t2)));
            }
            d3.insert(s);
            gl3.insert(k);
            let mh = g.local(s, &g.h);
            h3.insert(mh);
            p3.insert((mh, k, t2, t3));
            let x = mult.entry(j).or_default();
            x.0 += 1;
            x.1 += kids[k].len();
        }
    }
    expanded4.sort_unstable();
    expanded4.dedup();
    println!("T1_no_symmetry_d4={}", expanded4.len());
    let no4 = expanded4.len();
    let root4 = root4::root_count(g, &expanded4);
    drop(expanded4);
    let mut f = file(
        "proof-counts.csv",
        "G2,incidences,expanded3,expanded4,subtree_width,unique_G3",
    );
    for (j, m) in mult {
        writeln!(
            f,
            "{},{},{},{},{},{}",
            j - 100,
            weights[&j],
            m.0,
            m.1,
            edges[j].len(),
            edges[j].iter().map(|x| x.0).collect::<HashSet<_>>().len()
        )
        .unwrap();
    }
    let mut g2 = HashSet::new();
    let mut g3 = HashSet::new();
    let mut g1 = HashSet::new();
    for &(j, t1) in &edges[0] {
        g1.insert(transform(g, list[j], t1));
        if j == 1 {
            for &q in &d2 {
                g2.insert(transform(g, q, t1));
            }
            for &q in &d3 {
                g3.insert(transform(g, q, t1));
            }
        }
    }
    let mut raw_base = raw;
    for m in &mut raw[2..] {
        *m *= 60;
    }
    raw_base[0] = 0;
    raw_base[1] = 1;
    println!(
        "full_tree={raw:?} raw_total={} T1_tree={raw_base:?} T1_total={}",
        raw.iter().sum::<usize>(),
        raw_base.iter().sum::<usize>()
    );
    println!(
        "T1_no_symmetry_d2={} d3={} d3_H={} d3_G={}",
        d2.len(),
        d3.len(),
        h3.len(),
        gl3.len()
    );
    println!(
        "root_no_symmetry_d1={} d2={} d3={}",
        g1.len(),
        g2.len(),
        g3.len()
    );
    for &k in &gl3 {
        for &s in &kids[k] {
            d4.insert(s);
            g4.insert(g.canon(s).0);
        }
    }
    // Path transports with the same H orbit and same anchored direction on
    // the representative differ by H after pullback. Deduplicate using that key.
    let mut anchors = HashSet::new();
    for (_, k, t2, t3) in p3 {
        let anchor = g.map(g.map(FIRST, t2), t3);
        if anchors.insert((k, anchor)) {
            for &s in &kids[k] {
                h4.insert(g.local(transform(g, transform(g, s, t3), t2), &g.h));
            }
        }
    }
    println!(
        "d4_raw_on_190={} d4_unique_coordinates_on_190={} d4_H={} d4_G={}",
        kids.iter().map(|v| v.len()).sum::<usize>(),
        d4.len(),
        h4.len(),
        g4.len()
    );
    let g_local = |s| g.local(s, &g.h);
    let mut t = file(
        "proof-totals.csv",
        "depth,raw,no_symmetry,G,stored,T1_raw,T1_no_symmetry,T1_H",
    );
    let g_count = [
        1,
        edges[0].iter().map(|x| x.0).collect::<HashSet<_>>().len(),
        weights.len(),
        gl3.len(),
        g4.len(),
    ];
    let no = [1, g1.len(), g2.len(), g3.len(), root4];
    let h = [
        0,
        1,
        d2.iter().map(|&s| g_local(s)).collect::<HashSet<_>>().len(),
        h3.len(),
        h4.len(),
    ];
    let hg = [0, 1, d2.len(), d3.len(), no4];
    let mut stored = g_count;
    stored[4] = kids.iter().map(Vec::len).sum();
    let mut total = [0usize; 7];
    for i in 0..5 {
        let r = [
            raw[i],
            no[i],
            g_count[i],
            stored[i],
            raw_base[i],
            hg[i],
            h[i],
        ];
        for j in 0..7 {
            total[j] += r[j];
        }
        writeln!(
            t,
            "{i},{}",
            r.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
        .unwrap();
    }
    writeln!(
        t,
        "total,{}",
        total
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
    .unwrap();
    println!("full_and_T1={total:?}");
    let mut out = file("leaves4-reps.csv", &format!("{HEADER},G4,G_order"));
    for (i, s) in g4.into_iter().collect::<BTreeSet<_>>().iter().enumerate() {
        writeln!(out, "{},{},{}", s.csv(), i + 1, g.stabilizer(*s).len()).unwrap();
    }
}
fn main() {
    let g = Group::new(false);
    factor::prove_coordinates(&g);
    counts(&g);
}
