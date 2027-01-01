mod common;
mod custom;
mod global;
mod joint;
use common::*;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
fn csv(path: &str) -> Vec<Vec<usize>> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .skip(1)
        .map(|s| s.split(',').map(|x| x.parse().unwrap()).collect())
        .collect()
}
#[derive(Clone, Debug)]
struct Cover {
    axis: usize,
    h: usize,
    width: usize,
    local: [usize; 2],
    kids: Vec<usize>,
    open: usize,
    cost: usize,
}
fn covers(level: usize, which: usize, all: &[Vec<usize>], cost: &[usize]) -> Vec<Vec<Cover>> {
    let mut list = vec![vec![]; 1 + all.len()];
    let mut rows = vec![[vec![], vec![]]; 1 + all.len()];
    for e in csv(&format!("edges{level}.csv")) {
        let id = e[5 + which];
        rows[e[0]][e[1]].push((e[2] as u16, id));
    }
    let mut seen = vec![0; 10000];
    for (time, r) in csv(&format!("covers{level}.csv")).into_iter().enumerate() {
        let (par, axis, h, width) = (r[0], r[1], r[2], r[3]);
        let mut kids = Vec::with_capacity(r[6 + which]);
        for &(x, id) in &rows[par][axis] {
            if dot(x, h as u16) && seen[id] != time + 1 {
                kids.push(id);
                seen[id] = time + 1;
            }
        }
        assert_eq!(kids.len(), r[6 + which]);
        kids.sort_unstable();
        let open = kids.iter().filter(|&&id| cost[id] == 0).count();
        let total = kids.iter().map(|&id| cost[id]).sum::<usize>();
        list[par].push(Cover {
            axis,
            h,
            width,
            local: [r[4], r[5]],
            kids,
            open,
            cost: total,
        });
    }
    list
}
fn uniq(v: &[Cover]) -> Vec<Cover> {
    let mut list = v.to_vec();
    list.sort_unstable_by(|a, b| (&a.kids, a.axis, a.h).cmp(&(&b.kids, b.axis, b.h)));
    list.dedup_by(|a, b| a.kids == b.kids);
    list.sort_by_key(|x| (x.open, x.kids.len(), x.cost, x.axis, x.h));
    list
}
fn sumcost(kids: &[usize], c: &[usize]) -> usize {
    kids.iter().map(|&x| c[x]).sum()
}
fn union(v: &[Cover]) -> Vec<usize> {
    v.iter()
        .flat_map(|x| x.kids.iter().copied())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}
fn main() {
    let which = 1;
    let rows = csv("reps2.csv");
    let hr = csv("states2.csv");
    let r3 = csv("reps3.csv");
    let mut costs = vec![0; r3.len() + 1];
    let mut shape = BTreeMap::new();
    for row in std::fs::read_to_string("rules3-retry.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let s = row.split(',').collect::<Vec<_>>();
        assert_eq!(s[7], "0");
        let id = s[0].parse::<usize>().unwrap();
        let w = s[10].parse::<usize>().unwrap();
        costs[id] = if s[6] == "Quotient" {
            w + 1
        } else {
            assert_eq!(s[6], "Open");
            0
        };
        let m = shape
            .entry((s[1].to_owned(), s[2].to_owned(), s[6].to_owned(), w))
            .or_insert(0usize);
        *m += 1;
    }
    println!("dispatcher_shapes={shape:?}");
    let custom = std::env::args().nth(1).is_some();
    let prefix = if custom { "custom-" } else { "" };
    if custom {
        custom::refine(&mut costs);
    }
    let first = covers(1, which, &[], &vec![1; rows.len() + 1])
        .pop()
        .unwrap();
    let next = covers(2, which, &hr, &costs);
    if std::env::args().nth(2).is_some() {
        let pr = if std::env::args().nth(2).unwrap() == "closed" {
            prefix
        } else {
            ""
        };
        global::analyze(&first, &next, &rows, &costs, 1, pr);
        if pr == "" {
            let h1 = covers(1, 0, &[], &vec![1; hr.len() + 1]).pop().unwrap();
            let h2 = covers(2, 0, &hr, &vec![1; 7000]);
            global::analyze(&h1, &h2, &rows, &[], 0, "");
        }
        return;
    }
    let mut out = file(
        &format!("{prefix}dispatch2.csv"),
        "G_id,H_id,axis,width,min_classes,mask,open_at_min,min_open,classes_at_min_open,mask_at_min_open,closed_masks,distinct_covers",
    );
    let mut choices = vec![vec![]; rows.len() + 1];
    let mut n = 0;
    for r in &rows {
        let (g, p) = (r[8], r[9]);
        for a in 0..2 {
            let l = next[p].iter().filter(|q| q.axis == a).collect::<Vec<_>>();
            let b = l.iter().min_by_key(|q| (q.kids.len(), q.h)).unwrap();
            let c = l
                .iter()
                .min_by_key(|q| (q.open, q.kids.len(), q.cost, q.h))
                .unwrap();
            let z = l.iter().filter(|q| q.open == 0).count();
            let d = l.iter().map(|q| &q.kids).collect::<BTreeSet<_>>().len();
            writeln!(
                out,
                "{g},{p},{a},{},{},{},{},{},{},{},{z},{d}",
                b.width,
                b.kids.len(),
                b.h,
                b.open,
                c.open,
                c.kids.len(),
                c.h
            )
            .unwrap();
        }
        let mut v = uniq(&next[p]);
        if v[0].open == 0 {
            n += 1;
        }
        let minimum = v[0].open;
        v.retain(|q| q.open == minimum);
        choices[g] = v;
    }
    println!("directly_closed_depth2={n} total={}", rows.len());
    let mut best = BTreeMap::new();
    let mut out = file(
        &format!("{prefix}dispatch1.csv"),
        "axis,h,width,classes,unclosed_parents,open3_union,local_min_sum,union3,unshared_cost",
    );
    for q in &first {
        let bests = q
            .kids
            .iter()
            .map(|&g| choices[g][0].clone())
            .collect::<Vec<_>>();
        let unclosed = bests.iter().filter(|p| p.open > 0).count();
        let kids = union(&bests);
        let open = kids.iter().filter(|&&x| costs[x] == 0).count();
        let sum = bests.iter().map(|p| p.kids.len()).sum::<usize>();
        let wt = sumcost(&kids, &costs);
        let value = (unclosed, open, kids.len(), sum, wt, q.h, q.kids.len());
        let x = best.entry(q.axis).or_insert(value);
        *x = (*x).min(value);
        writeln!(
            out,
            "{},{},{},{},{unclosed},{open},{sum},{},{wt}",
            q.axis,
            q.h,
            q.width,
            q.kids.len(),
            kids.len()
        )
        .unwrap();
    }
    println!("best_dispatch={best:?}");
    for q in first.iter().filter(|q| q.h == [256, 2][q.axis]) {
        let alternatives = q
            .kids
            .iter()
            .map(|&id| next[rows[id - 1][9]].clone())
            .collect::<Vec<_>>();
        let z = joint::minimize(&alternatives, 1000, 7000);
        let list = union(&z.picks);
        let mut f = file(&format!("{prefix}selected{}.csv", q.axis), "G_id,open");
        for &x in &list {
            writeln!(f, "{x},{}", usize::from(costs[x] == 0)).unwrap();
        }
        println!(
            "joint={} lb={} branches={} opens={:?}",
            z.n,
            z.lb,
            z.branches,
            list.iter().filter(|&&x| costs[x] == 0).collect::<Vec<_>>()
        );
        for (id, m) in q.kids.iter().zip(&z.picks) {
            println!(
                "G={id} axis={} h={} local_H={} local_G={} global={} open={}",
                m.axis,
                m.h,
                m.local[0],
                m.local[1],
                m.kids.len(),
                m.open
            );
        }
        if custom && q.axis == 0 {
            let good = q
                .kids
                .iter()
                .map(|&id| choices[id].clone())
                .collect::<Vec<_>>();
            let z = joint::minimize(&good, 1000, 7000);
            println!(
                "closed_joint={} lb={} branches={} cost={}",
                z.n,
                z.lb,
                z.branches,
                sumcost(&union(&z.picks), &costs)
            );
            let mut f = file("proof-plan.csv", "G2,axis,h,classes");
            for (id, m) in q.kids.iter().zip(&z.picks) {
                println!(
                    "G={id} axis={} h={} local_H={} local_G={} global={} open={}",
                    m.axis,
                    m.h,
                    m.local[0],
                    m.local[1],
                    m.kids.len(),
                    m.open
                );
                writeln!(f, "{id},{},{},{}", m.axis, m.h, m.kids.len()).unwrap();
            }
            let mut o = file("proof-targets.csv", "G3");
            for x in union(&z.picks) {
                writeln!(o, "{x}").unwrap();
            }
        }
        let chosen = q
            .kids
            .iter()
            .map(|&id| choices[id][0].clone())
            .collect::<Vec<_>>();
        let u = union(&chosen);
        let mut f = file(&format!("{prefix}direct{}.csv", q.axis), "G_id,open");
        for &x in &u {
            writeln!(f, "{x},{}", usize::from(costs[x] == 0)).unwrap();
        }
        println!(
            "direct_open={:?}",
            u.iter().filter(|&&x| costs[x] == 0).collect::<Vec<_>>()
        );
        println!(
            "axis={} mask={} parents={:?} d3_union={} open={} cost={}",
            q.axis,
            q.h,
            q.kids,
            u.len(),
            u.iter().filter(|&&id| costs[id] == 0).count(),
            sumcost(&u, &costs)
        );
        for (&id, x) in q.kids.iter().zip(&chosen) {
            println!(
                "g={id} axis={} h={} classes={} open={} cost={} choices={}",
                x.axis,
                x.h,
                x.kids.len(),
                x.open,
                x.cost,
                choices[id].len()
            );
        }
    }
}
