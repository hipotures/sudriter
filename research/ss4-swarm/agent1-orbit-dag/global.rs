use super::*;
pub(super) fn analyze(
    first: &[Cover],
    all: &[Vec<Cover>],
    rows: &[Vec<usize>],
    costs: &[usize],
    which: usize,
    prefix: &str,
) {
    let mut list = uniq(first);
    list.sort_by_key(|q| (q.kids.len(), q.axis, q.h));
    let mut sets: Vec<Cover> = vec![];
    for q in list {
        if sets
            .iter()
            .any(|e| e.kids.iter().all(|i| q.kids.binary_search(i).is_ok()))
        {
            continue;
        }
        sets.push(q);
    }
    let mut witnesses = file(
        &format!("{prefix}assignments{which}.csv"),
        "first_axis,first_mask,child_id,second_axis,second_mask,local_H,local_G,global_count",
    );
    let mut out = file(
        &format!("{prefix}global{which}.csv"),
        "axis,h,n2,lb,ub,branches,parent_ids",
    );
    println!("group={which} nondominated={}", sets.len());
    let mut cap = [7000usize; 2];
    let mut low = [7000usize; 2];
    for q in sets {
        let mut choices = vec![];
        for &g in &q.kids {
            let p = if which == 0 { g } else { rows[g - 1][9] };
            let mut v = all[p].clone();
            if prefix != "" {
                v.retain(|z| z.kids.iter().all(|&id| costs[id] != 0));
            }
            choices.push(v);
        }
        let z = joint::minimize(&choices, 500, cap[q.axis]);
        for (id, m) in q.kids.iter().zip(&z.picks) {
            writeln!(
                witnesses,
                "{},{},{id},{},{},{},{},{}",
                q.axis,
                q.h,
                m.axis,
                m.h,
                m.local[0],
                m.local[1],
                m.kids.len()
            )
            .unwrap();
        }
        cap[q.axis] = cap[q.axis].min(z.n);
        low[q.axis] = low[q.axis].min(z.lb);
        writeln!(
            out,
            "{},{},{},{},{},{},{}",
            q.axis,
            q.h,
            q.kids.len(),
            z.lb,
            if z.n == usize::MAX {
                String::from("none")
            } else {
                z.n.to_string()
            },
            z.branches,
            q.kids
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        )
        .unwrap();
    }
    println!("G_or_H={which} lower={low:?} upper={cap:?}");
}
