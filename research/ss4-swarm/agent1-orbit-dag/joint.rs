use super::*;
// Enumerate one mandatory mask per chosen depth-two parent. Lower bound via
// charging each remaining child to just one future parent at unit cost.
#[derive(Clone, Debug)]
pub(super) struct Joint {
    pub n: usize,
    pub picks: Vec<Cover>,
    pub lb: usize,
    pub branches: usize,
}
pub(super) fn minimize(candidates: &[Vec<Cover>], limit: usize, cap: usize) -> Joint {
    let mut list = Vec::<Vec<Cover>>::new();
    for choices in candidates {
        let mut v = uniq(choices);
        v.sort_by_key(|x| (x.kids.len(), x.axis, x.h));
        let mut keep: Vec<Cover> = vec![];
        for q in v {
            if q.kids.len() > cap
                || keep
                    .iter()
                    .any(|e| e.kids.iter().all(|i| q.kids.binary_search(i).is_ok()))
            {
                continue;
            }
            keep.push(q);
        }
        if keep.is_empty() {
            return Joint {
                n: usize::MAX,
                picks: vec![],
                lb: cap + 1,
                branches: 0,
            };
        }
        list.push(keep);
    }
    let mut order = (0..list.len()).collect::<Vec<_>>();
    order.sort_by_key(|&i| (list[i].len(), std::cmp::Reverse(list[i][0].kids.len())));
    let list = order.iter().map(|&i| list[i].clone()).collect::<Vec<_>>();
    let mut pick = vec![0; list.len()];
    let mut count = vec![0usize; 7000];
    for v in &list {
        for &k in &v[0].kids {
            count[k] += 1;
        }
    }
    let mut n = count.iter().filter(|&&c| c > 0).count();
    for _ in 0..15 {
        let prev = n;
        for (i, v) in list.iter().enumerate() {
            for &k in &v[pick[i]].kids {
                count[k] -= 1;
                n -= usize::from(count[k] == 0);
            }
            let j = v
                .iter()
                .enumerate()
                .min_by_key(|(_, q)| {
                    (
                        q.kids.iter().filter(|&&x| count[x] == 0).count(),
                        q.kids.len(),
                        q.h,
                    )
                })
                .unwrap()
                .0;
            pick[i] = j;
            for &k in &v[j].kids {
                n += usize::from(count[k] == 0);
                count[k] += 1;
            }
        }
        if n == prev {
            break;
        }
    }
    let mut best = Joint {
        n,
        picks: list
            .iter()
            .enumerate()
            .map(|(i, l)| l[pick[i]].clone())
            .collect(),
        lb: 0,
        branches: 0,
    };
    count.fill(0);
    // Dual feasible costs per incidence, optimized by deterministic subgradient
    // ascent. Every upper/lower comparison below is integer exact.
    const S: i32 = 4096;
    let mut allocated = vec![vec![0i32; 7000]; list.len()];
    let mut owners = vec![vec![]; 7000];
    for (i, v) in list.iter().enumerate() {
        for q in v {
            for &x in &q.kids {
                if owners[x].last() != Some(&i) {
                    owners[x].push(i);
                }
            }
        }
    }
    for (x, ids) in owners.iter().enumerate() {
        for &i in ids {
            allocated[i][x] = S / ids.len() as i32;
        }
    }
    let mut chosen = allocated.clone();
    let mut best_dual = allocated.clone();
    let mut max_lb = 0;
    for it in 0..65 {
        let mut lb = 0usize;
        for (i, v) in list.iter().enumerate() {
            let (wt, j) = v
                .iter()
                .enumerate()
                .map(|(j, q)| {
                    (
                        q.kids
                            .iter()
                            .map(|&x| allocated[i][x] as usize)
                            .sum::<usize>(),
                        j,
                    )
                })
                .min()
                .unwrap();
            lb += wt;
            chosen[i].fill(0);
            for &x in &v[j].kids {
                chosen[i][x] = 1;
            }
        }
        if lb > max_lb {
            max_lb = lb;
            best_dual.clone_from(&allocated);
        }
        if lb.div_ceil(S as usize) >= best.n.min(cap + 1) {
            break;
        }
        let step = S / (3 + it / 3);
        for (x, ids) in owners.iter().enumerate() {
            if ids.len() < 2 {
                continue;
            }
            let used = ids.iter().filter(|&&i| chosen[i][x] != 0).count() as i32;
            let spare = ids.len() as i32 - used;
            if used == 0 || spare == 0 {
                continue;
            }
            let mut freed = 0;
            for &i in ids {
                if chosen[i][x] == 0 {
                    let val = allocated[i][x].min(step * used / ids.len() as i32);
                    allocated[i][x] -= val;
                    freed += val;
                }
            }
            for &i in ids {
                if chosen[i][x] != 0 {
                    allocated[i][x] += freed / used;
                }
            }
        }
    }
    for (x, ids) in owners.iter().enumerate() {
        assert!(ids.iter().map(|&i| best_dual[i][x]).sum::<i32>() <= S);
    }
    best.lb = max_lb.div_ceil(S as usize);
    assert!(best.lb <= best.n);
    let mut dual = vec![vec![0usize; 7000]; list.len()];
    for i in 0..list.len() {
        for x in 0..7000 {
            dual[i][x] = best_dual[i][x] as usize;
        }
    }
    fn rec(
        i: usize,
        list: &[Vec<Cover>],
        dual: &[Vec<usize>],
        count: &mut [usize],
        n: usize,
        cap: usize,
        best: &mut Joint,
        pick: &mut [usize],
        limit: usize,
    ) {
        if best.branches >= limit || n >= best.n.min(cap + 1) {
            return;
        }
        best.branches += 1;
        if i == list.len() {
            best.n = n;
            best.picks = list
                .iter()
                .enumerate()
                .map(|(j, v)| v[pick[j]].clone())
                .collect();
            return;
        }
        let mut bound = 0;
        for j in i..list.len() {
            bound += list[j]
                .iter()
                .map(|q| {
                    q.kids
                        .iter()
                        .map(|&x| if count[x] == 0 { dual[j][x] } else { 0 })
                        .sum::<usize>()
                })
                .min()
                .unwrap();
        }
        if n + bound.div_ceil(S as usize) >= best.n.min(cap + 1) {
            return;
        }
        for (j, q) in list[i].iter().enumerate() {
            pick[i] = j;
            let mut nt = n;
            for &k in &q.kids {
                nt += usize::from(count[k] == 0);
                count[k] += 1;
            }
            rec(i + 1, list, dual, count, nt, cap, best, pick, limit);
            for &k in &q.kids {
                count[k] -= 1;
            }
        }
    }
    if best.lb < best.n.min(cap + 1) {
        rec(
            0, &list, &dual, &mut count, 0, cap, &mut best, &mut pick, limit,
        );
    }
    if best.branches < limit {
        best.lb = best.n.min(cap + 1);
    }
    let old = best.picks.clone();
    for (i, &j) in order.iter().enumerate() {
        best.picks[j] = old[i].clone();
    }
    assert_eq!(best.n, union(&best.picks).len());
    best
}
