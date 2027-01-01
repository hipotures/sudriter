// Test the projection and incidence argument at every available
// contraction rank, including small shapes where rank four cannot occur.
fn verify_projection(
    masks: &[Mat],
    parts: &[Product],
    n: usize,
    d: usize,
    words: &[usize],
    counts: &mut [usize; 5],
) {
    if masks.iter().skip(1).all(|m| m.rank() != d) {
        return;
    }
    let r = parts.len();
    let delta = masks.iter().skip(1).map(|m| m.rank()).min().unwrap();
    let mut responsible = vec![0usize; masks.len()];
    for side in 0..2 {
        let oriented: Vec<_> = masks
            .iter()
            .map(|m| if side == 0 { m.transpose() } else { *m })
            .collect();
        let col: Vec<_> = parts
            .iter()
            .map(|z| if side == 0 { z.a } else { z.b })
            .collect();
        let mut groups = std::collections::BTreeMap::new();
        for (h, m) in oriented.iter().enumerate().skip(1) {
            if m.rank() != d {
                continue;
            }
            let mut u = Mat::default();
            for x in m.0 {
                u.add(x);
            }
            let mut key = u.span();
            key.sort_unstable();
            groups.entry(key).or_insert((u, Vec::new())).1.push(h);
        }
        let mut multiple = [0usize; 16];
        let mut assigned = 0;
        for (key, (u, group)) in groups {
            let mut kernel = vec![];
            let mut least = usize::MAX;
            let project = |mut v: usize| {
                for j in 0..MAX {
                    if v >> j & 1 != 0 {
                        v ^= u.0[j]
                    }
                }
                v
            };
            for (h, m) in oriented.iter().enumerate().skip(1) {
                let dp = Mat(m.0.map(project)).rank();
                if dp == 0 {
                    kernel.push(h)
                } else {
                    least = least.min(dp)
                }
            }
            let k = (kernel.len() + 1).ilog2() as usize;
            let mut lower = n - k;
            if lower > 0 {
                if least >= 2 {
                    lower += 1
                }
                if least >= 3 {
                    while 1 + lower > 1 << (lower - (n - k)) {
                        lower += 1
                    }
                }
            }
            let mut needed = vec![usize::MAX; k + 1];
            needed[0] = 0;
            for set in subspaces(n, &kernel) {
                let size = (set.len() + 1).ilog2() as usize;
                let b = rank(set.iter().flat_map(|&h| oriented[h].transpose().0));
                needed[size] = needed[size].min(b);
            }
            assert!(r >= lower);
            let cap = (0..=r - lower)
                .filter(|&inside| {
                    let sub = k.saturating_sub(r - lower - inside);
                    inside >= needed[sub]
                })
                .max()
                .unwrap();
            let actual = col.iter().filter(|x| key.contains(x)).count();
            assert!(actual <= cap);
            counts[0] += 1;
            counts[1] += (cap < r - lower) as usize;
            let mut overlap = 0;
            for (i, &h) in group.iter().enumerate() {
                for &h2 in &group[..i] {
                    let sum = rank(
                        oriented[h]
                            .transpose()
                            .0
                            .into_iter()
                            .chain(oriented[h2].transpose().0),
                    );
                    overlap = overlap.max(2 * d - sum);
                }
            }
            let mut short = 0;
            let mut tight = 0;
            for &h in &group {
                let wt = words[h].count_ones() as usize;
                if wt <= d + 1 && bits(words[h]).all(|i| key.contains(&col[i])) {
                    responsible[h] += 1;
                    short += 1;
                    tight += (wt == d) as usize;
                }
            }
            if group.len() == 1 || (cap < 2 * d - overlap && 2 * cap < 2 * d + 1 + delta) {
                assert!(short <= 1);
                assigned += tight;
                for &v in &key[1..] {
                    multiple[v] += 1;
                }
                counts[2] += (group.len() > 1) as usize;
            }
        }
        assert!(d * assigned <= r * multiple.into_iter().max().unwrap());
    }
    for (h, m) in masks.iter().enumerate().skip(1) {
        if m.rank() != d {
            continue;
        }
        let wt = words[h].count_ones() as usize;
        assert!(wt != d || responsible[h] == 2);
        assert!(wt != d + 1 || responsible[h] >= 1);
    }
}
fn verify_more(
    t: &Tensor,
    masks: &[Mat],
    parts: &[Product],
    words: &[usize],
    p: &Profile,
    tight: [usize; 5],
    counts: &mut [usize; 5],
) {
    let n = t.dim[2];
    let r = parts.len();
    for d in 1..=3 {
        if p.low[d].is_empty() {
            continue;
        }
        verify_projection(masks, parts, n, d, words, counts);
        let table = bases(d);
        let data = entries(d, t, p, masks, &table);
        let (cap, _, _) = optimize(d, &data, r, p.low[d].len(), 3);
        assert!(tight[d] <= cap);
        counts[3] += 1;
    }
    if p.hist[1] > 0 {
        return;
    }
    let mut all = 0;
    for i in 0..r {
        let mut dist = [0; 17];
        for &w in &words[1..] {
            dist[w.count_ones() as usize - ((w >> i) & 1)] += 1
        }
        assert_eq!(dist[0], 0);
        let e = 1 + (r - 1) + (r - 1) * (r - 2) / 2;
        let collisions = (r - 1) * (dist[1] + dist[2]) + 3 * (dist[3] + dist[4]);
        assert!(energy(e, 1 << (r - 1 - n)) <= collisions);
        all += collisions;
        counts[4] += 1;
    }
    let mut expected = 0;
    for w in &words[1..] {
        let d = w.count_ones() as usize;
        let price = |x: usize| match x {
            1 | 2 => r - 1,
            3 | 4 => 3,
            _ => 0,
        };
        expected += d * price(d - 1) + (r - d) * price(d);
    }
    assert_eq!(all, expected);
}
