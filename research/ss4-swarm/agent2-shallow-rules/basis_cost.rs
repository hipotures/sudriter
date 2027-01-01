const SCALE: u64 = 1 << 20;
type Choice = [usize; 4];
fn bases(d: usize) -> Vec<[usize; 4]> {
    fn add(d: usize, i: usize, base: Mat, mut v: [usize; 4], ans: &mut Vec<[usize; 4]>) {
        if i == d {
            let mut ids = [0; 4];
            for j in 0..d {
                let b = (1..(1 << d))
                    .find(|&x| (0..d).all(|k| parity(x & v[k]) == (j == k) as usize))
                    .unwrap();
                ids[j] = (v[j] << d) | b;
            }
            ans.push(ids);
            return;
        }
        let start = if i == 0 { 1 } else { v[i - 1] + 1 };
        for x in start..(1 << d) {
            let mut next = base;
            if next.add(x) {
                v[i] = x;
                add(d, i + 1, next, v, ans)
            }
        }
    }
    let mut ans = vec![];
    add(d, 0, Mat::default(), [0; 4], &mut ans);
    ans
}
fn choices(t: &Tensor, m: Mat, d: usize, bases: &[Choice], ids: &[usize]) -> Vec<Choice> {
    let mut base = Mat::default();
    for x in m.transpose().0 {
        base.add(x);
    }
    let a = base.span();
    let mut rows = [0; MAX];
    for (i, x) in m.transpose().0.into_iter().enumerate() {
        let u = a.iter().position(|&y| y == x).unwrap();
        for j in bits(u) {
            rows[j] |= 1 << i
        }
    }
    let b: Vec<_> = (0..1 << d).map(|k| vec_image(k, &rows)).collect();
    bases
        .iter()
        .map(|v| {
            std::array::from_fn(|i| {
                if i >= d {
                    0
                } else {
                    let p = ids[(a[v[i] >> d] << t.dim[1]) | b[qmask(v[i], d)]];
                    assert_ne!(p, usize::MAX);
                    p
                }
            })
        })
        .collect()
}
struct Entries {
    choices: Vec<Vec<[usize; 4]>>,
    pids: Vec<usize>,
    nhits: usize,
}
fn entries(d: usize, t: &Tensor, p: &Profile, masks: &[Mat], bases: &[Choice]) -> Entries {
    let mut ids = vec![usize::MAX; 1 << (t.dim[0] + t.dim[1])];
    for (i, (key, _)) in p.hits.iter().enumerate() {
        ids[*key] = i;
    }
    let mut pids = vec![];
    let mut arcs = vec![usize::MAX; p.hits.len()];
    let mut opts = vec![];
    for &h in &p.low[d] {
        let mut choices = choices(t, masks[h], d, bases, &ids);
        for c in &choices {
            let mut reconstructed = Mat::default();
            for &id in &c[..d] {
                let pair = p.hits[id].0;
                for i in bits(pair >> t.dim[1]) {
                    reconstructed.0[i] ^= qmask(pair, t.dim[1]);
                }
            }
            assert_eq!(reconstructed.0, masks[h].0);
        }
        let start = pids.len();
        for c in &mut choices {
            for id in &mut c[..d] {
                if arcs[*id] == usize::MAX || arcs[*id] < start {
                    arcs[*id] = pids.len();
                    pids.push(*id)
                }
                *id = arcs[*id]
            }
        }
        assert_eq!(pids.len(), start + ((1 << d) - 1) * (1 << (d - 1)));
        opts.push(choices);
    }
    Entries {
        choices: opts,
        pids,
        nhits: p.hits.len(),
    }
}
fn evaluate(
    d: usize,
    entries: &Entries,
    price: &[u64],
    r: usize,
    goal: usize,
) -> (usize, u64, Vec<[usize; 4]>) {
    let mut charges: Vec<_> = entries
        .choices
        .iter()
        .map(|options| {
            options
                .iter()
                .map(|c| (c[..d].iter().map(|&i| price[i]).sum::<u64>(), *c))
                .min()
                .unwrap()
        })
        .collect();
    charges.sort_unstable();
    let mut left = SCALE * r as u64;
    let mut n = 0;
    for &(c, _) in &charges {
        if left >= c {
            left -= c;
            n += 1
        } else {
            break;
        }
    }
    let mut tot = 0;
    let active = charges
        .into_iter()
        .take(goal)
        .map(|(c, choice)| {
            tot += c;
            choice
        })
        .collect();
    (n, tot, active)
}
// Every price table, including an average of iterates rounded down,
// is checked as an integer dual witness. Search success is optional.
fn certified_price(
    d: usize,
    entries: &Entries,
    price: &[u64],
    r: usize,
    goal: usize,
) -> (usize, u64) {
    let mut total = vec![0; entries.nhits];
    for (&p, &v) in entries.pids.iter().zip(price.iter()) {
        total[p] += v
    }
    assert!(total.iter().all(|&x| x <= SCALE));
    let (n, w, _) = evaluate(d, entries, price, r, goal);
    (n, w)
}
fn optimize(
    d: usize,
    entries: &Entries,
    r: usize,
    goal: usize,
    rounds: usize,
) -> (usize, u64, usize) {
    let mut price = vec![SCALE; entries.pids.len()];
    let mut total = vec![0; entries.nhits];
    let mut acc = vec![0; price.len()];
    let mut best = (usize::MAX, 0, 0);
    for step in 1..=rounds {
        total.fill(0);
        for (&p, &v) in entries.pids.iter().zip(price.iter()) {
            total[p] += v
        }
        for (i, x) in price.iter_mut().enumerate() {
            *x = (*x * SCALE) / total[entries.pids[i]];
            acc[i] += *x;
        }
        if step == 1 || step % 10 == 0 || step == rounds {
            let ave: Vec<_> = acc.iter().map(|&v| v / (step as u64)).collect();
            let (n, w) = certified_price(d, entries, &ave, r, goal);
            if n < best.0 || (n == best.0 && w > best.1) {
                best = (n, w, step)
            }
            if n < goal {
                break;
            }
        }
        let (_, _, active) = evaluate(d, entries, &price, r, goal);
        for c in active {
            for &i in &c[..d] {
                price[i] += price[i] / 2 + 1
            }
        }
    }
    best
}
