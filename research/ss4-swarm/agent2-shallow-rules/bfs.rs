#![allow(dead_code)]
include!("shallow.rs");
include!("basis_cost.rs");
include!("bfs_extra.rs");
#[derive(Copy, Clone)]
struct Product {
    mask: usize,
    a: usize,
    b: usize,
    c: usize,
}
fn products([u, v, w]: [usize; 3]) -> Vec<Product> {
    let mut list = vec![];
    for a in 1..(1 << u) {
        for b in 1..(1 << v) {
            for c in 1..(1 << w) {
                let mut mask = 0;
                for i in bits(a) {
                    for j in bits(b) {
                        mask |= c << ((i * v + j) * w)
                    }
                }
                list.push(Product { mask, a, b, c })
            }
        }
    }
    list
}
fn from_mask(dim: [usize; 3], mask: usize) -> Tensor {
    let [a, b, c] = dim;
    let mut t = Tensor {
        dim,
        slices: [Mat::default(); MAX],
    };
    for i in 0..a {
        for j in 0..b {
            for k in 0..c {
                t.slices[k].0[i] |= ((mask >> ((i * b + j) * c + k)) & 1) << j;
            }
        }
    }
    t
}
// Retain independent C slices. This is a linear projection injective on
// their original coefficient support and therefore preserves tensor rank.
fn concise(t: &Tensor, terms: &[Product]) -> (Tensor, Vec<Product>) {
    let [a, b, c] = t.dim;
    let mut indices = vec![];
    let mut span = Mat::default();
    let mut tx = t.clone();
    for k in 0..c {
        let v = (0..a).fold(0, |x, i| (x << b) | t.slices[k].0[i]);
        if span.add(v) {
            tx.slices[indices.len()] = t.slices[k];
            indices.push(k)
        }
    }
    tx.dim[2] = indices.len();
    let p = terms
        .iter()
        .map(|z| {
            let c = indices
                .iter()
                .enumerate()
                .fold(0, |x, (i, &k)| x | (((z.c >> k) & 1) << i));
            assert_ne!(c, 0);
            Product { c, ..*z }
        })
        .collect();
    (tx, p)
}
fn verify(t: &Tensor, terms: &[Product], counters: &mut [usize; 6], extra: &mut [usize; 5]) {
    let (t, terms) = concise(t, terms);
    let n = t.dim[2];
    let actual = terms.len();
    assert!(actual >= n);
    if n == 0 {
        assert_eq!(actual, 0);
        return;
    }
    let mut code = Mat::default();
    for k in 0..n {
        let bits = terms
            .iter()
            .enumerate()
            .fold(0, |x, (j, z)| x | (((z.c >> k) & 1) << j));
        assert!(code.add(bits));
    }
    let masks = t.masks();
    let p = profile(&t, &masks, true);
    let mut dist = [0; 17];
    let mut exactly = [0; 5];
    let mut words = vec![0];
    for (h, m) in masks.iter().enumerate().skip(1) {
        let w = terms
            .iter()
            .enumerate()
            .fold(0, |x, (j, z)| x | (parity(z.c & h) << j));
        let wt = w.count_ones() as usize;
        let d = m.rank();
        assert!(wt >= d && d > 0);
        if d == wt {
            exactly[d] += 1;
            for j in bits(w) {
                let z = terms[j];
                let mut modified = *m;
                for i in bits(z.a) {
                    modified.0[i] ^= z.b
                }
                assert_eq!(modified.rank() + 1, d);
            }
        }
        let mut got = Mat::default();
        for j in bits(w) {
            let z = terms[j];
            for i in bits(z.a) {
                got.0[i] ^= z.b
            }
        }
        assert_eq!(got.0, m.0);
        dist[wt] += 1;
        words.push(w);
    }
    verify_more(&t, &masks, &terms, &words, &p, exactly, extra);
    let low: Vec<usize> = p.low[1..=3].concat();
    let spaces = subspaces(n, &low);
    for k in 1..=4 {
        let forced = short_loss(&masks, &spaces, k);
        assert!(dist[k + 1..].iter().sum::<usize>() >= forced);
        counters[4] += (forced > 0) as usize;
    }
    if p.hist[1] == 0 {
        counters[2] += 1;
        if p.hist[2] == 0 {
            counters[3] += 1
        }
    }
    for r in actual..=actual.max(3) + 1 {
        let mut classes = vec![0usize; 1 << r];
        let mut errors = vec![0];
        for i in 0..r {
            errors.push(1 << i);
            for j in 0..i {
                errors.push((1 << i) | (1 << j))
            }
        }
        for e in errors {
            let leader = words.iter().map(|&w| e ^ w).min().unwrap();
            classes[leader] += 1;
        }
        let collisions = classes
            .into_iter()
            .map(|m| m * m.saturating_sub(1) / 2)
            .sum::<usize>();
        assert_eq!(
            collisions,
            r * (dist[1] + dist[2]) + 3 * (dist[3] + dist[4])
        );
        assert!(collisions >= energy(1 + r + r * (r - 1) / 2, 1 << (r - n)));
        counters[0] += 1;
        if r < 3 {
            continue;
        }
        let z = bounds(&t, &masks, &p, r);
        for d in 1..=4 {
            assert!(exactly[d] <= z.tight[d]);
            assert!(dist[1..=d].iter().sum::<usize>() <= z.caps[d]);
            counters[5] += (z.tight[d] < p.hist[d]) as usize;
        }
        assert!(z.need <= collisions && collisions <= z.upper && z.upper <= z.simple);
        assert!(z.split <= 0 && z.dl <= 0);
        counters[1] += 1;
    }
}
fn run(dim: [usize; 3], sample: usize, out: &mut BufWriter<File>) {
    let count = 1usize << (dim[0] * dim[1] * dim[2]);
    let list = products(dim);
    let mut edge = vec![usize::MAX; count];
    let mut dist = vec![u8::MAX; count];
    let mut queue = vec![0usize];
    dist[0] = 0;
    for i in 0..count {
        let x = queue[i];
        for (j, p) in list.iter().enumerate() {
            let y = x ^ p.mask;
            if dist[y] == u8::MAX {
                edge[y] = j;
                dist[y] = dist[x] + 1;
                queue.push(y)
            }
        }
    }
    assert_eq!(queue.len(), count);
    let mut max = 0;
    let mut counters = [0; 6];
    let mut extra = [0; 5];
    for id in 0..sample.min(count) {
        // Odd multiplier permutes the power-of-two state space.
        let mask = (id * 171575usize + 1729) % (count);
        let mut x = mask;
        let mut terms = vec![];
        while x != 0 {
            let p = list[edge[x]];
            terms.push(p);
            x ^= p.mask;
        }
        assert_eq!(terms.len(), dist[mask] as usize);
        max = max.max(terms.len());
        let mut t = from_mask(dim, mask);
        for _ in 0..3 {
            verify(&t, &terms, &mut counters, &mut extra);
            t = t.rotate();
            for z in &mut terms {
                (z.a, z.b, z.c) = (z.b, z.c, z.a)
            }
        }
    }
    let sample = sample.min(count);
    let [identities, tests, d2, d3, loss, nontrivial_caps] = counters;
    let [a, b, c] = dim;
    let [groups, kernel_gain, single_group, prices, punctures] = extra;
    let row=format!("{a}x{b}x{c}\t{count}\t{sample}\t{max}\t{identities}\t{tests}\t{d2}\t{d3}\t{loss}\t{nontrivial_caps}\t{groups}\t{kernel_gain}\t{single_group}\t{prices}\t{punctures}\t0");
    writeln!(out, "{row}").unwrap();
    println!("Shape {a}x{b}x{c} BFS={count} tensors_checked={sample} bounds={tests} prices={prices} punctures={punctures} false_cuts=0");
}
fn main() {
    let mut file = BufWriter::new(File::create("bfs.tsv").unwrap());
    writeln!(file,"shape\texact_BFS\ttensors_checked\tmax_rank_checked\tidentity_checks\tbound_checks\tmin_d_ge2_axes\tmin_d_ge3_axes\tpositive_subspace_losses\tnontrivial_tight_caps\tsupport_groups\tkernel_improvements\tgroup_capacity_one\tprice_checks\tpunctures\tfalse_cuts").unwrap();
    for dim in [
        [2, 2, 2],
        [2, 2, 3],
        [2, 3, 2],
        [3, 2, 2],
        [3, 3, 2],
        [3, 2, 3],
        [2, 3, 3],
    ] {
        run(dim, 4096, &mut file);
    }
}
