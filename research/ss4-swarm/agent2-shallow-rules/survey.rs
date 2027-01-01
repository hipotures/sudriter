include!("shallow.rs");
fn histogram(t: &Tensor) -> String {
    let mut h = [0; 11];
    for m in &t.masks()[1..] {
        h[m.rank()] += 1
    }
    pack(&h)
}
fn pack(v: &[usize]) -> String {
    v.iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",")
}
fn fmt_masks(v: &[usize]) -> String {
    v.iter()
        .map(|x| format!("{x:04x}"))
        .collect::<Vec<_>>()
        .join(",")
}
fn output(
    name: &str,
    t: &Tensor,
    orbit: &[usize],
    r: usize,
    f: &mut [BufWriter<File>],
) -> [usize; 4] {
    let masks = t.masks();
    let p = profile(t, &masks, true);
    let z = bounds(t, &masks, &p, r);
    let a = t.rotate();
    let b = a.rotate();
    writeln!(
        f[0],
        "{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        orbit.len(),
        pack(&t.dim),
        r,
        histogram(&a),
        histogram(&b),
        pack(&p.hist[..11]),
        rank(p.low[2].iter().copied()),
        rank(p.low[3].iter().copied()),
        pack(&p.raw[2..]),
        pack(&p.tight[2..]),
        pack(&z.tight[2..]),
        z.loss,
        pack(&z.caps[2..]),
        z.need,
        z.simple,
        z.upper,
        z.split,
        z.dl,
        (z.upper < z.need || z.split > 0 || z.dl > 0) as usize,
        pack(orbit)
    )
    .unwrap();
    for d in 2..=3 {
        let sets = subspaces(t.dim[2], &p.low[d]);
        for s in maximal(&sets) {
            writeln!(
                f[1],
                "{name}\t{d}\t{}\t{}\t{}",
                (s.len() + 1).ilog2(),
                active(&masks, s),
                fmt_masks(s)
            )
            .unwrap();
        }
    }
    [z.simple < z.need, z.upper < z.need, z.split > 0, z.dl > 0].map(|cut| {
        if cut {
            orbit.len()
        } else {
            0
        }
    })
}
fn main() {
    let root = Tensor::ss4();
    let file = |s| BufWriter::new(File::create(s).unwrap());
    let mut f = [file("survey.tsv"), file("low_spaces.tsv")];
    writeln!(f[0],"name\tmultiplicity\tdimensions\trank_tested\tA_0_to_10\tB_0_to_10\tC_0_to_10\tspan2\tspan3\tJ234_raw\tJ234_drop\ttight_caps234\tguaranteed_long_low\tcumulative_caps234\tneed\tupper_basic\tupper_refined\tsplit_margin\tDelsarte_margin\tcut\tsecond_directions").unwrap();
    writeln!(
        f[1],
        "name\trank\tdimension\tactive_lower_bound\tnonzero_masks_hex"
    )
    .unwrap();
    output("SS4", &root, &[0], 24, &mut f);
    for x in [2, 1] {
        let t = root.quotient(x, 0);
        let cuts = output(&format!("A{x}"), &t, &[0], 23, &mut f);
        println!("First A{x} cuts basic/refined/split/Delsarte = {cuts:?}");
        for axis in 0..2 {
            let orbs = orbits(x, axis);
            let census = all_c_counts(&t, axis);
            let mut cuts = [0; 4];
            let mut total = 0;
            let label = if axis == 0 { "A" } else { "B" };
            for orbit in &orbs {
                let y = orbit[0];
                let child = if axis == 0 {
                    t.quotient(y, 0)
                } else {
                    t.quotient(0, y)
                };
                let mut direct = [0usize; 17];
                for m in &child.masks()[1..] {
                    direct[m.rank()] += 1
                }
                for &j in orbit {
                    assert_eq!(census[j], direct)
                }
                let c = output(&format!("A{x}-{label}{y}"), &child, orbit, 22, &mut f);
                for i in 0..4 {
                    cuts[i] += c[i]
                }
                total += orbit.len();
            }
            assert_eq!(total, if axis == 0 { 511 } else { 1023 });
            println!(
                "A{x}-{label} orbits={} total={total} cuts basic/refined/split/Delsarte = {cuts:?}",
                orbs.len()
            );
        }
    }
}

// Direct contraction checks in every labelled C census without orbit
// transport. A one-dimensional quotient loses one rank precisely for
// directions in the corresponding support.
fn all_c_counts(t: &Tensor, axis: usize) -> Vec<[usize; 17]> {
    let mut counts = vec![[0usize; 17]; 1 << t.dim[axis]];
    let mut base = [0usize; 17];
    for m in &t.masks()[1..] {
        let mut support = Mat::default();
        for v in if axis == 0 { m.transpose().0 } else { m.0 } {
            support.add(v);
        }
        let d = support.rank();
        base[d] += 1;
        for i in &support.span()[1..] {
            counts[*i][d] += 1
        }
    }
    for h in &mut counts {
        for j in 0..16 {
            h[j] = base[j] - h[j] + h[j + 1]
        }
    }
    counts
}
