#![allow(dead_code)]
include!("shallow.rs");
include!("basis_cost.rs");
include!("spectrum.rs");

// Additional cuts valid for exactly w weight-two words.
// At most N2-w rank-two masks can be heavier than two.
fn extra_loss(t: &Tensor, masks: &[Mat], p: &Profile, w: usize) -> usize {
    let low: Vec<usize> = p.low[2..=3].concat();
    let groups = subspaces(t.dim[2], &low);
    let mut used = vec![false; masks.len()];
    let mut value = 0;
    for s in groups.iter().filter(|s| s.len() == 15) {
        let l = active(masks, s);
        if l < 7 {
            continue;
        }
        let twos = s.iter().filter(|&&h| masks[h].rank() == 2).count();
        let loss: usize = if l >= 9 && twos == 0 {
            5
        } else if l >= 8 && twos + w > p.hist[2] {
            3
        } else {
            1
        };
        let overlap = s
            .iter()
            .filter(|&&h| used[h] && (w < p.hist[2] || masks[h].rank() != 2))
            .count();
        if loss > overlap {
            for &h in s {
                used[h] = true
            }
            value += loss - overlap;
        }
    }
    value
}
fn main() {
    assert_eq!(
        (1..=4).map(|d| bases(d).len()).collect::<Vec<_>>(),
        [1, 3, 28, 840]
    );
    verify_spectra();
    let mut file = BufWriter::new(File::create("charges.tsv").unwrap());
    writeln!(file,"name\tmultiplicity\trank4_masks\tshort_low_caps_by_W2\tneeded_tight_words\tminimum_price\tbudget\titerations\ttight_cap\tcollision_upper\tneed\tcut").unwrap();
    let table = bases(4);
    assert_eq!(table.len(), 840);
    let mut count = 0;
    for (x, a, b) in [
        (2, 1, 0),
        (2, 2, 0),
        (2, 82, 0),
        (2, 0, 4),
        (2, 0, 128),
        (2, 0, 256),
        (1, 1, 0),
        (1, 0, 32),
    ] {
        let t = Tensor::ss4().quotient(x, 0).quotient(a, b);
        let label = if a > 0 { "A" } else { "B" };
        let name = format!("A{x}-{label}{}", a + b);
        let mult = orbits(x, (a == 0) as usize)
            .into_iter()
            .find(|orbit| orbit[0] == a + b)
            .unwrap()
            .len();
        let masks = t.masks();
        let p = profile(&t, &masks, true);
        let r = 22;
        let z = bounds(&t, &masks, &p, r);
        assert!(p.hist[1] == 0 && z.upper >= z.need);
        let mut low = vec![];
        let mut base = 0;
        for w in 0..=z.caps[2] {
            let cap = p.hist[2] + p.hist[3] - z.loss.max(extra_loss(&t, &masks, &p, w));
            low.push(cap);
            base = base.max(3 * cap + (r - 3) * w)
        }
        let goal = (z.need - base + 2) / 3;
        let data = entries(4, &t, &p, &masks, &table);
        let (cap, minimum, step) = optimize(4, &data, r, goal, 240);
        let budget = SCALE * r as u64;
        let upper = base + 3 * cap;
        let cut = upper < z.need;
        if cut {
            count += mult
        }
        let row = low
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",");
        writeln!(file,"{name}\t{mult}\t{}\t{row}\t{goal}\t{minimum}\t{budget}\t{step}\t{cap}\t{upper}\t{}\t{}",p.hist[4],z.need,cut as usize).unwrap();
        println!(
            "{name} low={row} new_tight_cap={cap} steps={step} upper={upper} need={} cut={cut}",
            z.need
        );
    }
    println!("Extra directions cut = {count} of 75");
}
