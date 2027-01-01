//! Post-dispatch numerical comparison using the survey's actual inequalities.
//! A cut at cap r proves rank >= r+1. Widths start with the C flattening.
#![allow(dead_code, unused_imports)]
include!("shallow.rs");
fn main() {
    println!("tensor\tdimensions\tpacking_C\tpair_packing_C\tmixed_basic\tmixed_refined\tsplit\tdelsarte");
    let base = Tensor::ss4();
    for row in include_str!("survey.tsv").lines().skip(1) {
        let name = row.split('\t').next().unwrap();
        let mut t = base.clone();
        if name != "SS4" {
            for op in name.split('-') {
                let v = op[1..].parse().unwrap();
                t = match &op[..1] {
                    "A" => t.quotient(v, 0),
                    "B" => t.quotient(0, v),
                    _ => unreachable!(),
                };
            }
        }
        let m = t.masks();
        let p = profile(&t, &m, true);
        let d = p.hist.iter().position(|&x| x > 0).unwrap();
        let n = t.dim[2];
        assert_eq!(n, 16);
        assert!(d >= 2);
        let mut result = [n; 6];
        if d >= 3 {
            result[0] = (n..).find(|&r| (1usize << (r - n)) > r).unwrap() + d - 3;
        }
        for r in n..=25 {
            let b = bounds(&t, &m, &p, r);
            let old =
                d >= 4 && 4 * (1 + r * (r + 1) / 2) > 4 * (1usize << (r - n)) + 3 * r * p.raw[4];
            for (slot, cut) in result[1..].iter_mut().zip([
                old,
                b.simple < b.need,
                b.upper < b.need,
                b.split > 0,
                b.dl > 0,
            ]) {
                if cut {
                    *slot = r + 1;
                }
            }
        }
        println!(
            "{name}\t{}x{}x{}\t{}\t{}\t{}\t{}\t{}\t{}",
            t.dim[0],
            t.dim[1],
            t.dim[2],
            result[0],
            result[1],
            result[2],
            result[3],
            result[4],
            result[5]
        );
    }
}
