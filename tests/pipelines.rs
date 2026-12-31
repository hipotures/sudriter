//! Single-core kernel comparison with the same cells in both arms.
use std::{hint::black_box, time::Instant};
use sudriter_core::{bitops, directions, generate};
fn main() {
    let t = generate::ss(3).unwrap();
    let mut batch = vec![];
    for x in directions(6, 1) {
        let q = t.quotient(0, x);
        for y in directions(6, 1) {
            batch.push(q.quotient(1, y));
        }
    }
    for cell in &batch {
        assert_eq!(sudriter_cert::low_span(cell, 12), bitops::span(cell, 12));
    }
    for fast in [false, true, false, true] {
        let now = Instant::now();
        for _ in 0..8 {
            for q in &batch {
                black_box(if fast {
                    bitops::span(black_box(q), 12)
                } else {
                    sudriter_cert::low_span(black_box(q), 12)
                });
            }
        }
        let ns = now.elapsed().as_nanos() as f64 / (8 * batch.len()) as f64;
        println!(
            "{} {:.1} ns per cell",
            if fast { "B dispatched" } else { "A scalar" },
            ns
        );
    }
}
