//! cargo bench -p sudriter-cli --features frontier-bench --bench frontier_abab
//! Measure one CPU thread on a fixed set of real quotient edges. Both arms
//! search identical fibers, including the same quotient validation overhead.
use std::{
    hint::black_box,
    time::{Duration, Instant},
};
use sudriter_core::{
    Budget, TensorF2, Term,
    frontier::testing::{Chunk, lift_chunk},
    generate, ones, rank,
};

const WIDTH: usize = 12;
const CHOICES: usize = 1 << WIDTH;
const PASSES: usize = 8;

struct Edge<'a> {
    parent: &'a TensorF2,
    axis: usize,
    pivot: u32,
    witness: Vec<Term>,
    minimum: usize,
}

impl Edge<'_> {
    fn search(&self, budget: &Budget) -> Chunk {
        lift_chunk(
            self.parent,
            self.axis,
            self.pivot,
            &self.witness,
            self.witness.len() + 1,
            0,
            budget,
        )
    }

    fn validate(&self, result: Chunk) {
        assert_eq!(result.next, Some(CHOICES as u64));
        assert!(result.model.is_none());
        assert_eq!(result.residual, self.minimum);
    }
}

fn edges(t: &TensorF2) -> Vec<Edge<'_>> {
    let mut cases = Vec::new();
    for axis in 0..2 {
        for bit in 0..t.dims[axis] {
            let pivot = 1 << bit;
            let witness = t.quotient(axis, pivot).terms();
            assert!(witness.len() > WIDTH && witness.len() <= 64);
            // The first 2^WIDTH Gray words permute the first 2^WIDTH
            // integers. Rebuild each kernel slice directly in binary order.
            let base = t.contraction(axis, pivot);
            let minimum = (0..CHOICES as u32)
                .map(|mask| {
                    let mut rows = base.clone();
                    for i in ones(mask) {
                        for row in ones(witness[i][1 - axis]) {
                            rows[row] ^= witness[i][2];
                        }
                    }
                    rank(rows)
                })
                .min()
                .unwrap();
            assert!(
                minimum > 1,
                "an early hit would shorten the measured prefix"
            );
            cases.push(Edge {
                parent: t,
                axis,
                pivot,
                witness,
                minimum,
            });
        }
    }
    cases
}

fn budget(optimized: bool) -> Budget {
    let mut b = Budget::new(CHOICES, Duration::from_secs(60));
    b.optimized = optimized;
    b
}

fn main() {
    // Cargo also invokes harness-free targets from test --all-targets.
    if !std::env::args_os().any(|a| a == "--bench") {
        return;
    }
    let ss = generate::ss(4).unwrap();
    let mm = generate::mm(3, 3, 3).unwrap();
    let mut work = edges(&ss);
    work.extend(edges(&mm));
    for optimized in [false, true] {
        let b = budget(optimized);
        for edge in &work {
            edge.validate(edge.search(&b));
        }
    }
    #[cfg(target_arch = "x86_64")]
    let simd = if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") {
        "AVX512BW"
    } else if is_x86_feature_detected!("avx2") {
        "AVX2"
    } else {
        "scalar"
    };
    #[cfg(not(target_arch = "x86_64"))]
    let simd = "scalar";

    let choices = work.len() * CHOICES * PASSES;
    println!("arm\tbackend\tedges\tpasses\tchoices\telapsed_ns\tns_per_choice");
    for (arm, optimized) in [("A1", false), ("B1", true), ("A2", false), ("B2", true)] {
        let b = budget(optimized);
        let mut results = Vec::with_capacity(work.len() * PASSES);
        let start = Instant::now();
        for _ in 0..PASSES {
            for edge in &work {
                results.push(black_box(edge).search(&b));
            }
        }
        let elapsed = start.elapsed().as_nanos();
        for (edge, result) in work.iter().cycle().zip(results) {
            edge.validate(result);
        }
        println!(
            "{arm}\t{}\t{}\t{PASSES}\t{choices}\t{elapsed}\t{:.3}",
            if optimized { simd } else { "scalar" },
            work.len(),
            elapsed as f64 / choices as f64
        );
    }
}
