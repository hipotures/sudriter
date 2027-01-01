//! Matched root passes and single rules on deterministic binary tensors.
use std::time::{Duration, Instant};
use sudriter_cert::{encode, verify_bytes};
use sudriter_core::*;

// Linux reports process CPU in seconds and microseconds and peak RSS in KiB.
fn usage() -> (i64, i64) {
    let mut ru = std::mem::MaybeUninit::uninit();
    // SAFETY: getrusage initializes the complete record on success.
    let u = unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, ru.as_mut_ptr()), 0);
        ru.assume_init()
    };
    let us = |x: libc::timeval| x.tv_sec * 1_000_000 + x.tv_usec;
    (us(u.ru_utime) + us(u.ru_stime), u.ru_maxrss)
}

fn compare(t: &TensorF2, label: &str, r: usize, rule: Option<&dyn Rule>) {
    let mut state = NodeState::new(t.clone(), r);
    let b = Budget::new(500_000, Duration::from_millis(100));
    let before = usage();
    let start = Instant::now();
    let result = match rule {
        Some(reducer) => dispatch(reducer, &mut state, EventMask::ROOT, &b),
        None => rules::solve(&mut state, &b),
    };
    let elapsed = start.elapsed().as_nanos();
    let (cpu, peak) = usage();
    let (outcome, size, replay) = match result {
        RuleOutcome::Open => (if b.expired() { "timeout" } else { "open" }, 0, 0),
        RuleOutcome::Model(w) => {
            assert!(w.len() <= r && t.verified(&w));
            ("model", 0, 0)
        }
        RuleOutcome::Excluded(p) => {
            let frame = encode(t, r, &p).unwrap().0;
            let tick = Instant::now();
            let proof = verify_bytes(t, r, &frame).unwrap().0;
            let ns = tick.elapsed().as_nanos();
            assert_eq!(p, proof);
            (p.name(), frame.len(), ns)
        }
    };
    println!(
        "{label}\t{:?}\t{r}\t{outcome}\t{elapsed}\t{}\t{peak}\t{size}\t{replay}",
        t.dims,
        cpu - before.0
    );
}
fn main() {
    #[cfg(candidate)]
    let rule = Some(&candidate::RULE as &dyn Rule);
    #[cfg(not(candidate))]
    let rule = None;
    let run = |t: &TensorF2, name: &str, r| compare(t, name, r, rule);
    println!("case\tdims\tcap\tresult\twall_ns\tcpu_us\tprocess_peak_kib\tbytes\treplay_ns");
    for (m, k, n, r) in [
        (2, 3, 5, 19),
        (3, 3, 2, 11),
        (3, 3, 3, 17),
        (3, 3, 4, 22),
        (3, 3, 5, 28),
        (3, 4, 4, 24),
        (4, 4, 4, 32),
        (4, 5, 4, 33),
        (5, 5, 5, 52),
    ] {
        let t = generate::mm(m, k, n).unwrap();
        let name = format!("mm{m}{k}{n}");
        for cap in r..=r + 1 {
            run(&t, &name, cap);
        }
        run(&t.permute([2, 0, 1]), &format!("{name}-rotate"), r);
        run(
            &generate::dense(t.clone(), 51).unwrap().0,
            &format!("{name}-dense"),
            r,
        );
        for a in 0..3 {
            let mut q = t.clone();
            for depth in 1..=3 {
                q = q.quotient(a, 1);
                run(&q, &format!("{name}-axis{a}-d{depth}"), r - depth);
            }
        }
    }
    for (t, name, r) in [
        (generate::ss(4).unwrap(), "ss4", 26),
        (generate::us(3).unwrap(), "us3", 14),
        (generate::uu(4).unwrap(), "uu4", 17),
        (
            generate::masked_mm(
                3,
                3,
                4,
                &[true; 9],
                &[true; 12],
                &[
                    true, true, false, true, true, true, true, true, true, true, true, true,
                ],
            )
            .unwrap(),
            "masked",
            21,
        ),
    ] {
        run(&t, name, r);
    }
    let mut seed = 17u32;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    };
    for i in 0..6 {
        let mut t = TensorF2::zero([6, 7, 8]);
        for _ in 0..13 {
            t.add([next() % 63 + 1, next() % 127 + 1, next() % 255 + 1]);
        }
        run(&t, &format!("known-{i}"), 13);
        for v in &mut t.bits {
            *v = next() & 255;
        }
        run(&t, &format!("random-{i}"), 13);
        for v in &mut t.bits {
            *v &= next() & next();
        }
        run(&t, &format!("sparse-{i}"), 12);
    }
    let mut t = TensorF2::zero([8, 8, 8]);
    for i in 0..8 {
        t.add([1 << i; 3]);
    }
    run(&t, "direct", 8);
}
#[cfg(candidate)]
mod candidate;
