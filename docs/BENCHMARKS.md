# Performance and correctness gates

## Measurement protocol

The recorded release is 1a42dc3, built on 2026-12-31 with rustc 1.99.1 on a Ryzen 9 7950X3D. The release build uses thin LTO, one codegen unit, runtime ISA dispatch and the system scheduler. A compute budget of 16 splits into 12 reduction workers and 4 constructive workers at the boundary. Verification uses a separate pool of 16. The scorecard command in the [README](../README.md) reproduces the inputs and checks. All computations, including test oracles and generators, run in Rust. Lean checks the mathematical lemmas.

The command records a wall-clock search interval, encoding, in-process checking and a broader application wall interval separately. The broader interval starts after argument handling and pool creation and ends at the report, before final telemetry and stdout. It includes atomic certificate publication. Construction times vary with worker scheduling. Checking a model includes an independent entry loop and, when inverse maps are present, the inverse-coordinate check. Negative check time includes decoding the compressed proof and semantic validation. Every boundary is also checked with two fresh processes, the CLI and the smaller solver-independent checker. Raw and compressed sizes are decimal kilobytes.

[Release decisions and formal inventory](Sudriter-v1.md) contains the detailed scorecard. No test supplies a seed decomposition. The tensor bits and caps suffice for the negative path.

## Alternating paired experiments

The bench subcommand disables the walker to hold proof resources constant. Each basis used A B A B A B A B on identical input bits, cap 14, per-leaf limit 500000 and worker pools. Each row is the arithmetic mean of four observations. Total is the sum of the three timed stages before rounding. Compression includes the transport digest. The panels below refer to the CPU reduction pipeline, so its search times differ from a full solve with concurrent construction.

* A uses a scalar span scan, coordinate-first grid, fresh product tables, individual partition opcodes and a full grid.
* B uses a runtime-selected span scan, low-rank masks crossing on a nonzero contraction, node-local table reuse, interval opcodes and a sparse proof.

| Basis | Arm | Search ms | Encode ms | Verify ms | Total ms | Compressed bytes |
|---|---|---:|---:|---:|---:|---:|
| Canonical | A | 11.130 | 10.881 | 10.649 | 32.659 | 936870 |
| Canonical | B | 12.302 | 0.985 | 3.413 | 16.701 | 92396 |
| Dense | A | 13.205 | 13.800 | 12.422 | 39.427 | 1202579 |
| Dense | B | 9.050 | 1.033 | 3.217 | 13.300 | 94534 |

B reduced total measured time by factors of 1.96 and 2.96, respectively. Canonical search alone was 10.5% slower in this sample. Its extra proof preparation paid for itself in encoding and validation. Dense search benefited from avoiding a costly coordinate choice. The canonical model in rank mode first reached 15 at 1.432 ms. The two-second warmup was deliberately allowed to run to expiry.

The scalar reference and SIMD kernel also ran in isolation over the same 1024 projected cells, with an equality check before timing. Each measurement used eight passes on one thread.

| Pass | A scalar ns/cell | B dispatched ns/cell |
|---|---:|---:|
| First | 3668.7 | 353.7 |
| Second | 3621.8 | 351.8 |

The ratio of mean times was 10.33. This is specific to the low-rank scan. The full pipeline spends most of its arithmetic budget in label partitions.

## Profiling and scope

Linux perf event access was restricted on this host. No machine settings were changed. Per-rule monotonic timers, branch counts and stage wall clocks were used. The timers are inclusive and parallel, so summing them does not yield process wall time. The canonical cap-14 run spent 91.697 accumulated worker milliseconds in Labels2A and 9.236 in the sorted weight test. Each ran 808 times. Both consumers originally built product tables. Sharing the table for an unchanged node avoids that repeat work. A private scratch table is released back to its worker at node destruction. An earlier two-pair profile before commit b170d9b recorded 14.39 and 14.39 ms in the optimized search arm. After table reuse, stack storage for affine hits and checker row prepacking it recorded 12.20 and 12.41 ms. Those intermediate numbers are directional and are separate from the final alternating test.

Packing 32 low-rank checks into AVX-512BW lanes helps discard easy branches. The final checker uses an independent scalar low-rank scan with prepacked rows. Other hot paths use trailing-zero pivots, bit masks, compact hash slots and stack rollback. AVX2 and AVX-512 XOR, BMI2 extraction and topology helpers have direct parity or smoke tests. Their availability alone implies no claimed speedup. The complete host-tuned build produced a byte-identical canonical proof, accepted by the portable checker.

The old free-run wall measurements were approximately 2.21 s for cap 15 and 7.24 s for cap 14. Those runs serialized a quotient attempt, a walk and a grid. The new engine starts the CPU portfolio concurrently and reaches the mixed grid early. The scheduling, proof format and scope of verification changed, so the historical wall times are context only. For the new release the broad wall measurements were 2.437 and 20.946 ms for the canonical decisions, 3.146 and 19.114 ms in the dense basis and 2021.821 ms for rank with two seconds of warmup.

## Quotient frontier and CUDA acceptance checks

The timings above predate the recursive frontier. No runtime measurements for the new scheduler, CUDA walker or lift kernel are reported here.

The opt-in CUDA tests record verified descent, activity windows, rule counters and a five-second timeout followed by a five-second continuation. They require a configured CUDA build and an idle device. The symmetric descent check requires an RTX 4090. The overlap calculation intersects CPU task intervals with host launch-to-synchronization intervals. It includes driver overhead. The resume check uses the ordinary end-of-run checkpoint path.

The replay test builds a two-level branched refutation that reuses closed quotients. Separate CLI processes check the original certificate and two altered certificates with valid transport digests.

The single-thread lift benchmark alternates scalar and runtime-selected kernels in A B A B order. Both arms process the same 4,096 fiber choices per edge for eight passes on the SS(4) and MM(3,3,3) fixtures. A separate binary-order enumeration checks each residual minimum outside the timed interval. Output includes the selected instruction set, elapsed nanoseconds and nanoseconds per choice.

```sh
cargo test --release --locked -p sudriter-cli --features cuda --test frontier -- --ignored --nocapture --test-threads=1
cargo test --locked -p sudriter-cli --test replay
cargo bench --locked -p sudriter-cli --features frontier-bench --bench frontier_abab
```

## Reproduction and optional profile-guided builds

Use the release scorecard to create one directory of raw timings. The two files ending in -abab.json preserve all four pairs per basis. The kernels can be rerun with the pipelines benchmark. The portable and native builds use separate target directories.

The workspace also provides the instrument profile for optional PGO. Use a matching LLVM profdata merger for rustc, a fresh directory and representative independent tensors. For example, with the appropriate LLVM tools on PATH and a configured local spool, the following commands instrument the target crates and build a separate tuned binary. Training data is workload-specific. This release's numbers do not use PGO. The installed merger was LLVM 21 while rustc used LLVM 23.

```sh
export VISUALIS_SPOOL="$PWD/runs/spool"
host=$(rustc -vV | sed -n 's/^host: //p')
RUSTFLAGS="-Cprofile-generate=$PWD/target/pgo/records -Ctarget-cpu=native" cargo build --locked --profile instrument --target "$host" --bin sudriter
target/"$host"/instrument/sudriter bench tests/dense.json --cap 14 --rounds 2
llvm-profdata merge -o target/pgo/training.profdata target/pgo/records
RUSTFLAGS="-Cprofile-use=$PWD/target/pgo/training.profdata -Ctarget-cpu=native" cargo build --locked --release --target "$host" --bin sudriter
```

## Parallel frontier and lock profile

The Linux sampler in `tests/scaling.rs` records process CPU ticks and
timestamped `ps -L` snapshots. Build it with
`rustc --edition 2024 -O tests/scaling.rs -o target/sample`. For each
arm use a fresh state directory, a distinct output prefix and the same
input. Both arms use the release CUDA build with the GPU disabled.

```sh
export VISUALIS_SPOOL="$(visualis spool)"
target/release/sudriter generate ss 4 --out /tmp/ss4-input.json
SUDRITER_STATE_DIR="$PWD/runs/scale-A1" target/sample runs/scale-A1 20 \
  target/release/sudriter solve /tmp/ss4-input.json --cap 24 \
  --gpu off --threads 16 --pin physical --frontier-mib 1024 \
  --session "Frontier scaling" --experiment "A1 · CPU baseline"
```

The baseline was d621e58. Each measurement used twelve proof workers
and four walkers. The sampler reports all threads including management
threads. For the proof column below, use snapshots with elapsed time
below 20 seconds and count only the proof pool. In these recordings
the pool followed the main thread and, on A, sixteen parked verifier
threads. The WCHAN fraction measures observations, not time in a syscall.
Rates use the 20-second search budget. The input and placement were fixed,
while scheduling and walk randomness varied.

| Arm | CPU cores | All futex observations | Proof futex observations | Expansions/s | Refutations/s |
|---|---:|---:|---:|---:|---:|
| A3 | 13.517 | 3014/4865 | 382/1668 | 3992.75 | 1850.45 |
| B3 | 15.953 | 403/2584 | 0/1632 | 3435.55 | 2188.75 |
| A4 | 13.682 | 2973/4830 | 355/1656 | 4318.10 | 2012.30 |
| B4 | 15.955 | 406/2584 | 1/1632 | 3461.20 | 2180.20 |

In a separate three-second baseline trace with 15 total workers,
`strace -fk -e trace=futex` and symbolized stacks identified 110 mutex
waits at `SyncWaker::notify`, 55 at `SyncWaker::register` and 154 at
Rayon's `wake_specific_thread`. The completion queue now returns
batches without the channel waker. The proof pool still uses Rayon for
stealing. B averaged 13.10% more refutations and 17.02% fewer expansions
per second in these two pairs. The baseline did not reproduce a sustained
drop to 1.5 cores.
