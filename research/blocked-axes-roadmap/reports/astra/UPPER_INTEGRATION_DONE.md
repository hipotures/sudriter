# Sudriter Round 4C integration

**Commit** `811fa9c35cf856715097dd40d7d26c898fad8ded` on `origin/astra-upper-search`. The isolated worktree started at `411d15f`, with search code identical to `88ce7a8`. The patch applied cleanly to a separate copy of `a45595d`. Only `crates/sudriter-search` changed. The CUDA kernel, certificate code, Lean, CLI and checkpoints are unchanged.

## Results

- **Global exchange** reproduced all 47 archived alternatives entrywise. Including the seed, the five profile counts were 4, 4, 4, 12 and 24. All 256 randomized cases passed. SS4 produced no exchange. Isolated variants share one restart slot. The probe covers complete anchors up to 128 terms.
- **Block seeding** yielded 35 terms for raw 2×3×7 and 100 dense basis changes across all six axis orders. The raw input and both archived scrambles solved in 7.84–8.59 ms with zero GPU flips. Independent replay checked all 1,764 entries each. Separate rank runs returned EXACT 35 and all three cap-34 certificates verified. Discovery stops on a miss or the 25 ms budget.
- **CUDA workspace** passed 454 tests in 2m43.261s with 20 ignored, zero failures and zero warnings. All seven hardware tests in the search crate passed separately, as did 30 CPU-only tests. The CUDA release binary was rebuilt. A separate Clippy run flagged six existing warnings in unchanged files.

## Performance

| Release host measurement | Median |
|---|---:|
| Generate 47 exchanges | 5.28 µs |
| Generate, deduplicate and verify representatives | 276.5 µs |
| Exchange miss on SS4 / dense 128-term control | 0.123 / 0.230 µs |
| Compose and verify raw / dense 2×3×7 | 26.7 / 34.5 µs |
| Block miss on SS4 / random 6×21×14 | 29.2 / 50.4 µs |

RTX 4090 throughput over 12 matched pairs per seeded input, alternating order with fixed CPU placement and matching random seeds, two seconds per search.

| Million flips/s | Baseline | Updated | Change |
|---|---:|---:|---:|
| SS4 | 1,424.4 | 1,440.4 | +1.12% |
| Seeded 4×4×4 | 208.45 | 209.04 | +0.28% |

Both paired 95% intervals include zero. A smaller CLI comparison using independent seeds measured −4.1% and −2.5% respectively. Matched trials showed no aggregate loss, with too much variation to guarantee zero regression.

## Diff

```text
 crates/sudriter-search/src/cuda.rs               |  48 ++-
 crates/sudriter-search/src/cuda/escape.rs        | 399 ++++++++++++++++++++++
 crates/sudriter-search/src/seeds.rs              |  24 ++
 crates/sudriter-search/src/seeds/blocks.rs       | 401 +++++++++++++++++++++++
 crates/sudriter-search/src/seeds/blocks/split.rs | 147 +++++++++
 crates/sudriter-search/tests/upper.rs            |  33 ++
 6 files changed, 1042 insertions(+), 10 deletions(-)
```

## Workspace test

```sh
env -u VISUALIS_SPOOL SUDRITER_NV_RUSTC=/home/user/DEV/sudriter/.local/rustup/toolchains/nightly-2026-10-15-x86_64-unknown-linux-gnu/bin/rustc cargo test --workspace --features cuda
```
