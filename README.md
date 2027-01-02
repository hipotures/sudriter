# Sudriter

Subspace-Driven Tensor Reduction is a zero-seed-capable decision and rank engine for three-way tensors over the binary field. It takes raw coefficients and a rank cap. Rectangular multiplication, structured multiplication and unrelated inputs use exactly the same decision path.

A verified decomposition establishes an upper bound. An accepted binary refutation of cap r establishes a lower bound of r + 1. The engine reports EXACT only when these bounds meet. A search timeout or an unsupported reduction leaves the problem UNKNOWN. This is a bounded solver.

## Build and run

Use Rust 1.90 or later with Cargo, a C toolchain for the zstd dependency, and Linux for the supervision tests. The default release build is portable across baseline machines of its target architecture. The verifier can be built separately with `cargo build --release --locked -p sudriter-cert`.

```sh
cargo build --release --workspace --locked
mkdir -p runs/demo
export VISUALIS_SPOOL="$PWD/runs/demo/spool"
export SUDRITER_REV="$(git rev-parse --short HEAD)"
bin=target/release/sudriter
"$bin" generate mm 2 3 3 --out runs/demo/input.json
"$bin" solve runs/demo/input.json --field f2 --cap 15 --gpu off --witness runs/demo/model.json
"$bin" solve runs/demo/input.json --cap 14 --threads 16 --cert runs/demo/bound.sdt.zst
"$bin" verify runs/demo/input.json --cap 14 --cert runs/demo/bound.sdt.zst
target/release/sdt-check runs/demo/input.json 14 runs/demo/bound.sdt.zst
"$bin" rank tests/canonical.json --warmup-secs 2 --threads 16 --cert runs/demo/rank.sdt.zst
```

A generator refuses to replace an input. Use a fresh directory for a new example. Proof and model destinations are atomically replaced on success. Use a separate proof filename for each problem. The default proof destination is `boundary.sdt.zst`. An earlier file at that path is not a verdict for another run.

* `solve` starts the boundary race immediately by default. Both `solve` and `rank` accept `--seed PATH` for JSON triples or an ATS F2 text scheme with a `# field=F2` header and zero-based indexed hexadecimal triples. All terms must reproduce the input in its current basis. Use `--warmup-secs 0` to target one term below a known upper bound immediately with `rank`. Proofs are independent of the starting decomposition.
* `rank` defaults to 60 seconds of constructive warmup, with optional `--plateau-secs N`. It then races at the current upper bound minus one. Its JSON `cap` is the last decision threshold and `rank` is the verified optimum on EXACT.
* `--time-limit` bounds the search in seconds, including warmup. Cancellation is cooperative. Encoding, checking and atomic publication can add time after a proof wins. `--nodes` bounds individual finite searches. `--threads` controls the compute budget. The leaf SAT adapter is disabled.
* `--frontier-mib N` limits the retained quotient graph, proof recipes and pending lifts for `rank` and `solve` (default 1024 MiB, minimum 1). Under memory pressure the scheduler favors deeper work and reclaims unused branches in RAM. If the remaining live graph fills the budget, work can still be unresolved. Worker scratch space and other process allocations are separate.
* `--pin physical` prefers one thread per physical core. `--pin cache` prefers the largest last-level cache group. Both respect the Linux cpuset. `cargo native --locked` builds the entire workspace with host-specific instructions under `target/native/release`.
* `bench INPUT --cap N --rounds 2` requires a refutable target. It reports separate search, emission and verification timings for alternating pipeline variants.

## Reusable tensor analysis

Pass `--analysis-secs 60` to `solve` or `rank` to build the map in memory
before the search clock starts and refresh the profile every minute.
New runs without analysis options skip this work. For a precomputed map,
use `--analysis FILE` with an optional interval (default 60 seconds).

```sh
bin=target/release/sudriter
"$bin" generate ss 4 --out ss4.json
"$bin" solve ss4.json --cap 27 --analysis-secs 60 --cert ss4-cap27.sdt.zst
# Continue an unfinished search with its saved interval.
"$bin" solve ss4.json --cap 27 --resume --cert ss4-cap27.sdt.zst
# Optional standalone analysis and reuse
"$bin" analyze ss4.json --out ss4.analysis.json
"$bin" rank ss4.json --analysis ss4.analysis.json --cert ss4-rank.sdt.zst
```

When analysis is enabled, saving a checkpoint (including a graceful stop)
or finishing a search writes a new `.sudriter/analysis/<experiment-id>.json`
under the configured state directory. The CLI prints the path and includes it
in `analysis.file`. This export combines the reusable map with the last
profile in `snapshot.analysis.profile` and the verified decomposition it
describes in `snapshot.model`. A CUDA sample can differ from the checkpoint
model of equal length. The checksum covers the static map. Loading the
export via `--analysis FILE` ignores the snapshot. An export failure is
reported separately and does not prevent saving the search state.

The checkpoint or completed result also records the summary directly in
`analysis`. On resume, Sudriter inherits the interval and rebuilds the map
from the tensor, so the export may be moved or deleted. Supply
`--analysis-secs N` to enable analysis on an older checkpoint or change
the interval, `--analysis FILE` to load a map, or `--no-analysis` to disable it.

`analyze` (aliases `analyse` and `research`) writes only the deterministic map
to stdout. `--out` creates a new file atomically and refuses to replace an
existing file.

The version 1 map contains the dimensions, flattening ranks, coefficient
fingerprint, three `axes` in A/B/C order and a verified decomposition in
`seed`. Use an arbitrary-precision reader for masks up to 128 bits.
For each axis the remaining two axes in input order index matrix rows and
columns. The contraction at mask h sums the slices selected by the bits of h
over F2.

* `contractions` contains [mask, rank] pairs. `rank_counts[r]` counts
  sampled masks of rank r. Axes of dimension at most 16 cover every nonzero
  mask. Larger axes cover unit masks and all two-bit masks and set
  `exhaustive` to false. `minimum_basis` minimizes the sum of ranks among
  bases drawn from the listed masks.
* `column_spaces` and `row_spaces` group contractions of the smallest
  positive observed rank by identical support. Each group gives a reduced
  support basis, its masks, their span basis and whether including zero
  yields the full span. Each side lists up to 128 largest groups.
  `total` counts all groups in the first `supports_scanned` eligible
  masks (up to 4096). SS4 covers all 67,581 directions and all 226
  minimum-rank output contractions.
* For example, inspect the output spectrum and the sizes of the families
  sharing a column space with
  `jq '.axes[2] | {rank_counts, sizes: [.column_spaces.groups[].masks | length]}' ss4.analysis.json`.

Loading checks the version, tensor identity, map checksum, mask
ranges and the seed against the original coefficients. The map seed competes
with the coordinate decomposition, any explicit seed and the restored model.
A shorter seed in rank mode changes the target and resets the old proof
frontier. A fixed solve cap keeps its frontier. With `--no-flips` only the
verified seed is used. Contraction scores never certify a bound.

During constructive search, about one third of eligible CPU residual choices,
CUDA local windows and SAT-LNS proposals try the map. The selector samples
eight directions, favors a large excess of active terms over contraction
rank and can prioritize terms shared by two masks in the same family.
The map stores fixed properties of the input tensor. Each guided selection
recounts active terms in the current decomposition for the sampled masks.
A quotient or residual has its own tensor and never inherits the parent ranks.
Other choices retain the usual exploration. The Visualis **Tensor map usage**
table and final JSON `analysis` object report the map seed length and local
selection counts. SAT proposals are counted before size and duplicate checks.
These counts measure use. A speedup or a better decomposition is not guaranteed.

### Reading the Visualis chart

With analysis enabled, **Tensor analysis** samples the latest verified
decomposition at the best length on startup, every 60 seconds and at the end.
Set `--analysis-secs N` to change this interval independently of the ordinary
heartbeat. Zero keeps just the initial and final samples. The timer for
**Seconds at best length this run** restarts on resume and on each shortening.
CUDA can supply different verified decompositions of the same length.

Click any legend entry to show or hide its line. For each mask the excess is
the number of active terms minus the matrix rank recorded in the map.
The eight lines count masks with zero, one or two extra terms, zero excess
on each of A, B and C, and zero or one extra term among masks of the lowest
positive rank on their axis. SS4 covers all 67,581 masks, including 256
of minimum rank. For large inputs the profile takes up to
`floor(2^22 / max(1, sample_terms))` positive-rank masks per axis, lowest
rank first. The final JSON exposes the counts and sample sizes under
`analysis.profile`. Counts can rise or fall and give no completion percentage
or time estimate.

For SS4 the contraction ranks are fixed. A nonzero factor on an axis of
dimension d activates exactly 2^(d-1) masks, by pairing each mask with one
whose dot product differs by one. Thus removing one term from the verified
length reduces total excess by 512 + 512 + 32,768 = 33,792 across all three
axes. A fixed-length rewrite redistributes excess. The number of masks
in any individual bucket can increase or decrease in either case.

### Search dynamics

The four charts in **Search dynamics** refresh with the tensor profile.
Counters start fresh on each invocation, including a resume. The last
profile is also in the exported snapshot and checkpoint.

Visualis requires identical dataset declarations throughout a continuation.
New histories use the original 13 fields in `analysis_profile` and a separate
`analysis_motion` dataset with the same clock. A history that started with
the 30-field combined profile keeps that layout. The JSON export includes
all fields in both cases.

If an operator has republished a rejected segment under a new Visualis ID,
the optional state file `visualis/<checkpoint-id>` can hold that ID as plain
text. Sudriter checks the session, work ID and predecessor link before using
it for the dashboard. Use the original checkpoint ID for `--resume`.

* **Verified decompositions this run** counts the initial model, shortenings
  and verified CUDA samples at the best length. The 128-bit fingerprints
  ignore term order and preserve multiplicity. Symmetry-related models may
  count separately. After 262,144 distinct fingerprints, an unseen model
  makes the distinct count and novelty rates unavailable to bound memory.
* **New and repeated verified models** reports discoveries per minute and
  the percentage of observations already seen, both over the last interval.
  Samples can include the saved best of a walk and come from different
  walks. A high percentage alone cannot establish a cycle.
* **Masks with changed active counts** compares each mask with the first
  and previous profiles. It can detect changes even if the bucket totals
  stay constant. Only masks present in both profiles enter the comparison.
* **Returns within the same CUDA walk** compares the current terms after
  each full or local CUDA batch, including paired launches. It samples 32
  fixed warps from the first cohort across the four policies of the narrow
  CUDA backend. Each warp has its own eight-endpoint history, cleared on
  population replacement. The comparison ignores term order. An immediate
  repeat counts as **Same endpoint**. A change back to a recent endpoint
  counts as a return. A-B-A and A-B-A-B-A are nested subsets of returns.
  Each percentage uses all comparisons during the interval. With no
  comparisons the percentages are null. The exported `walk_*` counts are
  cumulative for the run.

These observations do not alter move selection or proof rules. Endpoint
sampling incurs an extra device read per tracked batch. It misses moves
inside the batch, including some returns. A walk can intentionally reload
its best model after a stall. A repeated decomposition alone does not
establish a repeated random state or an endless loop.

## Sessions and continuation

Set `VISUALIS_SPOOL` once per shell to publish to the local Visualis source.
Both naming options are optional. A new session title creates a session on
first use. Reuse its title or ID to assign another experiment to it. When a
title matches multiple local sessions, select one of the IDs in the error.
`--experiment` (alias `--name`) labels the experiment and its group.

```sh
export VISUALIS_SPOOL="$(visualis spool)"
sudriter generate mm 6 2 2 --out mm622.json
sudriter rank mm622.json --session Products --experiment MM622
# After a timeout, add 120 seconds to the same experiment history.
sudriter rank mm622.json --resume
```

The default search budget is 120 seconds per invocation, including warmup.
Use `--time-limit 600` for ten minutes. An unfinished `rank` or `solve`
saves its checked decomposition, bounds and available proof frontier in
`.sudriter/` on timeout or a graceful stop such as Ctrl+C. A hard kill
cannot publish a final checkpoint. Run from the same directory or set
`SUDRITER_STATE_DIR` to a shared local directory. Keep the same Visualis
spool available.

On resume the solver checks active covers against verified quotient models
and tensor symmetries. Collection keeps the live graph and every premise
needed to reconstruct its proofs. Detached models and refutations share
a limited cache. When a full graph has exhausted its CPU work, even this
cache can be evicted to make room. Collection does no checkpoint I/O.

The solver pauses a strategy after three consecutive pressure passes
without progress in retained evidence or root counters. This includes
exhausted CPU sweeps with no obsolete edges when the constructive engine
is off. The result is `UNKNOWN` with `rule=ReclaimStalled`. The checkpoint
keeps this status. A larger `--frontier-mib` or new evidence can clear it.

Each checkpoint has a JSON manifest. New or changed frontier blocks go
into one compressed `.sdb` file per segment. Unchanged blocks can refer to
older packs. **Keep the packs together with the manifests** when moving or
backing up the state directory. Deleting an older pack can break a later
resume. The CLI reports new manifest and pack bytes in
`checkpoint_bytes_written`. The two small latest-ID pointers are separate.

Version 5 groups compact proof steps into compressed pages. Workers discard
regenerable traces as soon as a proof is accepted. A proof is reconstructed
and checked against its fingerprint when needed. New pages stay in memory
until checkpointing. Saved pages and most unchanged leaves can be reused
even when collection changes the node IDs. Restore checks all referenced
blocks. Each cold page needed later is read at most once per loaded graph.

The loader accepts versions 1 to 4. Use the original frontier limit or
higher for the first resume. Validation checks the old budget before
applying savings. Migration can write a new base once. Subsequent resumes
can use a smaller limit if the saved graph fits. Use the updated binary
for version 5 snapshots.

* `--resume` selects the latest matching local checkpoint. An explicit
  `--resume ID` selects the checkpoint printed by a previous run. For example,
  `sudriter solve mm622.json --cap 20 --resume ID --time-limit 600` requires a
  previous `solve` on that input with the same cap.
* A continuation inherits the session and experiment group. It checks the
  bounds, graph structure and storage checksums before the search clock
  starts. Saved decisions stay compact until needed. Only the proofs
  included in the final certificate require replay when the root closes.
  Restoring a frontier skips warmup and continues at the saved target.
  Increase `--frontier-mib` if the saved graph exceeds the new limit.
  Walks restart with fresh randomness. Visualis adds segment budgets and
  local elapsed times. The original dashboard keeps its original history.
* The first run always starts without `--resume`. A `--witness` file is a
  separate output. It does not replace a checkpoint.

## Periodic frontier revalidation

Use `--revalidate-secs 60` with `rank` or `solve` to recheck live quotient
models in memory. The default is zero (off). A resume always performs its
initial validation. Set the interval on each invocation, for example

```sh
sudriter rank input.json --resume ID --revalidate-secs 60 --time-limit 300
```

The scheduler stops admitting CPU work, drains outstanding tasks and
propagates verified models through the live graph. The next interval starts
when the pass finishes. This work counts against the time limit and creates
no checkpoint. Ctrl+C can interrupt the pass and save the verified prefix
through the normal exit path.

The Visualis **Periodic revalidation** table and the final JSON
`revalidation` field report completed passes and total seconds for this
invocation. The last duration includes the drain. The before/after counts,
new models and invalidated covers describe the latest pass. A decrease in
live nodes can result from removing unreachable work. Check root coverage,
refutations and exclusions per wall second when comparing intervals.

## Incremental orbit propagation

Use `--orbit-propagate` (or `--orbit-propagate=DEPTH`, with `=0` for unlimited
depth; default depth `8`) with `rank` or `solve` to propagate newly discovered
witness orbits asynchronously on worker threads without stop-the-world pauses
or full-graph rescans. Off by default, and local to each invocation (including
on `--resume`, without changing checkpoint format):

```sh
sudriter rank input.json --resume ID --orbit-propagate --time-limit 300
```

Only live open nodes within the depth bound that receive a new
basis-independent witness edge are queued (shallowest first). Verified orbit
directions close matching existing open nodes and record blockers in memory
without allocating new nodes or lift jobs, invalidating doomed covers
immediately. The Visualis **Incremental orbit propagation** table and the final
JSON `orbit_propagate` field report queue activity, worker CPU seconds,
blockers, closed open nodes, invalidated covers and cancelled open descendants.

## Sampling rule inputs

Add `--debug` to `rank`, `solve` or `bench` to collect a bounded sample of
CPU rule calls. It also works on a continuation. For example, to sample five
minutes of a saved search, keep its original thread and memory settings and run

```sh
sudriter rank input.json --resume --debug --time-limit 300 --threads 16 --frontier-mib 32768
```

The CLI prints a new `sudriter-debug-<experiment-id>.json.zst` path in the
current directory. Use `--debug=FILE` for a specific unused path. Omit the
flag on the next resume to disable sampling. Each archive covers just that
invocation. It contains actual tensor coefficients and stays local.

Workers retain at most 256 inputs per rule across the proof pool. Each worker
samples its own share independently, so use the stream's `calls` count to
weight comparisons across workers. The solver publishes the archive once
after search, including on timeout and a graceful Ctrl+C. Wait for the
saved-samples message before closing the terminal. A hard kill loses the
in-memory samples. Checkpoints and certificates are independent of this file.

Inspect one rule or extract a tensor in the solver's input format with

```sh
zstd -dc "$ARCHIVE" | jq '.streams[] | select(.rule == "Q4") | .samples[] |
  [.wall_ns, .tensor.dims, .cap, .outcome, .elapsed_ns]'
zstd -dc "$ARCHIVE" | jq 'first(.streams[] | select(.rule == "Q4") | .samples[]).tensor' > example.json
```

Each sample records the tensor in the coordinates seen by the rule, the
budget's axis order, the current root target and the local cap. `wall_ns`
is relative to this invocation's search clock. The pair `clock_utc` and
`clock_ns` anchors that clock to UTC. The outcome is local to the rule.
`past_deadline` and `cancelled` report conditions on return. An `Open`
outcome can have several causes, including internal search limits.

Sampling covers narrow tensor rule dispatches (including nested calls) and
frontier lift tasks. Direct operations outside dispatch, such as a separate
rank lower-bound probe, restricted revisits and wide tensor checks, can also
contribute to dashboard counters. The samples omit auxiliary search state
such as grids, banned directions and lift cursors. The archive is useful
for exercising rules on real inputs but cannot resume a running computation.

## Optional CUDA walks

The default build uses CPU walks and needs no GPU toolchain. To enable NVIDIA walks, use a CUDA 12 compatible driver and a GPU with compute capability 7.0 or later. Only the device code needs the pinned Rust nightly. The stable host embeds the resulting PTX.

```sh
rustup toolchain install nightly-2026-10-15 --profile minimal --target nvptx64-nvidia-cuda
cargo build --release --locked -p sudriter-cli --features cuda
mkdir -p runs/demo
export VISUALIS_SPOOL="$(visualis spool)"
export SUDRITER_REV="$(git rev-parse --short HEAD)"
target/release/sudriter rank tests/canonical.json --gpu on --device 0 --threads 16 \
  --warmup-secs 2 --witness runs/demo/best.json --cert runs/demo/lower.sdt.zst
```

An isolated installation may set `SUDRITER_NV_RUSTC` to the absolute path of the device compiler instead of installing a global toolchain. For host-specific instructions use `cargo native --locked --features cuda`.

* `--gpu auto` is the default. It selects CUDA when compiled in and available, falling back to CPU walks if initialization fails.
* `--gpu off` always selects the CPU walker. `--gpu on` requires CUDA. Device indices follow `CUDA_VISIBLE_DEVICES`. Execution errors stop the race.
* With CUDA active, the GPU owns all flips. With `--threads N`, all N CPU workers search for proofs alongside a separate CUDA driver thread. On a 16-core, 32-thread host, `--threads 16 --pin physical` places one proof worker on each core and the driver on the first spare SMT sibling. Warmup runs constructive search alone. At the boundary the CPU searches for a proof concurrently, sends the GPU seeds, exclusions, residuals and quotient tasks, and checks returned candidates. A quotient solution must lift back to the original tensor before it can win.
* In rank mode, `--witness` preserves the best checked decomposition on timeout. A run with `verdict=UNKNOWN` still reports the interval `[lower, upper]`. The requested cap remains unresolved.
* To include device tests, run `cargo test --release --locked --workspace --features cuda -- --include-ignored --test-threads=1`. The descent and overlap checks target an idle RTX 4090.

## Reading the result

The dashboard shows the shortest checked decomposition (**Found ≤**), the proven lower bound (**Proof ≥**), their **Gap**, the current **Target**, the mathematical **Verdict** and the execution **Stage**. For example, UNKNOWN with TIMEOUT means the budget ended before the target was decided. An exact boundary has gap zero.

**Engine** identifies the flip backend selected after device detection. **Flips** shows successful moves and their average per second for this run. For example, `315B 2.6B/s` means about 315 billion moves at 2.6 billion per second. **Σ Flips** counts moves across the entire chain of resumed runs. The **Exact flip counts** table separates CPU and GPU contributions for both periods. The rate chart uses the interval between samples. A GPU run can inherit CPU flips without starting a CPU walker.

**Rule totals** lists root passes across targets and resumed runs, ordered by call count. **Hits** counts proven exclusions. **Share** uses the sum of inclusive rule times as its denominator. The mixed projection chart counts cells in the current grid. An empty chart is expected when no grid was scheduled.

**Open frontier nodes** shows the current number of open nodes. **Frontier throughput** reports expansions, refutations and exclusions per second between consecutive readings. A new run or target starts with an empty rate sample. Collection can shrink the live graph without erasing work from these rates.

**Root directions** counts settled quotient directions. A, B and C count verified feasible directions. The three ranks give their span dimensions over F2. A full input span blocks every hyperplane cover on that axis. **Fibers** counts distinct completed lift problems at the root. Rejecting a lift leaves its quotient feasible.

The [Visualis server patch](integrations/visualis/README.md) bounds dashboard responses for long histories while preserving the full export.

**Proof storage** shows the charged frontier size, page count, resident
proof data, reads on demand and cache hits. These read counters exclude
the initial validation pass. Evictions count detached closed nodes across
resumes. The frontier budget and resident page bytes measure different
things and neither is the process RSS.

**Result** shows frontier memory in MiB when an allocation was denied or a node is waiting. Denials accumulate across resumes of the same target. The waiting count is current. **Reclaimed** sums the budget returned by removed branches and released lift reservations across the target. It can exceed the memory limit as space is reused. The graph counts describe retained nodes and can decrease after collection.

**CPU ↔ GPU and lifts** lists one count per activity for the current target. A lift attempt counts work even if it yields no solution. The JSON fields are `frontier`, `descendant_metrics` and, for CUDA concurrency diagnostics, `race_windows`.

An inconclusive search can still improve the lower bound. The checker independently verifies a contraction capacity dual or a binary packing bound against the original tensor. To export a partial proof separately, run `solve` at one below the new lower bound and verify its certificate at the same cap.

## Constructive SS4 probe

The standalone example starts with the verified 32-term fixture and generates additional 30-term quotient witnesses by local flips. It reads no search state. Set `VISUALIS_SPOOL` as above and run from the project root.

```sh
cargo run --release --locked -p sudriter-cli --example fiber-probe -- --cases 500 --seed 1
```

Add `--parent PATH` for another verified 32-term JSON decomposition. To reproduce the two-seed SS4 check, use `--cases 50000 --seed 41 --parent tests/ss4-model-2.json`. The output separates symmetry controls from new fibers and counts projected minors, full linear-system rejections, incomplete tests and verified models. Only a verified parent of length at most 31 gives `SAT`. A negative sample gives `UNKNOWN`.

## Inputs

A raw example for elementwise multiplication on two coordinates is

```json
{"field":"f2","dims":[2,2,2],"bits":[1,0,0,2]}
```

For dimensions a, b, c, bit k of word `bits[i*b+j]` is T(i,j,k). Each mode supports 1 to 128 coordinates. Each term is an array of three nonzero word masks. Use an arbitrary-precision JSON reader for wide integers. The field tag is mandatory. Prime and extension field families are reserved.

For general matrix multiplication the three mode sizes are `m*n`, `n*p` and `m*p`. Full multiplication of two 10 by 10 matrices has shape 100×100×100. A short search can return a certified lower bound and a verified upper bound with a gap.

```sh
sudriter generate mm 10 10 10 --out mm10.json
sudriter rank mm10.json --time-limit 120 --warmup-secs 2 --witness best.json
sudriter rank mm10.json --resume --time-limit 120
```

If any mode exceeds 32 coordinates, the wide path uses native 128-bit CPU flips or CUDA walks on exact residual subspaces. Its proof methods are flattening and projected contraction capacity. Recursive quotient search uses the small-mode backend and can explore cover axes of dimension 2 through 32. The certificate format allows up to 1,024 children per direct cover. Use `generate::wide_mm` or `generate::wide_product` in Rust for the complete input range.

| Generator | Coordinates |
|---|---|
| `generate mm m n p` | Row-major entries of the m by n input, n by p input, and m by p output |
| `generate ss n` | Two symmetric inputs, both indexed by upper triangle, full output |
| `generate us n` | Upper triangular and symmetric inputs, full output |
| `generate uu n` | Two upper triangular inputs and upper triangular output |
| `generate masked m n p LEFT RIGHT OUT` | Three row-major strings. A one selects a free matrix entry. A zero fixes an input entry to zero or omits an output entry. |
| `generate raw PATH` | Validate a raw tensor and emit its coefficient representation |

Generators write JSON to stdout unless given `--out PATH`. Add `--gl 0x5353335f474c2026` for three independently drawn dense invertible coordinate changes. This requires at least three coordinates per mode. The output includes both maps and inverses. The solver never infers rank from a generator name. The library exposes these constructors in `sudriter_core::f2::generate`.

## Reproduction

The Visualis protocol validator and A2 are optional external tools. A normal Cargo test does not require either service. With a local spool, the small gate wrapper gives test and audit commands unique experiment IDs.

```sh
export VISUALIS_SPOOL="$PWD/runs/spool"
export SUDRITER_REV="$(git rev-parse --short HEAD)"
cargo build --locked --bin sdt-gate
gate="$PWD/target/debug/sdt-gate"
"$gate" "Proof build" sh -c 'cd lean && lake build'
"$gate" "Rule inventory and Lean dependencies" cargo run --locked --example formal-audit
export SUDRITER_LEAN_PERCENT=100
export SUDRITER_VALIDATE=1
"$gate" "Full test suite" cargo test --workspace --locked -- --test-threads=1
"$gate" "Low-rank scan" cargo bench --locked --bench pipelines
cargo build --release --workspace --locked
"$gate" "Release acceptance" cargo run --locked --release --example scorecard -- runs/reproduction
```

Use the toolchain in `lean/lean-toolchain`. On first use, fetch mathlib dependencies and the compiled cache with `lake exe cache get` from the Lean directory. Set the coverage variable only after the inventory audit passes for the same sources. Leave `SUDRITER_VALIDATE` unset on machines without `visualis-protocol`. The scorecard creates a fresh destination and keeps all inputs, models, proofs and checks. It expects the workspace release binaries to be built next to the example directory.

[Architecture and proofs](docs/ARCHITECTURE.md) · [Release scorecard](docs/Sudriter-v1.md) · [Measured results and reproducibility](docs/BENCHMARKS.md) · [Licenses](NOTICE)
