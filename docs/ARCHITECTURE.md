# Architecture and audit

Sources were read at Nodus 2541d7c, adaptive-tensor-search 35a2d03 and the 2026-12-31 unrestricted three-by-three experiment. The port uses binary tensor primitives and the generic CPU and warp walk algorithms. No external checkout, job history or positive data is needed at runtime.

## Separation

* The certificate crate owns the wire vocabulary, input value and deterministic linear algebra. It has no Cargo edge to the core, search, CLI, SAT or telemetry. Its product table is shared arithmetic. It checks named inequalities and explicit partitions. It cannot call a solver.
* The core has one implementation of Rule per file. A node owns its tensor, cap, lazily cached flattenings and transient grid or lifting request. A change of tensor drops flattenings. A cap change drops all conditional results. Events select cheap probes. Hitting a budget yields Open. Rayon distributes cells by work stealing in small batches.
* Each axis accepts 1 through 128 coordinates. A coefficient word stores the third factor, bit zero first. The CLI keeps exact u128 words and selects the original u32 backend if all dimensions fit. SliceBits separately specializes packed output slices up to 64 and 128 entries. Larger flattenings use arrays of rows. The finite normal-form search retains its own width, sum-of-dimensions and gap guards.
* A candidate is only an upper bound after independent coefficient checking. The scheduler may project a seed to initialize a quotient walk. Exclusions require evidence independent of the seed. A quotient candidate becomes a parent candidate only after restoring fibers and decomposing the remaining kernel slice exactly. Residual candidates must restore the removed term. The optional leaf adapter can propose models only.

## CPU audit

The two upstream release profiles used thin LTO and a single codegen unit. Neither had a checked-in Cargo target configuration. The CPU build is independent of the optional device compiler. The port retains the 32-lane Gray scan from rank_lanes.rs, the aligned parity buffer from sat_xor.rs, the physical/large-L3 ordering from sat_parallel.rs, the labels.rs flat hash, backward normal forms, stack undo and suffix sums, the randomized slice initializer and the intrusive mode index, late acceptance, tabu and neighborhood options of the reference walker. The topology filter honors the current cpuset. The upstream tensor code had no explicit AVX2 or BMI2 dispatch. This project also provides runtime-checked AVX2 row XOR and BMI2 extraction. The compiler lowers count_ones to POPCNT on a suitable native target. No global instruction set is mandatory. Portable results have scalar tests.

## Refutation

A certificate concerns the original bits and cap. SDT v2 is a checksummed zstd stream followed by a skippable transport digest. The inner header starts with the version and the field tag and includes a SHA-256 binding of the version domain, dimensions, cap and little-endian words. A digest only detects damage. Semantic checks must succeed even on freshly re-encoded hostile data. Each integer is one byte or a minimal unsigned base-128 varint. The decoder limits depth, object count, byte length, window size and fan-out. It rejects trailing data.

For a slice span S of dimension s, any cover of length at most r gives a space U spanned by allowed products and containing S. Extend with independent allowed products up to g = min(r, dimension of their span). In the unrestricted case those products span the ambient matrix space. If g < s there is a direct contradiction. Otherwise U/S contains exactly 2^(g-s) labels. Each occupied label supplies one representative plus its pair differences. The differences lie in S and have matrix rank at most two. The zero label is accounted for separately. This proves the low-rank span bound and the sorted mass bound, including the case without any positive weights.

The finite proof partitions completions by the first occupied label outside the current subspace H in fixed descending class dimension order. Every feasible completion with larger quotient dimension has such a label because its products span U. The current rank includes every occupied class in H, even singletons. Given the next label x, the new half is x+H. A smaller occupied index in this half contradicts the choice of x. The remainder is bounded by the largest classes of the strict suffix. For the affine refinement only 2^d/|H| - 1 outside cosets fit. Give one free representative to every outside point and sum the largest coset totals of excess dimensions.

The trace is a prefix code over that fixed partition. Opcode 0 proves the remaining suffix by sorted mass. 3 checks a rank bound on one extended space. 4 consumes an explicit child. 5 checks the affine bound. Whole-space codes 6 and 7 check joint differences and ambient dimension. Codes 16 to 31 name an earlier neighbor or dependency. Codes 32 to 48 bound a partial affine sum. Codes 64 to 255 certify runs of 1 to 192 consecutive mass/order inequalities. Codes 8 to 15 end the range relative to the heavy frontier and check the remaining suffix. The checker validates interval endpoints, checks each covered inequality once and requires full consumption. It never tries alternative splits. Time is proportional to expanded evidence and table construction.

Each grid cell uses the two derived kernel maps at cap r-2. A closed cell forbids two distinct terms with the indicated factors. Even one closed cell bounds the multiplicity of each endpoint by one. A live factor needs at least the opposite contraction rank minus one distinct possible neighbors when their multiplicities are bounded. Equality requires the factor to lie in the tight column space. After the recorded removals, a capacity deficit is impossible. At exact saturation the opposite factors form a basis, so a nonzero double contraction forces an active factor in that span. A sparse proof retains a multiplicity witness for each needed direction and sufficient cells for each deletion. Absent cells carry no negative force. Only the winning tree is encoded after search.

## General products and field boundary

The generator and the solver have a coefficient-only boundary. A structured input uses a row-major coordinate map for each matrix, with repeated indices denoting tied entries and missing indices denoting zeros. For each triple of matrix indices the generator XORs the selected output bit into the corresponding input pair. Input sparsity, layout, a basis-change seed and any supplied model are unnecessary for proving exclusions.

The CLI parses a FieldSpec before constructing the specialized F2 value. TensorInput carries the field, shape and backend payload. Binary wire version 2 starts with the four bytes 53 44 54 02 in hexadecimal and the F2 tag 01. Other field families reserve tags 02 and 03 with future parameter bytes. A different field needs its own payload, generator arithmetic, specialized proof steps and checker. The F2 backend has no field vtable. Its dispatcher uses dynamic rule selection only at node boundaries. A longest input axis can be exchanged with the output by a recorded involution. Terms and masks are mapped back to the original axes.

The following extra rules derive their premises from the input. They use no matrix multiplication identity.

* **Flag.** Project the first mode and denote the old and new second and third support ranks by b, c and u, v. In any decomposition let P span the first-by-third products. It contains the second flattening S. The kernel dimension on S is b − u and is bounded by the kernel dimension on P. The image of P spans the projected products whose third support has dimension at least v. Thus r ≥ b − u + v. Interchange the last two modes for the other inequality. One vector certifies this step.
* **Multiplicity.** A proof at cap r − 2 after killing a direction forces that direction to occur at most once. Even one occurrence forces full length r. For a list of contraction masks let w(x) count masks hitting x. The sum of contraction ranks is at most p r plus the sum of w(x) − p over directions with w(x) > p, provided each of them has a unit proof. The checker verifies the price, the masks and every needed premise. Alternatively, if every direction is a unit, certify incompatible pairs by killing their span at cap r − 2. A nonzero decomposition needs r distinct directions, each compatible with at least r directions counting itself.
* **TightCover.** Solve for linear maps P preserving the output slice span S under action on the first input. Nullity above twelve skips this enumeration. For each used transport the checker verifies invertibility and inclusion P S ⊆ S. Equal dimensions imply equality. Applying a product map to a spanning cover and recomputing output coefficients transports a forbidden direction. Every excluded orbit has its own fully checked representative. The remaining directions must lie in the union of three declared kernels. A term survives at most two of their projections. If each projected output rank is k, then 3k + 2 > 2r forces at least two active sets to have size k. When 2k > r they share a term. At equality the projected products span precisely the slice space. The common nonzero second factor must belong to both second supports. The checker verifies that each pair of these supports intersects trivially, a contradiction.

The transport system is searched only on short first axes. No guess about symmetry affects a verdict. Each record contains the actual map or the independently checkable proof for its representative. A cover node checks every direction on its specified nonzero affine hyperplane. Commands refuse malformed inputs and oversize proofs. Byte and object budgets are 16 MiB per representation, 262144 objects and depth 48. A decoded proof has to consume its entire payload.

## Execution and limits

Constructive warmup precedes proof work. It defaults to 60 seconds for rank and zero for solve, within the overall time limit. A supplied seed must reproduce the input. Starting schemes can also come from coordinate slices, independent contraction bases and exact refactorization of terms sharing a factor.

At the decision cap or one below the best rank bound, construction and proof search share an atomic stop flag. A winning model must pass an entry-by-entry check. A winning refutation must replay against the original input. The encoded proof also undergoes independent decoding and semantic checking before publication. After a constructive win in rank mode the driver allows a short additional descent and uses a new stop token and frontier for the next boundary. With sixteen threads and CPU walks, the default split is twelve reduction workers and four walkers. A single CPU-only lane time-slices these tasks.

The mixed grid uses two short modes of at most nine coordinates each. At combined width 17 or 18 it uses a single mask pair, at most 65,536 cells and one output flattening per cell. This requires a cap at most one above the output dimension and a budget covering the whole grid. Class partitions require at most 64 matrix entries, sum of input dimensions at most sixteen and a gap of at most five. Q4 uses the common finite partition with gap four. The unaudited pair shortcut is absent. Restricted supports may have a smaller available span than the cap. The rank scan supports up to eighteen output basis vectors. When the input matrix exceeds 128 entries, SpanCut can project one input axis to fit the packed format. It preserves the cap and checks the output rank before enumerating the projected space. The checker replays the explicit projection. Wider slices can still use flattenings, contractions, capacity, projections and construction. Search completeness is limited by rule coverage and budgets. No excluded result is inferred from exhausting a speculative budget.

### Quotient frontier

On the small-mode backend, an open local pass can spawn a mandatory cover. Choose an axis and a binary mask h with a nonzero contraction. Every decomposition has a term with a factor x satisfying h·x = 1. Quotienting by x kills that term, so a solution at cap r implies a quotient solution at cap r − 1 for at least one such x. To refute the parent by this cover, every direction must have a refuted child.

The scheduler considers axes of dimension 2 through 32. Through dimension 11 it scores masks by a Walsh transform and updates contractions in Gray order. For wider axes it tests a basis of masks orthogonal to the directions with verified quotient models and also tries prefix sums of that basis. Linearity guarantees that the basis detects a nonzero contraction if one exists in this subspace. This need not find the cheapest mask. A worker can prepare up to four initial children. The coordinator admits each separately and continues lazy generation from a 64-bit cursor. It checks a resumed prefix by counting distinct recorded edges. SDT v2 accepts at most 1,024 children in a single Cover step, so an oversized cover can supply exclusions and lifted models but cannot serve as direct refutation evidence.

The scheduler projects a verified model along its repeated factors on any axis. Low-rank contraction spaces suggest pairs of linear maps. The solver fits a third map by binary elimination and tries exchanging equal-sized axes. Every accepted generator must be involutive on the basis vectors and preserve every tensor entry. Discovery uses a bounded sample and can miss symmetries. A missed generator costs a pruning opportunity. A quotient arriving without a root seed can first take the zero section and fill the remaining kernel slice by ordinary matrix factorization. The new kernel terms disappear in the transported quotient. Each emitted model passes both the raw quotient check and the normalized child check.

A verified quotient witness marks a feasible direction. If h·x = 1, the current cover loses its generator and unshared, unsolved siblings. Settled edges remain available. Worker revisions guard against an old result reinstating the cover. The Walsh search rejects masks meeting any feasible direction. Only a refuted child contributes to the exclusion mask.

Each child uses pivot coordinates of the quotient supports, with a section for lifting. Axis permutations are ordered by dimensions and then coefficient words. A hash lookup checks the full normalized tensor and cap before sharing a node. Exclusions are derived from refuted outgoing edges and impose no inherited assumptions. This shares identical normalized subproblems without assuming general linear equivalence. Proof emission expands a shared recipe at each use, with the corresponding projection and permutation steps. The checker needs no cache or node identities.

One coordinator owns the priority queue and DAG. A hash selects one of 32 memoization shards, and reuse requires exact equality of tensor and cap. Workers steal batches of up to four jobs. They run local rules and lifting on private data, accumulate proposals and counters, and return a batch through a bounded concurrent queue. The coordinator applies the results and propagates exclusions. A single wakeup suffices for a batch. Inner loops for packing, tight covers and mixed grids leave parallelism to the outer scheduler during these jobs.

The coordinator generates children lazily. At large gaps it samples a bounded set of root children early. Within two quotient steps of the five-generator range it can balance the short axes at comparable cover costs. Parent revisits, smaller gaps and denser exclusions take priority. At equal gaps and cut densities the scheduler prefers smaller children to generating further siblings. FIFO aging gives older work a turn. Tight gaps get larger local budgets. A refuted child excludes its direction in each live parent and triggers an exclusion event and a fresh pass. Closing a parent cancels work that no other live parent needs. The `--frontier-mib` budget covers estimated retained node, edge, recipe and lift storage. No disk spill is used. A refused allocation, missing cover or exhausted search budget cannot establish a refutation.

When retained nodes fill the memory budget and the ordinary queue drains, the scheduler makes one bounded pass over live open nodes. A low-cost independent set of contraction masks gives an invertible basis in each tested mode. Factoring these matrices supplies candidate models, each checked against the node. Eligible leaves can retry the finite rules with a larger local budget. When lifts are pending, the scheduler admits a sweep job every 4 to 256 turns, scaled to the length of the lift queue. The pass cannot enlarge its initial ID range or discard a generator cursor on an inconclusive result. It starts again on resume. A full graph can still need a larger memory budget to admit new children.

When a concurrent search would otherwise park after this sweep and all queued lifts, the scheduler can try up to 128 unallocated quotient directions per live generator waiting for memory. For each transient quotient it constructs a slice model, restores the coordinates and tries one lift chunk. A verified model can close the parent. Failed trials leave the cover, exclusions and cursor unchanged. This finite pass records worker time under Lift. The lifted counter counts ordinary queued chunks only. An offline search retains its existing fallback to the CPU walk.

The dashboard keeps the historical `proof_frontier` schema. The additional `proof_frontier_v2` fields distinguish distinct nodes with a verified witness from refuted nodes. Their sum is the closed count. Each refuted child may rule out several directions in its parents. `memory_pending` counts waiting nodes, while `limited` counts cumulative memory denials. Loading a checkpoint reconstructs the split from validated phases and resets the waiting count before requeueing work.

A revisit tries eligible pairs of axes by swapping both the problem and its exclusion premises. The resulting proof reverses the swap. A common projection on a different axis can also be factored out of a group of premises. The geometric scheduler keeps all exclusions even when a finite class table would exceed its limits.

For descendant nodes, MixedGrid estimates the cell count, the cost of the class tables and the smallest possible label deficit before scheduling work. It divides the node allowance across the cells. A high-gap descendant with zero excluded cells at the full cell allowance yields to the queue before trying more mask pairs. Skipping a grid leaves the node open. The original root grid search applies through combined width 16. Direct quotient covers support input widths through 11, with the wider scans sharing a root allowance. A child direction that fails to close stops that cover.

For a verified child with one free slot, write the missing slice as M + Σᵢ αᵢ bᵢ cᵢᵀ. Two row masks can reject a fiber if their images under M remain independent modulo the long factors of every product touched by either mask. In the resulting two-column projection the variable terms vanish and a rank-two minor survives. Otherwise, when the directional search fits, eliminate the α columns once and solve the remaining binary equations for v for each nonzero short factor u. The choice v = 0 includes zero residual. A successful back substitution reconstructs and verifies the entire parent.

The completed-fiber identifier covers the root axis, direction, length and reduced row space of the unaffected outer products. The tensor and cap are fixed within a frontier. The identifier only counts work. It cannot certify an exclusion or suppress a lift. A completed reserved root job can exchange its slot for this identifier at a full memory budget.

For other lifts, the scheduler restores coordinates and searches the binary fiber choices in resumable Gray-order chunks. An exact matrix factorization supplies the missing kernel slice when it fits the parent cap. Successful lifts can continue up multiple edges. Up to 64 terms the cursor spans the full choice space. Larger models use disjoint windows of up to 20 terms. Eligible small matrices use 32 parallel lanes on AVX-512F/BW hosts or two groups of 16 on AVX2, with a scalar fallback. A failed lift is inconclusive.

### Device execution

The optional `cuda` feature compiles the generic F2 walk in Rust for NVPTX. Warp slot layout and pair moves follow the generic ATS walk. The host loads the embedded module through the CUDA driver. Each of 4,096 independent warps holds 32, 64 or 128 triples. Above 124 terms a walk optimizes a sampled subsum and restores its exact complement. XOR flips, temporary plus moves, rank-dropping merges and adaptive restarts preserve the represented tensor. Only successful flip moves increment the flip counter.

The CPU walker checks local index links for singleton factors and can select a unique partner without walking the list. It keeps the same random draws. On a reduced scheme a new merge requires agreement in the changed factor and a second mode. If either changed term can merge or vanish, the original reduction order is preserved. The seeded parity test checks both ends of the 128-bit factor range.

Each resident warp keeps its per-lane and shared random streams, last inverse move and adaptation window across launches. A restart resets the selected cohort. The host can enqueue two consecutive launches before reading the counters into pinned memory. A single completion fence covers that read and the preceding timing events. A scoped CPU worker verifies candidate improvements entry by entry and drains the final queue before the search returns.

With CUDA active, the GPU owns all walks from warmup through the boundary race. Warmup focuses on the full input. At the boundary a dedicated host thread launches batches independently of the CPU frontier. The entire CPU thread budget goes to proof workers. The device coordinator uses the next allowed logical CPU in the pinning order, or runs unpinned if none is available. CPU walks remain available with explicit CPU selection or when automatic device initialization fails. A device failure during search cancels the shared race and propagates an error.

Bounded nonblocking queues carry deduplicated hints in both directions. Between launches the device coordinator checks for refactored seeds, exact one-term residuals and selected quotient tasks. Root exclusion masks guide restart selection. The GPU returns improvements and promising intermediate models for CPU checking, refactoring or lifting. Queue pressure can discard hints. Proof evidence stays in the CPU graph.

The CLI's `race_windows` contains up to 3,600 one-second bins for the latest CUDA boundary. Times are relative to the race start. The CPU and GPU timestamp pairs show measured intervals, preferring the first overlap. Busy and overlap durations count unions of CPU tasks and host-observed launch-to-sync intervals, including driver overhead. They do not measure device occupancy. A truncated bin has incomplete interval coverage.

CPU and GPU walks increment separate counters. The CLI adds them at sampling time. The flip engine label follows the resolved backend. Resume loads historical totals into a separate offset so the first rate sample cannot charge earlier work to a new device. The dashboard uses two new snapshot datasets to keep previous append schemas compatible. Compact counts use decimal suffixes. The detailed table stores exact counts as decimal strings to preserve all 64 bits in the browser.

### Rule accounting on resume

The producer publishes a complete `rule_totals` snapshot of root passes. It adds the parent's cumulative counters to finished budgets of this run and the current budget. Reading the active counters never changes them. Each budget enters the finished set once when the next budget starts. Calls, exclusions and nanoseconds are additive by rule name. Shares and yield use the combined durations. Current grid cells, stage, verdict and engine are local state. The CLI reports this run in `metrics` and the chain in `cumulative.rules`.

The separate `frontier` and `descendant_metrics` snapshots include restored work for the current target. The latter records calls, prunes and milliseconds per rule, including lift chunks. Expanded passes include revisits. Closed nodes include both refutations and verified local models. The exchange counts accepted tasks, consumed candidates and nonempty lift chunks. The `gpu_lifts` counter records first chunks of fiber searches derived from device models. The `lift_hits` counter records verified parent models across both sources. The `limited` counter records memory refusals and `proof_limits` counts rejected recipe sizes. These totals reset at a new boundary.

Older checkpoints lack rule counters. Unavailable history is marked partial. For archives containing one proof target per run, the optional offline example recovers each terminal snapshot once. Supply the original checkpoint bytes followed by raw archives in chain order.

```sh
cargo run --locked --example import_rule_counts -- .sudriter/rule-counts CHECKPOINT.json X.json Y.json
```

Resume looks up this optional count file by the SHA-256 digest of the original checkpoint in the state directory's `rule-counts` subdirectory or under `../share/sudriter/rule-counts` relative to the binary directory. Checkpoint counters take priority. Historical hits without measured durations are omitted from yield calculations. The view labels the timing coverage. Only local telemetry reads the supplement. It never changes solver input, proof state or the old archives.

### Partial capacity evidence

For an axis of dimension n, each nonzero direction is active for exactly 2^(n−1) binary masks. Summing all contraction ranks and dividing by that count, rounded upward, gives a lower bound. A scan that fails to exclude the requested target retains just its strongest uniform bound and axis. A permutation maps the axis back. A tensor change clears the hint. On an open root the independent checker evaluates the corresponding unit-weight dual against the original input at one below the proposed bound. Only a successful check can raise the displayed lower bound. Projections and candidate decompositions cannot publish a root bound. This uses the existing Capacity proof format. No partial result publishes a certificate for the outstanding target.

### Binary packing

The root pass can strengthen a lower bound even when the target is out of
reach of the finite label or grid searches. Contract along a full axis of
dimension n. A hypothetical decomposition assigns a binary word to every
mask, one bit per active term. Differences of words correspond to sums of
masks. If every nonzero contraction has matrix rank at least k + 3, then any
two words differ in at least k + 3 places. Removing k coordinates leaves
disjoint radius-one balls. At some remaining length m at most cap − k we
would therefore need 2^n (m + 1) ≤ 2^m. A contradiction at all such lengths
also rules out shorter decompositions.

The producer scans axes up to dimension 16 in Gray order. A distance below
three or an interrupted scan supplies no bound. Opcode 17 stores just the
axis and k. The checker recomputes the distance inequalities in parallel
directly from the original tensor and checks every possible remaining
length. The same check protects a partial lower bound on resume. This is
a sufficient exclusion criterion. Exhausting it leaves the target open.

Opcode 18 stores one axis for a second packing argument. Pad any proposed decomposition to r terms with zero terms. If every nonzero contraction has rank at least four, the linear activation map is injective and its image has minimum distance at least four. There are Q = 2^(r−n) cosets. The zero and r singleton errors occupy separate cosets that contain no pair errors. Placing P = r(r−1)/2 pair errors in the remaining cosets requires at least P + r + 1 − Q unordered collisions. Each collision uses four different coordinates and yields a weight-four activation word. Each such word accounts for three pair partitions.

A weight-four activation word must give a matrix of rank exactly four, forcing its four nonzero factor pairs into the corresponding column and row spaces. Across all rank-four contractions, let J be the largest number of joint supports containing a fixed nonzero pair. Counting coordinate incidences bounds the number of weight-four words by rJ/4. The checker therefore requires the strict inequality 4(P + r + 1) > 4Q + 3rJ to refute the cap. Equality leaves it open. It enumerates masks afresh, sorts pairs independently and rejects inputs outside 1 ≤ n ≤ 16, n ≤ r ≤ 31 or above 1,024 rank-four masks. The solver abandons this bound on overflow or interruption. A restored root refreshes Packing without restarting old child proofs. In the frontier only strict cuts are relevant, so the solver skips a packing scan if even full-rank slices and J = 0 could not exclude the cap. A capacity scan similarly skips axes whose maximum contraction rank is at most half the cap, because every nonzero mask is active on half of the directions including zero in the denominator. Existing version 2 proofs retain their encoding. Proofs with opcode 18 require an updated checker.

The Lean theorem `pairPackingExclusion` constructs the activation map and counts cosets, collisions and incidences. Its premises are lower bounds on the ranks of nonzero contractions and their transposes, coverage and multiplicity bounds on joint supports, and the strict numerical test. The independent Rust verifier calculates these facts directly from the input.

## Formal boundary

Lean defines Tensor, RankOne, Fits, TensorRank, Exclusion, Contraction, Quotient and Substitution over an arbitrary field. ProofTree is proposition-polymorphic and refutation specializes it to bounded decompositions over any field. Binary label counts and the finite reduction lemmas use ZMod 2. The inventory checker enforces one Rust Rule implementation per file and one corresponding Lean module. It runs Lean's dependency printer on every named theorem, allowing only propext, Classical.choice and Quot.sound. The formal layer proves mathematical implications. The Rust decoder, SIMD, scheduling and derivation of their premises from bytecode remain outside Lean. Reproducible tests and independent proof replay check that implementation boundary.

## Supervision and observability

The CLI identifies a problem by a SHA-256 digest of a versioned serialization
of the field, dimensions, coefficients and optional decision cap. A missing
cap denotes rank minimization. A checkpoint binds a terminal experiment ID to
that problem, a session, verified terms and the reported lower bound. On
resume, the host rechecks every coefficient and reconstructs any lower bound
stronger than flattening using the applicable capacity or packing check.

The version 5 frontier manifest indexes binary blocks by pack ID, offset,
compressed length, raw length, kind and SHA-256 of the kind and raw data.
Node and queue blocks contain at most 1,024 records encoded with bincode 2
standard settings. Each block is an independent Zstandard frame. The binary
layout depends on field order, enum ordinals and integer encoding. Bump
the format version for incompatible changes. The loader bounds block sizes
and aggregate decoding work before restoring the graph.

At 75% of the frontier budget, the scheduler prefers greater depth within
each priority tier. FIFO turns continue. Ordinary priorities return at 50%.
Only active nodes need queue keys, cover cursors and cancellation tokens.
A refuted node releases its witness reservation and both lift reservations
on each incoming edge. It no longer needs reverse links. Single-entry hash
buckets store an ID directly. Collisions still require full tensor and cap
comparisons.

At 87.5% occupancy, or earlier on blocked allocations, the coordinator can
drain CPU jobs and collect obsolete edges. Further passes are spaced by
growth or by a substantial batch of obsolete edges. Before checkpointing
it removes remaining obsolete edges. Open nodes keep their exact prefixes.
Witnesses and self-contained refutations need no children. Cover proofs
retain exactly their chosen hyperplane. Traversal from the root preserves
every reachable premise, including shared proofs.

Detached closed nodes are optional. Collection considers the newest ones
first, charging their node and edge sizes against a cache target of 1/16 of
the frontier limit, clamped to 64 KiB through 128 MiB. A detached cover
requires all its premises to be retained. Partially referenced proof pages
remain fully charged to the frontier. If the CPU queues drain while work
is waiting for memory, a final pass can release the entire optional cache
even when there are no obsolete edges. The coordinator remaps IDs, live
jobs and queues in memory. It rejects late device replies for older ID
ranges. Root replies remain valid. Collection does no checkpoint I/O.

A pressure window can be a collection under pressure that removes nodes
or an exhausted offline CPU sweep with pending allocations. The first
window establishes a baseline. Three further windows without a new high
in retained refutations, retained exclusions, settled root directions or
completed root fibers pause the strategy with `ReclaimStalled`. Expansions
and repeated exclusion events cannot reset this count. The high values and
streak survive resume. A larger budget or new evidence clears the pause.

Sealed leaves have no embedded child IDs. Checkpoints group them separately
from covers. When collection shifts node numbers, a manifest can reuse a
leaf block with runs of row positions and ID offsets. A null offset skips
retired rows. The mapping always refers directly to the physical block.
Blocks with over 1/8 retired rows, more than 128 runs or an excessive raw
size are repacked. Covers affected by renumbering are written again. Open
nodes use fixed ID ranges. Matching open and queue blocks reuse their old
references. A fork needs only its own manifest and the referenced packs.

Workers strip deterministic label traces from Labels, Four and Restricted
steps, including nested covers, restrictions, swaps and projections. If
this saves no space, the original SDT frame is kept. The compact record
keeps the opcodes, directions, axes and projections, expanded SDT size
and the first 128 bits of SHA-256 over the original step bytes. The solver
regenerates traces on demand, checks the length and fingerprint and sends
a complete ordinary SDT certificate to the standalone verifier. Changes
to trace generation must preserve reconstruction of version 4 records.

The coordinator batches compact bodies up to a target of 256 KiB or
8,192 records. A smaller compressed page replaces the inline bodies.
Each node retains a stable page ID, byte range and a summary for checking
proof limits. Pages are charged once at the greater of compressed size
and 1/64 of raw size, plus metadata. New compressed pages live in RAM until
the final save. Subsequent saves reuse the same pages across ID changes.
Unused pages disappear from future manifests without editing old packs.

Restore reads node and proof blocks in pack and offset order in separate
passes with 1 MiB read-ahead. It validates hashes and disjoint proof ranges,
derives summaries from the opcodes and keeps up to 64 MiB or 1/16 of the
budget, whichever is smaller, of the saved compressed pages. Expanding a
cold premise reads and verifies the page once and retains its compressed
copy in the space already charged. An extra 8 MiB LRU holds decoded bytes.
The graph budget excludes this temporary cache and worker scratch space.

Versions 1 and 2 use inline JSON and versions 3 and 4 use older packs.
The loader validates the original counters before upgrading. The flags
`release_refuted_slots` and `compact_charges` distinguish legacy lift
reservations and full-frame charges. The upgrade credits each once.
Large detached forests are trimmed before indexing when the old lift
accounting and queues allow it. During cover audits the caller's pool
precomputes tensor symmetries in batches. The coordinator uses the same
verified generators across all seeds at a parent and applies results in
node ID order.

The CLI batches checkpoint writes in a 4 MiB buffer. It syncs and publishes the new immutable pack before publishing its
manifest and then updating the latest-ID pointers. An interruption between
publications can leave an unreferenced pack. Older manifests remain usable.
The CLI reports the total new manifest and pack bytes for that segment.

The geometric snapshot covers the current cap. It stores node tensors and phases, queue order, generation cursors,
edges, local certificates, cover recipes, child witnesses, lift jobs and
offsets, root probe decisions and cumulative frontier counters. Before
starting the next segment the host checks the root identity, memory budget,
quotient edges and caps, cover completeness and lift inputs. The verifier
pool checks quotient tensors, models and storage checksums in parallel.
Full local frames stay compressed until first use, when decoding checks the
tensor and cap binding and supplies a cached size summary. Compact records
supply size summaries without regenerating the traces. Saved exclusions
guide search. A root refutation must pass semantic verification against the
original tensor before it can establish a new bound. The scheduler rebuilds
parent links, the deduplication index and work priorities. Before dispatch it audits active covers using verified child models and projections of the saved incumbent. Lost cursors on older checkpoints trigger a fresh choice of cover. A blocked cover releases unshared open siblings while retaining all settled results. Restoring this graph
skips warmup. A checkpoint without a frontier resumes from the checked
bounds. Device populations and candidate queues are transient. Walks use
a fresh per-segment salt.

Only unfinished searches publish immutable checkpoints on timeout or a
graceful stop, including SIGINT and SIGTERM. Atomic pointers select
the latest matching checkpoint overall or within an explicitly selected
session. A resolved continuation marks its parent as closed for automatic
selection. An explicit ID can still fork an earlier checkpoint. The Visualis
definition preserves the entire session, uses a new ID and declares only the
additional budget. Local clocks and rates restart. Work totals and verified
bounds carry over. The CLI reports both local and cumulative statistics.

Named sessions use the local Visualis spool to resolve IDs and unique titles.
Stable IDs for new titles allow concurrent launches to select the same
session. Group IDs follow the ATS title digest convention.

Software checks use a separate test session by default and emit their status
and duration without attaching mathematical results from another run.

The producer uses the configured VISUALIS_SPOOL root. An experiment gets a fresh ID, a revision and a purpose. Its immutable definition is published under definitions/00000001.json and each timestamped sample under pending/MEASUREMENT_ID.json by atomic rename. The dashboard combines a KPI strip with convergence, mixed cells, inclusive rule timings, constructive targets and residual ranks, and verification costs. Improvements are buffered in memory and published in order at a transition or heartbeat. This preserves a millisecond descent without a disk write per flip. Rule time includes nested invocations. Its normalized share is diagnostic and may overlap with other workers. Lower bounds move only with validated evidence. The published certificate contains only the winning proof.

The A2 adapter associates A2_RUN_ID and A2_SESSION with the spool record. It publishes the atomic .a2/visualis-experiment registration, .a2/progress.json and A2_HEARTBEAT. The five-second progress heartbeat never triggers a frontier checkpoint. The coordinator handles pause, paused and stop markers and SIGINT or SIGTERM. A stopped job publishes an interrupted state, a checkpoint summary and exit 75. This summary records progress and cannot restore a partial proof. Configurable search time, proof byte limit and minimum and maximum emission rates provide guardrails. Rate alerts are advisory. A size violation prevents publication. For a retained local spool use `sdt-archive SPOOL/ID > archive.json` and `visualis-protocol archive.json`. Check the original spool with `visualis validate --check-layout SPOOL/ID/definitions/*.json SPOOL/ID/pending/*.json`. A connected collector can consume pending files, so only archive from an intact retained copy.

## Wide input and verification

The JSON writer preserves integer masks, including the high bit of a u128. Small inputs have identical serialized work IDs and certificate bindings. Larger inputs use an independent digest domain with all sixteen little-endian bytes per word. Opcode 16 represents a capacity witness on the span of at most eight independent dual vectors. The producer uses Gray traversal. The checker validates the basis and constructs each indicated mask from its indices. Each product contributes to zero masks or half the family including zero, so the sum of contraction ranks divided by half the family size is a lower bound. Open checkpoints must justify the bound again.

The large CPU path uses the 128-bit walker directly. A large GPU job repeatedly selects a connected neighbourhood of up to 32 summands, with randomized extra terms. A separate echelon basis in each mode gives exact device coordinates. The host decodes the changed sum, restores its complement and checks the entire tensor by two coefficient traversals. Windows and seeds have no role in the refutation. Large-mode coverage is intentionally distinct from the small finite subspace rules.

## Interpreting a search

A run ID supplies fresh walk randomness. A projected seed on either backend uses the parent decomposition and the same quotient map as the tensor. Only a verified parent reconstruction can win. The live summary identifies products by comparing their coefficients in canonical coordinates. The CPU queue empty marker records the first point with no ready reductions, active jobs or queued lifts at this target. A later candidate can create new work. Exact and timeout markers lie at the actual final rank bound. Dispatch starts and exclusions are collected per worker in 100 ms groups. During delayed publication the last group absorbs overflow after 64 groups per rule and kind. Earlier segments lacking event times contribute counts only. A resolved receipt is descriptive metadata for a no-op resume. It cannot certify a new computation.

The root pass records the actual probe decision for each rule at the current
target in solver axis order. The CLI and the Visualis CPU reductions table
use this same snapshot. A skipped probe does not increment a call counter.
An early solution can leave later rules unreached. Profile, Cross, Tight,
Flag and Lift are event or child operations, so their work appears in the
timeline and totals.
