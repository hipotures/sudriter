# Shared products and the rank of binary 3 by 3 matrix multiplication

The supplied certificate excludes rank at most **19** for the ordinary matrix multiplication tensor over F2. An entrywise check of a 23-term decomposition in [profiles.rs](profiles.rs) gives the other endpoint. The interval established by these artifacts is **20 through 23**.

This research prototype uses the same first-factor multiplicities across many projections. It avoids enumerating decompositions of the individual quotients. The proof of the general implication is in [SharedProducts.lean](SharedProducts.lean). Two Rust programs independently check the finite data of this example. The Lean kernel has not evaluated the MM3 certificate itself.

## Reproduce the result

Run the following commands in this directory or in the extracted review archive on a 64-bit machine. The first check needs only a Rust compiler and the three files named below. It runs without a network connection, Cargo dependencies, or the numerical search. A release replay with rustc 1.99.1 took 0.494 seconds in one run.

```sh
rustc --edition 2021 -O -C overflow-checks=yes check.rs -o check
./check mm3.tensor 19 mm3.sp
```

The expected result is a verified exclusion at cap 19 with 510384 sets, 78 representatives and 651 leaves. The tensor file starts with the dimensions followed by one output bit mask per input pair, in row-major order. For row-major matrix indices the nonzero entries are precisely the triples (3i+j, 3j+k, 3i+k) for i, j and k in 0 through 2.

| File | Bytes | SHA-256 |
|---|---:|---|
| [mm3.tensor](mm3.tensor) | 189 | `f4ea099f84611d0b2710a851ea14b8f314b2111e21e80765314b1a997adea081` |
| [mm3.sp](mm3.sp) | 542379 | `8ab125ee3cba3c3c43f96cdc290372cc738f6d9fe0813f8576fe605af010e39e` |

For development inside sudriter, use a fresh working directory under target and run the checks through the project Visualis gate. The experiment revisions use production baseline `60ce013`. To regenerate the witness separately, set `src` to the absolute path of this directory and run the following block in an empty directory. The simplex search uses floating point to suggest rows. Only the integer replay determines acceptance.

```sh
rustc --edition 2021 -O -C overflow-checks=yes "$src/example.rs" -o example
./example
rustc --edition 2021 -O -C overflow-checks=yes "$src/check.rs" -o check
./check mm3.tensor 19 mm3.sp
rustc --edition 2021 --test -O -C overflow-checks=yes "$src/check.rs" -o tests
./tests --test-threads 1 --nocapture
rustc --edition 2021 -O -C overflow-checks=yes "$src/profiles.rs" -o profiles
./profiles
```

## Mathematical argument

Let a decomposition have at most r terms with first factors aᵢ. Keep the term indices, including repetitions, throughout the proof. A contraction M(h) uses precisely the products bᵢ cᵢᵀ with h·aᵢ = 1. The unknown integer multiplicity m(x) counts occurrences of x among the aᵢ. All restrictions of the parent use this one vector of multiplicities.

### 1. Compatible triples

For three contractions M₁, M₂, M₃, verify matrices Gⱼ satisfying Mⱼ Gⱼ Mⱼ = Mⱼ and G₁ + G₂ + G₃ = 0. For a first factor x define its charge as the minimum of two and the number of these three masks that see x. Then

    rank(M₁) + rank(M₂) + rank(M₃) ≤ ∑ᵢ charge(aᵢ).

Indeed, write Mⱼ = Uⱼ Vⱼ using its active positions. The residual I − Vⱼ Gⱼ Uⱼ has rank at most the active count minus rank(Mⱼ). It kills Vⱼ Gⱼ Mⱼ, whose rank equals rank(Mⱼ). Restrict all three residuals to the positions active in every mask. Their principal submatrices sum to identity over F2 because the three inner inverses sum to zero. The number of shared positions is therefore bounded by the sum of residual ranks. This removes one charge per position active three times. This argument uses the existing Sudriter.Inverse.localBound theorem.

A nonnegative integer combination of rows has total demand D and charge c(x) on one factor. Always D ≤ ∑ₓ m(x)c(x). Zero masks in the second and third positions encode a single contraction bound.

### 2. A graph of forbidden pairs

If D > (r − 2) maxₓ c(x), any two positions with zero charge are impossible. This also excludes two occurrences of the same zero-charge factor.

The example uses 192 groups of seven triples apiece. Each group has demand 189 and peak 11. At cap 19 losing two positions leaves at most 187 units. The group is supported on a three-dimensional mask space. The second checker constructs every corresponding 3 by 9 by 9 tensor and verifies its exclusion at cap 17 using the production InverseTriple opcode.

### 3. Necessary sets of high-cost factors

Given a matrix of masks φ, let f(x) be the rank of the binary matrix of evaluations φᵢⱼ·x. The matrix of blocks M(φᵢⱼ) has rank F at most ∑ᵢ f(aᵢ) by rank subadditivity. Call x high if f(x) > 1. The checker requires a self-conflict for each high x before treating it as a set member. Its multiplicity is then at most one. For the set H of high factors, every pair must be compatible and

    F ≤ r + ∑_{x in H} (f(x) − 1).

On MM3 the block rank is 27. Of 511 nonzero labels, 49 have cost one, 294 have cost two, and 168 have cost three. Among the 462 high labels 21315 unordered pairs survive. The checker enumerates every compatible set meeting the excess requirement of eight, including nonmaximal sets. It visits 911128 sets and requires all 510384 qualifying cases.

Five checked invertible transformations preserve the tensor and f. These include the interchange of the last two modes together with a transpose of the first factor. The checker expands preimages of closed cases and verifies coverage against the enumeration. No classification of orbits is assumed. The proof supplies 78 representatives.

### 4. Integer multiplicity branches

For each representative fix the high counts to zero or one and bound the remaining counts by intervals [lₓ,uₓ]. A branch at k covers both m(x) ≤ k and m(x) ≥ k+1. For a proposed list of prices and any nonnegative threshold b,

    ∑ₓ m(x)c(x) ≤ ∑ₓ lₓ c(x) + b (r − ∑ₓ lₓ)
                     + ∑ₓ (uₓ − lₓ) max(c(x) − b, 0).

Every leaf requires the strict inequality D greater than this upper bound. The standalone checker derives b by sorting the charges. The second replay directly fills the remaining slots in decreasing order of charge. Zero factors have zero charge and never improve the maximum.

Of the 78 cases, 62 close without a split. The trees use 573 splits and 651 leaves, to depth 13. Together with the group checks they contain 23926 priced rows, including 8794 occurrences of a triple with a lower-rank third slice. Every integer comparison uses the original tensor or a verified projection.

## Verification scope

* [check.rs](check.rs) is a standalone SP1 checker for a tensor and externally specified cap. It handles first axes of dimension at most ten, the other axes up to 32, and block flattenings up to 128 by 128. Its resource limits can reject evidence. A failed search or rejected proof has no exclusion force.
* [search.rs](search.rs) proposes a graph and integer price trees from supplied block data, candidate triples, groups and actions. [example.rs](example.rs) constructs those inputs specifically for MM3. Automatic discovery for arbitrary layouts remains open.
* [crosscheck.rs](crosscheck.rs) reconstructs MM3 with the production generator, verifies every projection by SDT encode and verify_bytes, checks the block rank and inverse triples with the production library, expands the orbits forward and exhausts compatible sets using disjoint 192-bit incidence masks. It checks all 78 trees independently. Build it like the standalone probes in `research/general-reducers/README.md` with release rlibs for sudriter_core and sudriter_cert. Run it beside mm3.tensor and mm3.sp.
* [controls.rs](controls.rs) contributes 26 passing tests including corrupt branches, weights, inverse identities, actions, missing cases and bad frames. The breadth-first oracle covers every binary 2 by 2 by 2 tensor, every binary 2 by 2 by 3 tensor in all three orientations and 4096 deterministic samples in each orientation of 2 by 3 by 3. It tests small SP1 proposals across 24832 inputs and 99072 caps. Of 25140 accepted exclusions, 12390 used conflict groups. Zero contradicted the exact ranks.
* The Lean theorem `Sudriter.Shared.sharedProducts` proves exclusion given the checked conditions. Its ten supporting theorems are `charges`, `unique`, `necessary`, `regroup`, `boxBound`, `treeSound`, `bounds`, `transport`, `transportedLabels` and `closedSound` in the same namespace. The finite obligations include valid triples, strict price gaps, self-conflicts, symmetry preservation and complete case coverage. Lean 4.36.0 checked all eleven with warnings treated as errors. Each used only propext, Classical.choice and Quot.sound. The forbidden-token scan was clean. From the repository lean directory, with the imported modules built, run `lake env lean -DautoImplicit=false -DwarningAsError=true ../research/shared-products/SharedProducts.lean`.
* SP1 is a research format. Its first line fixes the cap and the block layout size. The row-major masks are followed by the coordinate maps, conflict groups and representative cases. A price list is a count followed by triples of masks and unsigned weights. Each H record gives a sorted set followed by a preorder tree with B for a multiplicity split and L for a price list. The production SDT verifier checks the 192 subproofs. The complete SP1 certificate requires the research checker. The production solver, scheduler, checkpoint format and SDT registry are unchanged.

## Why the higher targets remain open

The bound from each group is 18 active positions. At caps 20, 21 and 22 the same groups allow respectively two, three and four zero-charge positions. None of the 192 groups then gives the pair conflict required by this graph.

As a separate control, [profiles.rs](profiles.rs) checks a 23-term decomposition and explores the first-factor counts after each of 23 single-term deletions. The initial 245952 triple rows and basic rank tests reject 19 profiles. The remaining four fail 14 further tests apiece using inner inverses for singular slices. The full 23-term control passes. This tests that particular set of deletions, with no conclusion about all possible length-22 decompositions.

The next research question is whether bounds on sets of three to five missing positions can replace the pair graph. The corresponding constraints are ∑ m(x) over each zero-charge set at most r − 18. Higher multiplicities must be retained. Additional triples with two or three singular masks offer a second source of restrictions.
