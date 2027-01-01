# A finite certificate that SS4 over F₂ has rank at least 25

The same argument gives rank at least 24 after quotienting **any** output line. Neither conclusion uses a rank-32 witness or a prior lower bound. The only tensor-specific input is a finite calculation of contraction ranks and support spaces. The standalone Rust source `bound.rs` with `core.rs` computes these directly from the products of the ten upper-triangular symmetric basis elements. All codewords, spaces, and ranks below are binary.

## Low contractions

Write the tensor as a bilinear map into the 16-dimensional space C. For a mask λ in the dual of C, write M(λ) for the corresponding 10 by 10 coefficient matrix. For λ nonzero these are the exact counts.

| Rank | 4 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| Count | 226 | 4145 | 6160 | 24892 | 20320 | 9792 |

Call the 226 masks of rank 4 low. The following finite facts suffice.

1. The column spaces of low contractions form a family of sixteen 4-spaces. The row spaces form a second such family. On either side distinct spaces meet in dimension at most one.
2. On each side each nonzero vector belongs to at most two of the sixteen spaces.
3. No two low masks have the same ordered pair of spaces.

The verifier forms the 100 products by binary matrix multiplication. It takes the parity of the bitwise intersection with λ in every entry, computes ranks by elimination for all 65,535 nonzero masks, and builds each low support space by taking all sums of its rows or columns. It records space labels in `low.csv`. On each side it enumerates all 174,251 binary 2-spaces by writing the three nonzero vectors as x < y < x+y in integer order and checks that at most one family member contains each plane. It checks all nonzero vectors for fact 2 and all pairs of labels for fact 3. The ranks and incidence facts are independently reproducible with no external library.

## The code and a bound on pair multiplicities

Suppose a decomposition with at most n terms exists. Pad it to length n with zero terms and write its matrices as Pᵢ = aᵢ bᵢᵀ and outputs as cᵢ. The image of λ ↦ (λ(cᵢ)) is a binary code of dimension 16 since any nonzero mask gives a nonzero contraction. Its weight is at least the rank of M(λ) = ∑ λ(cᵢ)Pᵢ, hence at least four on nonzero words. Every word of weight 4 or 5 comes from a low mask.

For a word of weight 4 its four aᵢ give a basis of the column space, and the bᵢ give a basis of the row space, by equality in the rank bound. Two distinct such words cannot share two positions. If they did, both corresponding intersections would have dimension at least two, violating facts 1 and 3. Each position belongs to at most four such words, by facts 2 and 3 applied to aᵢ and bᵢ. Zero factors belong to none. Thus the number W of weight-4 words satisfies 4W ≤ 4n.

Let hᵢ be the columns of a parity-check matrix with n−16 rows and kernel the code. They are distinct, nonzero, and no two sum to a column since the minimum distance is at least four. For each syndrome s let m(s) count the unordered pairs of distinct positions summing to s. Two distinct pairs for one sum are disjoint by distinctness of the columns. Three would give two weight-4 words sharing a pair. Consequently m(s) ≤ 2. Exactly 3W syndromes have multiplicity two, by the three partitions of each weight-4 word into pairs.

For the quotient by any output line, replace the dual by its 15-dimensional hyperplane. All the preceding support assertions are inherited. Taking n = 22, we would have 231 pairs, with capacity only 2(2⁷−1−22) = 210. This first gives a lower bound of 23 on every output-line quotient.

## A bound on triples in an occupied pair bin

Fix s = hᵢ + hⱼ and let P = Pᵢ + Pⱼ. Every triple of distinct positions summing to s avoids i and j, since otherwise a column would be zero or a sum of two other columns. It gives a weight-5 word together with i,j. Distinct triples give distinct masks λ. Necessarily rank(M(λ) + P) ≤ 3.

For matrices M and P, let d and e be the dimensions of intersection of their column and row spaces respectively. Then

> rank(M + P) ≥ rank M + rank P − d − e.

Indeed choose full-rank factorizations M = XY and P = UV. Apply the matrix product rank inequality to [X U] times the vertical concatenation of Y and V. Their ranks are rank M + rank P − d and rank M + rank P − e.

Since rank M(λ) = 4 and rank P ≤ 2, these are all possibilities.

- Rank P = 0 is impossible.
- Rank P = 1 requires d = e = 1. Fact 2 permits at most 2 × 2 = 4 label pairs.
- Rank P = 2 requires d + e ≥ 3. The plane on at least one side is contained in the corresponding support and the other plane meets its support nontrivially. On either side the plane is contained in at most one family member. At most six members meet the plane, by fact 2 on its three nonzero vectors. If one member contains the plane, at most four meet it, since that member accounts for one incidence at every vector. Thus if only one side has a containing member there are at most six label pairs. If both do, there are at most 4 + 4 − 1 = 7 pairs, taking the union of two sets of pairs which share the pair of containing members.

Fact 3 now gives at most seven triples at each syndrome with m(s) > 0. The verifier also checks this upper bound by taking all pairs of incidence patterns of planes, 2,501 patterns per side.

## Contradiction at n = 24

There are 2⁸−1−24 = 231 syndromes outside zero and the columns. They include 3W double pair sums, 276−6W single pair sums, and 3W−45 empty pair bins. Hence 15 ≤ W ≤ 24.

- No triple sums to zero.
- Exactly 4W triples sum to a column, by the four ways to remove a position from a weight-4 word.
- There are at most seven triples at each of the 276−3W occupied pair bins.
- At any other syndrome there are at most 16 triples. Each fixed position belongs to at most two such triples because the remaining pair has a prescribed sum. Divide 2 × 24 by three.

The total number of triples is therefore bounded by

> 4W + 7(276−3W) + 16(3W−45) = 1212 + 31W ≤ 1956 < 2024 = binom(24,3).

This rules out a 24-term decomposition, including any padded shorter one. The argument does not rule out 25. The sharper counts below are tabulated in `bound.csv`.

## Stronger count for repeated pair sums

If m(s) = 2, the two disjoint pairs I and J form one weight-4 word, with mask λ. Put P = ∑_{i∈I} Pᵢ. Then P and M(λ) + P both have rank two, since four terms form a shortest representation. Any triple summing to s is disjoint from both pairs. Joining the triple with I or with J gives two words of weight five, with masks μ and μ + λ respectively. Thus both masks are low and rank(M(μ) + P) ≤ 3. Fix the order I,J. The map from triples to μ is injective.

An exhaustive check gives **at most two** such μ for any low λ and admissible P. To reproduce it, factor M(λ) = UV by choosing four independent rows V and writing every row in that basis. Equality of ranks in M(λ) = P + (M(λ) + P) forces the column and row spaces of P inside those of M(λ), so P = UXV for a 4 by 4 matrix X. Multiplication by U and V preserves the rank of X and of I + X. Scan the 65,536 possible X and retain exactly the 560 with both ranks two. The verifier checks 226 × 560 splits and 3,528,000 candidate values of μ in total. This uses the full set of low masks even after an output quotient, hence is a valid upper bound there too.

At n = 24 this changes the triple bound to 1212 + 16W ≤ 1596. The earlier argument for rank 25 stands on its own without the split check.

## Every C-line quotient has rank at least 24

For n = 23 and dimension k = 15, there are 232 available bins and 253 pairs. For 7 ≤ W ≤ 23, the numbers of double, single, and empty pair bins are 3W, 253−6W, and 3W−21 respectively. The number of triples is at most

> 4W + 2(3W) + 7(253−6W) + 15(3W−21) = 1456 + 13W ≤ 1755 < 1771 = binom(23,3).

Here 15 = floor(2 × 23 / 3). The masks of any quotient occupy a hyperplane of the old mask space. Its minimum rank is at least four, and all incidence and split bounds continue to hold on subsets. This rules out cap 23 on every C-line quotient.
