# Common zeros and binary multiplication tensors

## Verdict

**NO-GO at both headline targets for the tested histogram relaxations.** The strongest combined tests admit exact rational points at 14 for SS3, 18 for ordinary 3 by 3 multiplication (MM3) and 23 for SS4. They also admit points at 21 for MM3 and 27 for SS4. The rank lower bounds proved here are respectively 14, 18 and 23. The intervals 21–23 for MM3 and 27–32 for SS4 are supplied benchmarks. The present lower bounds do not reprove their lower endpoints. The three upper endpoints 15, 23 and 32 are verified here by explicit decompositions.

The most informative counterexamples are actual binary spaces containing the required slices. At dimension 21 in MM3, the 34 Segre points span just 12 dimensions. At dimension 27 in SS4, 81 points again span just 12. Both spaces pass the strengthened single-pair histogram tests and the numerical quadratic Hilbert-function test. A test retaining the diagonal of the quadratic quotient rejects both. Whether every candidate at those dimensions fails the diagonal test remains **open**.

### Comparison

Numbers for LPs are first feasible integer lengths after all smaller relevant lengths have been excluded. Each number is both a proved lower bound and a barrier for that specific relaxation. The dimension of a slice space rules out smaller lengths than the start of its scan. For scalar inequalities the table gives the implied lower bound. For actual flattenings it gives the best measured lower bound and a separate dimensional ceiling.

| Test | SS3 | MM3 | SS4 | False cuts in controls | Verdict at the headline targets |
|---|---:|---:|---:|---:|---|
| AB Delsarte with a rank-one basis | 12 | 14 | 22 | 0 | NO-GO |
| AC or BC Delsarte with a rank-one basis | 11 | 14 | 20 | 0 | NO-GO |
| AB with coset separation | 13 | 14 | 22 | 0 | NO-GO |
| AB with splitting and compatible partners | 13 | 14 | 22 | 0 | NO-GO |
| AB with the pair matching inequality | 14 | 14 | 22 | 0 | NO-GO |
| Quadratic polar dimension inequality on AB | 14 | 14 | 22 | 0 | NO-GO |
| Binary weight LP on the output axis | 13 | 16 | 23 | 0 | NO-GO |
| Three pairs with shared weights, collisions and fiber inequalities | 14 | 16 | 23 | 0 | NO-GO |
| Joint matrix-rank and Hamming-weight LP on the output axis | 13 | 18 | 23 | 0 | NO-GO |
| Three pairs plus joint rank and weight | **14** | **18** | **23** | **0** | **NO-GO** |
| Koszul, measured / dimension ceiling | 10 / 12 | 15 / 17 | 18 / 23 | 0 | NO-GO |
| Divided-power hook, measured / dimension ceiling | 10 / 10 | 10 / 11 | 17 / 18 | 0 | NO-GO |
| Three-slice commutator | 9 | 14 | 15 | 0 | NO-GO |
| Quadratic diagonal on a specified space | rejects example | rejects example | rejects example | 0 | GO for screening, open globally |

The three-pair calculation improves on the original AB LP for all three benchmarks. Once the strongest individual tests are included, coupling alone adds no further unit. The first combined feasible point meets every listed linear cut simultaneously. The exact geometric closure condition is much stronger. These barriers apply only to the stated relaxations.

## 1. Objects, orientation and independent construction

Write \(N=ab\), \(c_0=\dim W\), \(D=W^\perp\). Coordinates are row-major. Symmetric coordinates run through the upper triangle in row-major order. Rust creates the coefficient of \((A_{ij},B_{jk},C_{ik})\) once for every \(i,j,k\), identifying reflected entries in each symmetric input. All coefficients are added by XOR. No decomposition enters this construction. The pair names AB, AC and BC always name the matrix axes, with the remaining axis supplying slices. The abbreviation MM3 stands for \(\langle3,3,3\rangle\).

In a minimal decomposition every pair of factors gives an independent list of simple matrices. A dependence permits one term to be eliminated by absorbing its remaining factor into the others. For one pair, a rank-one generated \(U\supset W\) gives a decomposition by expressing each slice in such a basis. For \(R\le r\le N\) this basis may be extended to size \(r\) using coordinate matrices. Thus the exact test is
\[
  K\subset D,\quad \dim K=N-r,\quad \langle K^\perp\cap\Sigma\rangle=K^\perp.
\]
In the coupled tests \(r\) is the putative **minimal** length. This ensures nonzero factors and pair independence on all axes. Every smaller length is separately excluded when claiming a lower bound. The selected \(r\) triples project to subsets of the three zero sets. Equality of each full zero set with its selected list would be false, as both symmetric witnesses show.

### Witness provenance and checks

The explicit binary forms in [data/laderman.txt](data/laderman.txt) implement [Laderman's 23 products](https://scispace.com/pdf/a-noncommutative-algorithm-for-multiplying-3-times-3-4ppkytcn0s.pdf). The integer coefficient tables for [SS3](https://github.com/khoruzhii/flip-cpd/blob/9eeb17f487f14103d7128cf290ae61535d8983b1/data/schemes_paper/ss-333-rank15-rec-0-0-0-z.txt) and [SS4](https://github.com/khoruzhii/flip-cpd/blob/9eeb17f487f14103d7128cf290ae61535d8983b1/data/schemes_paper/ss-444-rank32-rec-0-0-0-z.txt) accompany [Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786). Only the two coefficient tables are used. The crate reduces all multiplicities modulo two and checks the full tensor identity, nonzero factors and all three projected ranks from scratch. These are witness constructions from explicit formulas, with independent verification. They make no claim of an independent discovery of the decompositions.

## 2. Rank spectra

Use \(a\le b\) after transposing if necessary. For the binary Gaussian coefficient \({n\brack k}_2\), the implementation uses
\[
 P_j(i)=\sum_{\ell=0}^{j}(-1)^{j-\ell}
 2^{b\ell+\binom{j-\ell}{2}}
 {a-\ell\brack j-\ell}_2{a-i\brack\ell}_2.
\]
To derive it, sum the character of a rank-\(i\) matrix over matrices whose column space lies in a fixed \(\ell\)-space. The sum is \(2^{b\ell}\) when the character is trivial there and zero otherwise. There are \({a-i\brack\ell}_2\) such spaces. Möbius inversion on the binary subspace lattice gives the formula. Summing characters over \(U\) then yields \(A(K)=P A(U)/2^r\). Integer arithmetic checks \(P^2=2^{ab}I\) for each scheme used. Direct enumeration checks both directions on 24 pseudorandom spaces at **every dimension**, 240 pairs in 3 by 3 and 408 in 4 by 4, including the two endpoints.

### AB distributions

| \(j\) | SS3 \(A_j(D)\) | MM3 \(A_j(D)\) | SS4 \(A_j(D)\) |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 77 | 5145 | 2345 |
| 2 | 6370 | 38269294 | 7178878 |
| 3 | 630960 | 219658041848 | 108347130200 |
| 4 | 16679712 | 434567109884544 | 890372901632256 |
| 5 | 77566720 | 214041188166575616 | 1820275123284398592 |
| 6 | 39333888 | 24449958093256679424 | 888468751188746739712 |
| 7 | — | 603746750019185934336 | 100739850372091099217920 |
| 8 | — | 2727529050876212674560 | 2477805520125811809583104 |
| 9 | — | 1366426247906017148928 | 11171944619016607353536512 |
| 10 | — | — | 5591432834402763245879296 |

The direct AB slice distributions in increasing rank order are

- SS3 — \( (1,0,0,50,175,182,104) \).
- MM3 — \( (1,0,0,49,0,0,294,0,0,168) \).
- SS4 — \( (1,0,0,0,226,0,4145,6160,24892,20320,9792) \).

The kernel dimensions are 27, 72 and 84. On AC and BC the corresponding dimensions are 48, 72 and 150. The symmetric cases have side slice distributions \((1,0,0,7,0,28,28)\) and \((1,0,0,0,15,0,0,140,0,420,448)\). The three MM3 spectra coincide. Every coefficient for all nine pairs is in [ker_spectra.csv](ker_spectra.csv). Values larger than machine integers should be imported as text or arbitrary-precision integers.


## 3. Rank-one syzygies and shared hyperplanes

The independent incidence computation tests all nonzero input pairs, respectively \(63^2,511^2,1023^2\), against every defining slice. A pair is an edge exactly when its matrix product \(XY\) vanishes. For ordinary multiplication the neighborhood consists of nonzero matrices with image in \(\ker X\), of size \(2^{n(n-\operatorname{rk}X)}-1\). For symmetric multiplication the size is \(2^{k(k+1)/2}-1\), where \(k=n-\operatorname{rk}X\), by congruence. This counts all binary input matrices, including matrices of internal rank greater than one. The external syzygy \(X\otimes Y\) always has rank one.

The natural ordered symmetry group used for MM3 acts by \(X\mapsto P X Q^{-1},Y\mapsto Q Y R^{-1}\). In the symmetric problems it acts by \(X\mapsto G X G^t,Y\mapsto G^{-t}Y G^{-1}\). Elementary binary transvections generate these groups. Orbit enumeration closes under all generators. The optional interchange of inputs with transposition of the product is excluded from these ordered orbit counts.

| AB quantity | SS3 | MM3 | SS4 |
|---|---:|---:|---:|
| Edges, agreeing with the transform | 77 | 5145 | 2345 |
| Dimension of their span \(S\) | 21 | 72 | 76 |
| Ordered orbits | 5 | 3 | 11 |
| \(\dim S^\perp\) | 15 | 9 | 24 |
| Segre points in \(S^\perp\) | 21 | 0 | 0 |
| Target \(r\) | 14 | 21 | 27 |
| Upper bound on retained edges | 70 | 3917 | 1969 |
| Upper bound on their span at this \(r\) | 20 | 60 | 72 |
| Witness retained edges / span | 77 / 21 | 1196 / 58 | 1356 / 65 |

MM3 orbit sizes are 1029, 2058 and 2058 for internal ranks \((1,1),(1,2),(2,1)\). SS4 has one orbit of size 35, five of size 105, three of size 315 and two of size 420. The representatives and separate span dimensions are in [orbits.csv](orbits.csv). Higher-rank syzygies are necessary to generate the full SS4 kernel. The witness kernel has dimension 68 and its edges span 65. In contrast, the 58-dimensional Laderman kernel is generated by its edges.

### Bounding independent retained edges

Restrict each \(p\in\Sigma\) to \(S\), viewed as a functional on \(S\). Let \(z_0\) be the zero-fiber size and \(m_0\) the largest nonzero-fiber size. If \(U\) has restriction rank \(h\), a necessary count and a span bound are
\[
 r\le z_0+(2^h-1)m_0,\qquad
 \dim\langle K\cap\Sigma^*\rangle\le\min(N-r,\dim S-h).
\]
Here \(\Sigma^*\) denotes the simple covectors. Reduction modulo \(S^\perp\) gives \((z_0,m_0)=(21,8),(0,1),(0,2)\). For SS4, exactly 315 nonzero fibers have multiplicity two, so \(h\ge4\) at 27. The raw counting bound in [syzygies.csv](syzygies.csv) for SS3 is 21. At 14 it improves to 20 because retaining all 21 independent edges would force \(U\subset S^\perp\). The latter is the 15-dimensional witness space. Of its 63 hyperplanes containing \(W\), 42 have 9 Segre points and 21 have 13. None reaches 14. These computations give necessary caps. Exact maxima over all hypothetical minimal decompositions at the target ranks remain unknown.

### Bounding the number of retained edges

For an edge \(e=x^*\otimes y^*\), its zero locus is the union of the two indicated hyperplanes in the two factors. Write \(E(p)\) for the edges that evaluate to one on \(p\). The least single-point losses are 0, 672 and 200 on AB. For a stronger bound, fix one point \(p\) of a putative basis. With loss budget \(L\) all its partners lie in
\[
 \mathcal P_L(p)=\{q\in\Sigma:\ |E(p)\cup E(q)|\le L\}.
\]
Their span must have dimension at least \(r\) and contain \(W\). The program minimizes the first successful \(L\) over orbit representatives for \(p\). The SS3 hyperplane argument permits requiring a point of positive loss at 14. The resulting lower bounds on loss are 7, 1228 and 376. The Walsh transform in this step simply counts hits on the remaining edges for every right factor at once. There is no assumption that all compatible partners can coexist. This distinction makes the bound safe.

## 4. Delsarte LP, cosets and collisions

The variables \(u_i\ge0\) satisfy
\[
 u_0=1,\quad \sum u_i=2^r,\quad u_i\ge A_i(W),\quad
 0\le(Pu)_j\le 2^r A_j(D),\quad
 \sum_{i=1}^k u_i\ge \sum_{s=1}^k {r\choose s}.
\]
The last cut counts independent basis subset sums. For \(k<d_{\min}(W)\) all these sums are outside \(W\). The character identity below already forces \(u_1=|Z|\) for an actual space. In the LP the rank-one condition is \(u_1\ge r\).

Let \(F_k\) be the number of slice matrices of rank at most \(k\), and \(l_k,h_k\) the minimum and maximum prefix count of rank at most \(k\) in \(p+W\) over all simple \(p\). [cosets.csv](cosets.csv) records the exact extrema. For each fixed left vector \(a\), restrict the row map of \(w\) to \(a^\perp\). If its image is \(L\), the rank of \(w+a\otimes b\) is \(\dim L\) plus the indicator that \(b\) lies outside the affine translate of \(L\) given by one complementary row. This computes all counts by summing indicators of affine spaces. The symmetric and ordinary group actions reduce the left vectors to orbit representatives.

If \(d_{\min}\ge3\), each rank-one point lies in a distinct nonzero coset. If \(d_{\min}\ge4\), the \(r-1\) pairs using one fixed basis index occupy distinct further cosets. Put \(s=r-1\) in the latter case and 0 otherwise. One obtains
\[
 u_1+s\le 2^{r-c_0}-1,\qquad
 F_k+u_1 l_k+s F_{k-2}\le\sum_{i=0}^k u_i
 \le F_k+u_1 h_k+(2^{r-c_0}-1-u_1)2^{c_0}.
\]
Negative subscripts mean zero. The term \(F_{k-2}\) uses the rank triangle inequality. The splitting step adds the caps of Section 3 on \((Pu)_1/2^r\).

Two basis pairs in the same coset cannot share an index, since their difference would have rank at most two in \(W\). Thus each coset has a matching of size at most \(m=\lfloor r/2\rfloor\). A rank-one coset has at most \(\min(m,h_2)\) basis pairs. Consequently
\[
 {r\choose2}+(m-\min(m,h_2))u_1\le (2^{r-c_0}-1)m .
\]
For SS3 at 13, \(h_2=5\), so \(78+u_1\le90\) contradicts \(u_1\ge13\). The two multipliers in the stored certificate are both 1. This is a genuine gain over the coset test alone.

### Bias and the zero-edge experiment

Summing the additive character of a rank-\(t\) form over all input pairs gives \(2^{a+b-t}\). Removing pairs with a zero factor subtracts \(2^a+2^b-1\). Averaging over \(K\) projects onto common zeros, giving
\[
 |Z|+2^a+2^b-1=2^{r-N+a+b}\sum_t A_t(K)2^{-t}.
\]
The forced **mean** of \(2^{-\operatorname{rank}}\) is at least \((2^a+2^b-1+r)/2^{a+b}\). The minima at the three targets are \(141/4096,\ 261/65536,\ 1037/524288\). This is an exact minimum for the strengthened single-pair LP. In each case a feasible point even has \(u_1=r\) and \(A_1(K)=0\). The bias need not be paid by rank-one syzygies in this relaxation.

For a uniform \((N-r)\)-space in \(D\), every nonzero vector survives with probability \((2^{N-r}-1)/(2^{N-c_0}-1)\). Thus every expected positive-rank count follows by multiplying \(A_t(D)\) by this factor. With \(z_W=A_1(W)\),
\[
 \mathbb E|Z|=z_W+(|\Sigma|-z_W)\frac{2^{r-c_0}-1}{2^{N-c_0}-1}.
\]
The exact forced excess in the mean is \((r-\mathbb E|Z|)/2^{a+b}\), and multiplying by \(2^{N-r}\) gives the excess in the sum. [bias.csv](bias.csv) and [random_expectation.csv](random_expectation.csv) give the rational values at both comparison lengths.

| Tensor | Witness length | Actual zeros | Expected random zeros at that length | Actual \(A_1(K)\) | Expected random \(A_1(K)\) | Actual \(A_2(K)\) |
|---|---:|---:|---:|---:|---:|---:|
| SS3 | 15 | 21 | \(1.86\cdot10^{-3}\) | 77 | 1.20 | 2422 |
| MM3 | 23 | 23 | \(9.06\cdot10^{-13}\) | 1196 | 0.314 | 705781 |
| SS4 | 32 | 35 | \(3.55\cdot10^{-15}\) | 1356 | 0.0358 | 811483 |

The decimals summarize exact expectations. [witness_spectra.csv](witness_spectra.csv) includes the transform of every witness, including an exhaustive enumeration of all \(2^{32}\) elements for SS4. [test_spectra.csv](test_spectra.csv) includes actual pseudorandom spaces at both sizes. The samples illustrate the expectation and have no evidentiary role in a cut.

The exact LP vectors are in [lp_spectra.csv](lp_spectra.csv). In the zero-edge experiment MM3 at 21 admits the integral \(U\) vector
\((1,21,1491,49,5985,74319,294,116280,243528,1655184)\).
Its dual starts with \((1,0,947278,1322082059)\) and is integral throughout. SS4 at 27 admits
\((1,27,351,2925,17550,372595,4145,3083213,24892,99235419,31476610)\).
Its dual begins with \((1,0,81562621/128)\). These are formal distributions. The examples below remove even the objection that a formal enumerator might lack a binary realization.


## 5. Coupling three axes

### A weight code from each factor list

For a minimal decomposition write \(L_A(x)=(x(a_i))_{i=1}^r\). The image code has dimension equal to the A flattening rank. Indeed, the \(b_i\otimes c_i\) are independent. If the slice rank is \(\rho(x)\), then \(\operatorname{wt}L_A(x)\ge\rho(x)\). Write \(H_w\) for the codeword counts, with duplicate preimages removed. The LP fixes \(H_0=1\), the size, and domination of cumulative weights by cumulative slice ranks. Its binary Krawtchouk transform is nonnegative, with weight-one dual count zero because every column is used. At length 22 the SS4 output code already violates this LP. The full integer separating vector is stored under **SS4.AB.weights.22**.

The weight-two dual count \(D_A=2^{-\dim L_A}\sum_w H_w K_2(w)\) counts equal column pairs among the \(a_i\). A sum of two independent simple matrices has rank one exactly when one factor coincides. All basis pair sums are distinct and differ from the basis points. Thus
\[
 u^{AB}_1\ge r+D_A+D_B,\qquad
 u^{AB}_2\ge {r\choose2}-D_A-D_B .
\]
The same \(D_A\) occurs on AC. These equations already correlate two projections.

### Shared hyperplane fibers

For nonzero \(x\in A^*\) put \(w_x=\operatorname{wt}L_A(x)\). Let \(h_B,h_C\) be the ranks of the lists of active B and C columns. Factoring the slice through the \(w_x\) active indices and applying the rank inequality for a matrix product gives
\[
 \rho\le h_B,h_C\le w_x,\qquad h_B+h_C\le w_x+\rho .
\]
The number of AB edges in \(K\) above \(x\) is \(2^{b-h_B}-1\), with the corresponding AC formula using \(c,h_C\). In particular one lower bound is the sum of \(\max(2^{b-w_x}-1,0)\) over nonzero \(x\). The code handles non-concise controls by restoring the uniform preimage multiplicity.

For a nonnegative weighted sum of the two numbers of lost edges, start each fiber at \(h_B=h_C=\rho\). The increments \(h_B-\rho,h_C-\rho\) have a common total budget \(r2^{a-1}-\sum_x\rho(x)\). Their successive gains are the decreasing powers \(2^{b-\rho-1},2^{b-\rho-2},\ldots,1\) and their C analogues, scaled by the two weights. Taking the largest gains globally within the budget gives a valid upper bound on the loss. We use both orders of the ratios 0, 1, 2, 4, 16 and 64, repeating this for each axis.

### Joint rank and weight on the output space

A stronger projection preserves the matrix rank of the **argument** of the slice map, distinct from the rank of the resulting slice. Reshape an output covector \(z\) into an \(n\) by \(n\) matrix. Put
\[
 B_{i,w}=\#\{z:\operatorname{rank}z=i,\ \operatorname{wt}L_C(z)=w\}.
\]
The product of the two character tables diagonalizes the graph of \(L_C\). Its dual is \(\{(L_C^*v,v)\}\). Thus the array
\[
 B'_{j,s}=2^{-n^2}\sum_{i,w}P_j(i)K_s(w)B_{i,w},
 \qquad K_s(w)=\sum_k(-1)^k{w\choose k}{r-w\choose s-k}
\]
is nonnegative. It satisfies \(B'_{0,1}=0\). For each \(i\) the total is known and every weight prefix is bounded by the count of arguments in that class with slice rank at most the prefix index. This includes indices inside a gap of the slice spectrum.

Two additional inequalities are useful.

1. \(B'_{j,1}\) counts rank-\(j\) output factors. Reshaping the original tensor with one output matrix index on each side makes a single term contribute rank \(\operatorname{rank}c_i\). Hence \(\sum_j jB'_{j,1}\) dominates both reshaped flattening ranks.
2. Partition the invertible arguments into nonzero parts of binary \(n\)-spaces by multiplying each row by a common element of \(\mathbb F_{2^n}\). The code verifies dimensions through the full list of nonzero combinations, disjointness and invertibility. On one such space let \(d\) be the minimum nonzero slice rank. For \(d>0\) the restricted code is injective. Its active length is at least \(\sum_{j=0}^{n-1}\lceil d/2^j\rceil\). To see this binary Griesmer bound, remove the support of a minimum word of weight \(d'\ge d\). The residual code loses exactly one dimension and has distance at least \(\lceil d'/2\rceil\), by comparing each word with its translate by that word. Iterate. An additional length bound is the sum of slice ranks divided by \(2^{n-1}\), rounded up, since each active column has that many hits. For \(d=0\) the first bound contributes zero. Summing the resulting support bounds times \(2^{n-1}\) over the partition lower-bounds \(\sum_w wB_{n,w}\).

**A short proof of MM3 at least 18.** There are 24 groups of seven invertible arguments, each requiring length at least \(9+5+3=17\). If the length were 17, the total weight over invertibles would be at least \(24\cdot4\cdot17=1632\). A nonzero column of matrix rank 1, 2 or 3 hits respectively 96, 80 or 88 invertibles, by the rank character table. The upper bound \(17\cdot96=1632\) forces every column to have rank one. The larger reshaped flattening has rank 27, a contradiction. Shorter lengths are excluded by the same restricted distance bound. The exact product LP certificate at 17 has six nonzero row multipliers, listed in [certificates.txt](certificates.txt) under **MM3.AB.product.17**.

For the combined feasibility test, pin the weight marginal to an exact product-LP point and solve the remaining inequalities. For MM3 we can use that same marginal on all three axes. For SS3 and SS4 the extra product constraints apply to C and the two other marginal codes remain free. A feasible pinned solution proves feasibility of the unpinned joint relaxation. An infeasible pin alone would prove nothing about that relaxation. The five successful pins are SS3 at 14, MM3 at 18 and 21, SS4 at 23 and 27. For instance, the pinned AB values of \((u_1,A_1(K))\) are \((10845/511,3917)\) at MM3 length 21 and \((405906288318823/1202912020086,1969)\) at SS4 length 27. These pins do not assert that a common list of triples has been found.

## 6. The quadratic ideal as a test of a specified space

Work in the ring of binary functions on nonzero Segre pairs. The span of coordinate products has dimension \(E=\binom{a+1}{2}\binom{b+1}{2}\). Repeated indices represent linear functions since bits square to themselves. The indicated monomials are independent by square-free normal form, extending by zero on the two zero-factor sets. Put \(H_2=E-\dim(K V^*)\). The implementation computes this by explicitly forming all products of basis equations with coordinate functions.

Here is an independent, more informative computation. Let \(Q(v)\) be the vector of all two-by-two minors and \(P(x,y)=Q(x+y)+Q(x)+Q(y)\) its polar map. For a basis \(u_i\) of \(U\), set
\[
 L_U=\langle P(u_i,u_j): i<j\rangle,\qquad
 M_U=L_U+\langle Q(u_i)\rangle .
\]
The quotient of formal quadratic products on the \(r\) remaining coordinates has precisely the minor relations. Indeed the kernel of multiplication of ambient coordinates is generated by interchanging the two column indices, exactly the minor relations. Equivalently, the dual consists of symmetric coefficient matrices supported on \(U\) with all minor pairings zero. This proves
\[
 H_2=\binom{r+1}{2}-\dim M_U,\qquad
 d_{\rm diag}=r-\dim(M_U/L_U).
\]
In the second formula, the off-diagonal entries absorb exactly \(L_U\). A point \(p\in Z\) with coordinates \(v\) in the chosen basis gives the feasible symmetric matrix \(vv^t\) whose diagonal is \(v\). Consequently
\[
 \dim\langle Z\rangle\le d_{\rm diag}\le\min(r,H_2).
\]
Both implementations agree for all displayed spaces and the controls. The large SS4 product matrix has at most 10,000 rows and 3,025 columns. The alternative calculation needs just 2,025 minor coordinates and \(\binom{r+1}{2}\) rows.

### A bound independent of the extension

Let \(g\) be the dimension contributed by \(Q(W)\) modulo the whole span \(P(W,V)\). For a Segre-generated \(U\), the image of \(Q(U)\) lies in \(L_U\) by expansion in a simple basis. Modulo \(P(W,V)\) only pairs of the \(r-c_0\) complementary basis elements can contribute. Hence
\[
 g\le\binom{r-c_0}{2}.
\]
The measured \(g\)'s are 8, 9 and 15, implying 14, 14 and 22. This improves the base AB LP for SS3. The scalar inequality reaches its numerical limit at these values. The test on the full diagonal is substantially more selective on individual spaces.

### Explicit counterexamples to scalar tests

| Tensor and space | Dimension | Zeros | Span | \(H_2\) | \(d_{\rm diag}\) | Retained edges / span |
|---|---:|---:|---:|---:|---:|---:|
| SS3 witness | 15 | 21 | 15 | 21 | 15 | 77 / 21 |
| SS3 example | 14 | 17 | 6 | 18 | 7 | 49 / 16 |
| MM3 witness | 23 | 23 | 23 | 23 | 23 | 1196 / 58 |
| MM3 example | 21 | 34 | 12 | 27 | 12 | 305 / 60 |
| SS4 witness | 32 | 35 | 32 | 38 | 32 | 1356 / 65 |
| SS4 example | 27 | 81 | 12 | 56 | 13 | 1301 / 64 |

All examples are actual spaces containing \(W\). For SS4 add coordinate matrices \(E_{ij}\), with zero-based row \(i=0,1,2,3\) and columns starting at 3 and decreasing for respectively \(4,4,3,1\) entries. Their span together with \(W\) has dimension 27. SS3 uses \(3,2,1\) entries starting at column 2. MM3 starts with consecutive runs of lengths \(4,2,1,1,1\) in successive rows, with the column index continuing cyclically between runs. Independent pseudorandom directions complete the space to dimension 21. Exact hexadecimal bases are in [data/MM3_box.txt](data/MM3_box.txt), [data/SS4_box.txt](data/SS4_box.txt) and [data/SS3_box.txt](data/SS3_box.txt), with bit \(ib+j\) representing coordinate \((i,j)\).

The MM3 and SS4 examples satisfy every strengthened AB histogram row, including the edge cap. The SS3 example fails the basis prefix at rank two. It illustrates the gap between \(H_2\) and the diagonal test only. The joint LP points and these concrete AB spaces are different witnesses to different limitations. No extension of these examples to three consistent pairs is claimed.

The obstruction has a direct linear interpretation. A combination of minors whose polar vanishes on \(U\) restricts to a binary linear functional there. If it is nonzero it cuts down the span of every common zero. This yields 9 independent lost dimensions in the MM3 example and 14 in SS4. SS4 still has one more missing dimension after the diagonal test, demonstrating that its upper bound on the true span can be strict.


## 7. Flattening calibration

For wedge dimension \(d\), exterior index \(p\), and remaining dimensions \(b,c\), the map sends \(\bigwedge^p\mathbb F_2^d\otimes B^*\) to \(\bigwedge^{p+1}\mathbb F_2^d\otimes C\). A nonzero projected simple term has rank \(\binom{d-1}p\). Consequently the exact size ceiling is
\[
 \left\lceil\frac{\min\{b\binom dp,c\binom d{p+1}\}}{\binom{d-1}p}\right\rceil .
\]
All modes, all \(1\le d\le a\) and all \(0\le p<d\) are included for coordinate projections. Additional seeded mixed projections are tested for \(d\le10\) when the size bound can still match the running best. Large output wedges are split by multidegree. For symmetric inputs give \(A_{ij},B_{jk},C_{ik}\) respective degrees \(e_i+e_j,e_j+e_k,e_i-e_k\). Every nonzero entry preserves total degree. MM3 uses an independent middle-index degree. The code checks the degree of every nonzero entry before block elimination.

The second family uses the hook quotient
\[
 \Gamma^2 V\longrightarrow (V\otimes\Gamma^2 V)/\Gamma^3 V,\qquad v\longmapsto x\otimes v .
\]
Divided powers here are symmetric invariant tensors. A fully symmetric \(x\otimes v\) for \(x\ne0\) forces \(v\) proportional to \(x\otimes x\), by taking \(x\) to the first coordinate vector. With \(m=\binom{d+1}2\), the simple rank is \(m-1\) and the ceiling is
\(\lceil\min(bm,c(dm-\binom{d+2}3))/(m-1)\rceil\).
Both orientations and all \(d\ge2\) up to the chosen dimension are computed. No division by a factorial is used.

| Family | SS3 full / restricted | MM3 full / restricted | SS4 full / restricted |
|---|---:|---:|---:|
| Koszul dimension ceiling | 12 / 12 | 17 / 17 | 23 / 23 |
| Best Koszul evaluation | 10 / 10 | 14 / 15 | 18 / 18 |
| Hook dimension ceiling | 10 / 10 | 10 / 11 | 17 / 18 |
| Best hook evaluation | 10 / 10 | 10 / 10 | 17 / 17 |

Here restricted includes the full dimension. The size ceilings are exhaustive in these two families. The measured maxima concern the projections actually evaluated. For an invertible first slice, the three-slice \(p=1\) Koszul rank is \(2a+\operatorname{rk}[YX^{-1},ZX^{-1}]\) by block elimination. The commutator ranks 6, 9 and 10 give bounds 9, 14 and 15. Direct block ranks agree even in characteristic two, where subtraction becomes addition. [flattenings.csv](flattenings.csv) contains individual matrix ranks, sizes and simple ranks.

A broader limitation covers linear substitutions on one mode with simple rank equal to generic rank \(k\) over an extension field. Put a generic image in block form with an identity block of size \(k\). The coefficients of the linear terms in the \((k+1)\)-minors force the complementary block of every image to vanish. The induced block matrix on a tensor then has rank at most \(k(b+c)\), by covering it with the first block rows and columns. The resulting ceilings, maximized over orientations, are 15, 18 and 26 respectively. This coarse bound covers ordinary constant-rank single-mode Young substitutions. It makes no claim about arbitrary many-mode constructions or maps whose rank on binary points is smaller than generic rank.

## 8. Verification and reproduction

### Exact linear programming

The standalone crate uses Rust with arbitrary-precision integers. The feasibility routine is fraction-free dual simplex with zero objective. The verifier reconstructs the inequalities from the tensors and checks only integer products and comparisons. It does not need a simplex tableau. For \(Ax\le b,\ x\ge0\), a primal file entry gives nonnegative numerators and a positive common denominator \(d\), checked by \(Ax_{\rm num}\le db\). A dual entry gives \(y\ge0\), checked by \(y^t A\ge0,\ y^t b<0\). The latter is a Farkas contradiction. No floating-point tolerance or numerical LP library enters the proof.

[certificates.txt](certificates.txt) has one line per model instance. The fields give the identifier, P or D, the denominator and sparse zero-based index/value pairs. Missing entries mean zero. [lp_bounds.csv](lp_bounds.csv) names the nonzero dual rows. [lp_spectra.csv](lp_spectra.csv) gives both sides of each feasible histogram transform. The full run independently replayed **307 dual and 413 primal certificates**. The first solved product point can be extended by one bit by averaging over nonzero linear forms. For nonzero arguments the weight increases with probability \(2^{d-1}/(2^d-1)\), where \(d\) is the argument dimension. The implementation verifies the resulting array against every inequality at each new length.

### Soundness gate

For each format the binary tensor space is a Cayley graph whose generators are all nonzero simple triples. BFS from zero therefore gives exact rank. An independent check verifies the distance inequality on every edge and recovers shortest decompositions on the tested states. The generator expansion is exhaustively checked against each tensor. The tests plug the resulting exact enumerators into the inequalities, which is stronger than relying on an LP routine to accept the instance.

| Format | BFS states | Tensors tested | Maximum distance | False cuts |
|---|---:|---:|---:|---:|
| \(2\times2\times2\) | 256 | 256 | 3 | 0 |
| \(2\times2\times3\) | 4096 | 4096 | 3 | 0 |
| \(3\times3\times2\) | 262144 | 4096 | 5 | 0 |

All three pair orientations are checked. The product test pads the control argument to four bits and uses a two-by-two matrix, repeating slice ranks for the unused bits. The anchor test skips rank zero, where no distinguished term exists. The extra SS3 hyperplane exclusion is checked exhaustively on its own 63 hyperplanes. The control sample uses a deterministic shuffle without replacement. [bfs_soundness.csv](bfs_soundness.csv) distinguishes per-pair counts from per-tensor counts. These checks complement the proofs and cannot prove a conjectural cut.

### Running the crate

Use a 64-bit Rust toolchain supporting edition 2024. The recorded run used rustc 1.99.1. From the directory containing this report run

~~~sh
./reproduce.sh verify
./reproduce.sh controls
./reproduce.sh full
~~~

The first command checks the supplied certificates without solving. The second runs BFS. The last regenerates all computational tables and certificates, including the full SS4 witness count, and replays the certificates. All build output, temporary data and Cargo downloads are directed inside this directory. The supplied archive contains the locked dependency cache. The script first attempts an offline build. The full count uses up to 24 worker threads. A reference run is recorded in [reproduction.log](reproduction.log). All pseudorandom choices are fixed in the Rust source.

## 9. What remains open

The sharpest next question from these experiments is whether one can bound the **diagonal image uniformly** over extensions of \(W\). For MM3 one would want to force \(\dim M_U>\dim L_U\) at \(r=21\), or rule out the remaining spaces by compatibility across the three axes. For SS4 the corresponding test is at 27. The existing scalar polar inequality replaces the unknown \(P(W,U)\) by all of \(P(W,V)\) and bounds the rest just by a binomial coefficient. Both choices discard how the same extra directions must simultaneously account for the missing diagonal classes.

A concrete next calculation is to keep the spaces of alternating forms annihilating \(P(W,U)\) together with the restrictions of their quadratic forms to \(W\). Any such form that also annihilates the complementary polar pairs must have zero diagonal on all of \(U\). Track the dimension of the surviving diagonal image by orbit of the extension directions and intersect this condition with the shared active-column inequalities. A way to falsify the proposed approach would be an extension at the target with full diagonal image and deficient true span. None of the explicit target examples here has full diagonal image. There is no proof that all target extensions fail it. There is consequently no new threshold certificate or corresponding Lean formalization claim.


### File index

- [LP decisions](lp_bounds.csv), [certificate vectors](certificates.txt) and [primal and transformed spectra](lp_spectra.csv) give the optimization evidence.
- [Kernel spectra](ker_spectra.csv), [incidence summary](syzygies.csv), [orbit decomposition](orbits.csv) and [coset counts](cosets.csv) give the finite geometry inputs.
- [Witness spectra](witness_spectra.csv), [sample and example spectra](test_spectra.csv), [bias](bias.csv), [random expectations](random_expectation.csv) and [quadratic dimensions](quadratic.csv) compare realizable spaces with the relaxations.
- [Flattening sizes and ranks](flattenings.csv), [flattening summary](flattening_bounds.csv), [BFS results](bfs_soundness.csv) and [reproduction script](reproduce.sh) document the checks.
