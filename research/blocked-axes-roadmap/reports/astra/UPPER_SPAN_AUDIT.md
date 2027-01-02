# Local obstruction in the space of input products

The conclusion below concerns the three explicit dictionaries in the table. It is a computational result over the binary field. It does not bound the global rank from below. The C++ and Python enumeration is reproducible and has positive controls. It has no Lean formalization or Sudriter proof opcode.

## Statement

Write a decomposition as $T=\sum_{i=1}^n P_i\otimes c_i$ with $P_i=a_i b_i^t$. The listed $P_i$ are independent. Identify their span $E$ with $\mathbb F_2^n$ using this ordered basis. Let $W\subset E$ be the span of output slices of the target. For another decomposition of the same target, let $D$ be the span of its input products and set
$$
d(D,E)=\dim(D+E)-\dim E.
$$
This counts independent directions outside the reference span. It can differ from the number of terms changed.

**Result.** For each row, a decomposition of length at most $n$ satisfying $d(D,E)\le2$ has $D=E$ and length $n$. Thus any shorter witness, or any equal-length witness with a different input-product span, requires at least three new directions. A succession of moves that only temporarily adds one or two terms might still accumulate more directions. The result places no limit on such paths.

| Frozen input list | $n$ | Nonzero rank-one matrices in $E$ | Bases | Equal-factor edges | Smallest deficit | Extra terms to lift |
|---|---:|---:|---:|---:|---:|---:|
| [SS4](seeds/SS4.json) | 32 | 35 | 27 | 81 | 4 | — |
| [Projected Q1](seeds/Q1.json) | 31 | 34 | 27 | 81 | 3 | 1 |
| [Cold Q1](results/Q1-cold.json) | 31 | 46 | 135,184 | 983,088 | 2 | 2 |

Q1 denotes the quotient that deletes $E_{00}$, the least significant output bit. Within one row, all bases are connected under ordinary flips, ignoring term order. The extra cost is for lifts preserving a quotient dictionary and permitting added terms along the omitted line.

## Complete dictionary and equal-factor graph

For each of 1,023 nonzero vectors $a$, [dictionary.py](dictionary.py) computes the kernel in $b$ of the linear map $b\mapsto ab^t\bmod E$. Enumerating its nonzero elements gives the full set $P$ of available products with coordinates in $E$. Each unit vector belongs to $P$. The coefficient space $W$ has annihilator
$$
K=\{h\in\mathbb F_2^n:\bigoplus_{i:h_i=1} c_i=0\}.
$$
For each of the 65,535 nonzero masks $h$ in this 16-dimensional space, [census.py](census.py) evaluates
$$
\delta(h)= n-1-\dim\langle v\in P:h\cdot v=0\rangle.
$$
Projecting onto the support of $h$ removes all free unit pivots outside it. A proper subspace of $E$ spanned by rank-one matrices and containing $W$ could be enlarged using original units to a hyperplane with deficit zero. In any basis of $P$, two equal outputs would define a mask in $K$ supported on those two basis elements in the new coordinates. That hyperplane would have deficit at most one. Neither event can occur.

Flips on A or B apply elementary column additions to the input products. They preserve $E$. A flip on C requires an equality just excluded. The common-factor graph in a dictionary is therefore the graph of its bases, where a basis element $x$ may be replaced by $x+y$ for another basis element $y$ if $x+y\in P$. Over the binary field, two distinct rank-one matrices sum to a rank-one matrix precisely when an input factor agrees. [basis.cpp](basis.cpp) enumerates the independent subsets and visits every edge. For the cold quotient, 22 unit products are forced and 9 are selected from 24. See [the full histograms](results/basis.json).

For a lift, let $m$ be the missing slice of SS4. Any coefficients on the original products give the coset $m+E$. Its minimum matrix rank is the minimum additional cost. Both cosets exclude zero. Enumerating all nonzero $a$ and solving $ab^t=m\bmod E$ gives the unique pair $(3,13)$ for the projected quotient and no pair for the cold quotient. For the latter, $(3,9)$ and $(4,839)$ together realize the residual modulo $E$. The rank-two search could stop at this first match. The [32-term](witnesses/SS4-32-Q1-minlift.json) and [33-term](witnesses/SS4-33-Q1-cold-minlift.json) lifts passed both verifiers.

## Separation from the supplied projection families

[qgraph.py](qgraph.py) enumerated all 20,160 invertible binary 4 by 4 changes of basis. Conjugation of the missing line gave 120 trace-one rank-one directions. Each of the two supplied 32-term parents has a 27-state graph. For every direction, project all states. If no C label vanishes and no pair of C labels becomes equal anywhere, induction gives no extra moves or deletions. Otherwise enumerate the reachable projected graph, allowing pair merges. All resulting 31-term states had the same multiplicity pattern up to exchanging inputs. One input has three pairs, the other has no repeated factors, and all outputs are distinct. The cold state instead has two triples and a pair on one input and a pair on the other. The multiplicities are independent of the chosen invertible coordinates. More strongly, the component sizes differ. This comparison covers those fixtures, their conjugates, transpose with input exchange, and ordinary flips in the projected graph. See [line census](results/qgraph.json). Its first 30,000-state sample was superseded by the full basis count.

## One new direction

For $d=1$, extend any candidate span of dimension below $n$ to dimension $n$ by adjoining original unit products. This preserves $d$ and $W$. Every such span is a hyperplane in $E+\langle R\rangle$ for an exterior rank-one matrix $R$. Its normal restricts to a nonzero $h\in K$ on $E$. Exterior products are $R+v$, grouped by the common residue modulo $E$. All selected $v$ have one prescribed parity under $h$. Inside $E$, the candidate needs the old even products together with the differences of one such parity class to span $\ker h$. A singleton class cannot help because the original deficit is positive.

[cosets.cpp](cosets.cpp) sorts all $1,046,529=1023^2$ nonzero rank-one products by their full residue. [cosets.py](cosets.py) tests both parities for each possible mask. A coordinate missing from every nonunit product and every difference cannot occur in the support of a successful $h$. Otherwise the candidate lacks an even vector with a one there, since every nonzero $h$ has weight at least three. Restricting the kernel to the remaining coordinates is exact.

| Case | Repeated exterior classes | Masks after support test, with multiplicity | Successful spans |
|---|---:|---:|---:|
| [SS4](results/SS4-coset2.json) | 30,969 | 1,440 | 0 |
| [Projected Q1](results/Q1-coset2.json) | 30,005 | 1,233 | 0 |
| [Cold Q1](results/Q1-cold-coset2.json) | 31,781 | 33 | 0 |

## Two new directions

Again complete to dimension $n$ using original units. Now $D\cap E$ has dimension $n-2$. In the quotient by $E$, the only possible nonzero classes are $r,s,r+s$. For each class let $V_j$ be the span of all pairwise differences of its rank-one points. A missing or singleton class has $V_j=0$.

Differences within each selected class, old products in $D$, and at most one sum of representatives of all three classes generate $D\cap E$. This follows by cancellation of the two independent quotient labels. All vectors in the first two groups are already in $D\cap E$. Permitting every vector of $V_j$ lying in a tested space enlarges the choices and is safe for rejection.

Choose two original units complementary to $D\cap E$ in $E$. Their dual coordinate masks $h,k$ vanish on $D\cap E$ and belong to $K$. For each of $F=\ker h,\ker k,\ker h\cap\ker k$, with codimension $s_0$ in $E$, a necessary condition is
$$
\dim\left(\langle P\cap F\rangle+\sum_j (V_j\cap F)\right)\ \ge\ n-s_0-1.
$$
Indeed $F$ is generated by the intersection and the retained complementary units. The right side leaves room for the single ternary sum. Intersect each $V_j$ with the equations before dropping coordinates outside their union of supports. Those outside coordinates already have free unit pivots.

For one mask of weight $w\ge3$, at most one supported coordinate can be absent from every nonunit point and every $V_j$. If two are absent, all remaining generators on the support must also have even parity, giving rank at most $w-3$ instead of the required $w-2$. The trivial lower bound on the number of dimensions supplied by the $V_j$ gives the second early check in [two.cpp](two.cpp).

[two.py](two.py) canonicalizes the $V_j$. All unordered pairs of types, allowing zero and repetition, cover any case with at most two nonsingleton classes. For three nonsingletons the code takes **all** pairs of actual repeated residues and looks up their XOR. The short hash is an XOR-linear prefilter. A hit is compared using the complete 100-bit residue. The search for independent $h,k$ also checks their joint condition. The additional depth-three diagnostic is unnecessary for the statement here.

| Case | Repeated triples before grouping | Type pairs tested | Type triples tested | Surviving pairs + triples | Actual pairs for reconstruction | Label tests | New bases |
|---|---:|---:|---:|---:|---:|---:|---:|
| SS4 | 2,735,767 | 171,405 | 21,675 | 0 + 6 | 6 | 96 | 0 |
| Projected Q1 | 2,646,794 | 144,991 | 19,367 | 14 + 12 | 39 | 720 | 0 |
| Cold Q1 | 2,789,343 | 287,661 | 26,740 | 915 + 303 | 1,266 | 23,472 | 0 |

Every surviving type has at least two nonzero difference spaces. [reconstruct.py](reconstruct.py) recomputes feasible pairs of masks with separate Python elimination, restores actual classes, and finds any needed singleton by a full rank-one scan. For each $(h,k)$ there are 16 choices for the two-bit values on chosen representatives of $r$ and $s$. These determine the value on their sum. In the $n+2$ dimensional extension, collect all rank-one points obeying both linear equations and test their joint rank against $n$. Every test fell short.

See the [C++ run](logs/astra-r4c-299a13093884.txt) and reconstruction summaries for [SS4](results/SS4-double.json), [projected Q1](results/Q1-double.json) and [cold Q1](results/Q1-cold-double.json). As a positive control, [tiny.py](tiny.py) constructs 3 by 3 examples and checks the actual rank-one span and slice inclusion independently. All 177 equal-length and 135 shorter feasible type patterns across [80 cases](results/tiny.json) survived the necessary filter. These checks do not certify an unrestricted exclusion.
