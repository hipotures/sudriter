# ASTRA Round 4B | Projection bounds for binary tensor rank

**Research GO for MM444 ≥ 39, MM555 ≥ 59 and MM355 ≥ 46.** The same rules give **MM445 ≥ 45** and **MM455 ≥ 53**. These are lower bounds on ordinary tensor rank over $\mathbb F_2$. Each exclusion replays from a separate raw tensor, caller cap and small certificate. The mathematical arguments below and in [the moving-products appendix](BASE_LEMMAS.md) are the proof obligations for the checker.

**NO-GO at 32 for MM344, 39 for MM345, 32 for MM245 and 21 for MM333.** OPEN means the necessary conditions admit possibilities. No shorter algorithm follows. The MM333 to MM334 implication remains conditional. I recommend independent mathematical review before promoting either new rule to a production opcode. Lean checked five conditional arithmetic theorems. The geometry and the full decoder-to-rank implication remain to be formalized.

| Tensor | Caps excluded here | Next tested OPEN | Lower bound in this replay | Supplied upper length |
|---|---|---|---:|---:|
| $4\times4\times4$ | 36, 37, 38 | 39 | **39** | 47 |
| $5\times5\times5$ | 55, 56, 57, 58 | 59 | **59** | 96 |
| $3\times5\times5$ | 44, 45 | 46 | **46** | 58 |
| $4\times4\times5$ | 43, 44 | 45 | **45** | 63 |
| $4\times5\times5$ | 49, 50, 51, 52 | 53 | **53** | 76 |
| $3\times4\times4$ | 31 | 32 | 32 | 38 |
| $3\times4\times5$ | 38 | 39 | 39 | 47 |
| $2\times4\times5$ | 31 | 32 | 32 | 33 |
| $3\times3\times3$ | 19 | 20, 21 | 20 | 23 |
| $3\times3\times4$ | 25 | 26 | 26 | 29 |

The lower column reports only this package. In particular it omits the prior separate output-transfer improvement for MM333 and the graph-dependent child for MM334. Numerical examples are named for convenience. Neither a tensor identifier nor a named bound occurs in the decision path.

## 1. What changes the answer

* **Full rectangles.** Compare all $v$ transferred copies of the output conductor to the same moving product space. An incidence bound on a product of projective spaces, a support argument at minimal growth, a two-row quotient bound and a singular matrix pencil close MM355. The last five profiles all have $z\ge2$. The singular pencil alone kills this entire remainder.
* **Arbitrary test spaces.** A neighbor of a rank-one test can be an unknown binary subspace $S$ of a matrix space. A moving chart on $\ker(\theta^t|_S)$ supplies a lower bound depending only on the repetition count, two joint supports and $\dim S$. One missing equation admits a further support bound. These steps remove the need for any classification of the subspaces.
* **Deleting terms on two sides.** For a disjoint test space, quotient out independent projected labels in both remaining factors. The exact support lost by deleting positions is controlled by smaller instances of the arbitrary-subspace bound. Iterating this argument forces large binary weights. A first moment suffices for MM555. The second moment closes MM444 even in the simpler one-sided version.

The starting point for the disjoint-support count and a single outside pivot is [Peiwei Wu and Qian Peng, *Lower bounds of 32 and 39 for binary matrix multiplication*, Lemma 3.1 and §5](https://hexagonmath.org/pdf/2612.00461v1). That work already gives 39 for the four-square instance. The comparison here is with the supplied Opcode 44 capability. I make no claim of worldwide priority. No external orbit list, rank table, graph, line enumeration, numerical optimizer or web result enters replay.

### 1.1. Exact Opcode 44 census

[The complete pre-improvement inventory](inventory.json) stores every $(q,\rho,p,z,f,e)$ under `left`, keyed by `n-t-v-r`. These counts use the indicated orientation. I reconstructed the integer part in [old.py](old.py) and [inventory.py](inventory.py), including the two-sided point flip, both transfer dimensions, binary shadow and the original $J\ge n-1$ cone trigger. I disabled lineproof and graph delegation and enumerated the whole list, including lists above 4,096. Children start at flattening and improve by the same rule over all admissible orientations in increasing dependency order. A cap cannot be used as its own child. Other independent opcodes are outside this baseline.

| Chart $(n,t,v)$ | Cap | $J$ | Opcode 44 survivors | With cone at $J\ge1$ | With new diagnostic cuts |
|---|---:|---:|---:|---:|---:|
| 4,4,3 | 37 | 2 | 664 | 442 | 47 |
| 4,4,3 | 38 | 2 | 3,005 | 2,477 | 537 |
| 5,5,4 | 56 | 4 | 220 | 220 | 50 |
| 5,5,4 | 57 | 4 | 1,886 | 1,886 | 600 |
| 5,5,4 | 58 | 4 | 7,048 | 7,048 | 2,609 |
| 4,4,2 | 32 | 0 | 743 | 743 | 349 |
| 4,5,2 | 39 | 0 | 950 | 950 | 426 |
| 5,5,2 | 45 | 3 | 98 | 98 | **0** |
| 4,5,1 | 32 | 0 | 75 | 75 | 75 |
| 3,3,2 | 21 | 0 | 286 | 286 | 227 |
| 3,4,2 | 26 | 0 | 58 | 58 | 31 |

[The feedback file](feedback.json) records the exact last column, the first rejecting rule and every child cost. The four-square chart already uses $32,26,16$. The five-square chart uses $50,45,38,25$ before this round and $53,46,38,25$ afterwards. Both sides of these square charts have the same prices. This improvement leaves $J=4$ on the five-square chart. Deleting a single side of a five-square gives $4,5,5$, so the new four-square bound can enter only by further restriction or another orientation. A four-square cannot be a strict child of itself. On the square targets the conductor census alone still admits many rows, including rows with $f=e=0$.

The diagnostic pass uses additional necessary tests from §8. The implementation that decides certificates is deliberately separable from that pass. Its full-chart loop uses a lower envelope in $p$ and only the filters proved in §§2–4 and the appendix. It never trusts a census, an earlier verdict or any entry in a JSON results file.

## 2. Universal input reduction

Permute the three factors, interpreting two as inputs to a bilinear map $T$ and the third as outputs. The witness gives independent masks $a_{\lambda i}$ and $b_{\lambda j}$ on the respective inputs, with $P$ blocks of widths $x,z$. Put $C_{ij}=T(a_{0i},b_{0j})$ and compute

$$
 X=\langle T(a_{\lambda i},b_{\mu j})+[\lambda=\mu]C_{ij}\rangle.
$$

Require that the $xz$ outputs $C_{ij}$ be independent modulo $X$. Recode first the errors, then all cut entries, by binary elimination in the first independent subsequence. After discarding the error coordinates, check every entry against the repeated diagonal grid. A single rank check on the whole ambient tensor would be insufficient.

Write $d_0$ for the dimension of the entire output span. The restricted output space before taking the quotient has dimension $xz+\dim X$. Any expansion spans the full output image with its output labels. Choose $b_0=d_0-xz-\dim X$ labels independent modulo the restricted image. Quotient by their span, thereby killing at least $b_0$ terms while preserving the restricted image injectively. Apply the inverse there and then discard $X$. Thus a parent of length at most $r_0$ gives the grid at cap $r=r_0-b_0$. The error coordinates receive no extra credit.

The resulting trilinear form is the cyclic trace of three matrices. Cyclic permutation and transposition give every reordering of the three vertex sizes. A smaller sorted triple dominated componentwise by the root is obtained by keeping initial index subsets after assigning its three sizes to the sorted root indices. [assembly.py](assembly.py) reads every such child from the quotient bits, recodes the output and checks the full pattern again. A restriction by an arbitrary row plane is isomorphic to this coordinate restriction by extending a basis of the plane and acting contragrediently on the shared index. This justifies sharing the child for all planes. All of these arguments commute with arbitrary invertible changes of the original three bases. Discovery by coordinate grouping is incomplete. Passing transformed masks to the checker preserves applicability.

## 3. A chart for an unknown matrix subspace

For $S\le M_{a,b}(\mathbb F_2)$ let $R_n(S)$ be the binary rank of $(X,Y)\mapsto XY$ with $X\in M_{n,a}$ and $Y\in S$. Let $d=\dim S$. Compress the joint column and row spans of $S$ to dimensions $a,b$ respectively, with notation reset after compression. This preserves rank by restriction and extension. The three flattenings have ranks $na,d,nb$. For example, a row of $X$ that kills all of $S$ annihilates its joint column span. Hence any of these three numbers is a valid floor.

### 3.1. Moving rows and the jet inequality

Use $v=a-1>0$, $m=d-b>0$, $n\ge3$, $D=nb$. Work over $K=\mathbb F_2(T_1,\ldots,T_v)$ with $\theta=(1,T_1,\ldots,T_v)^t$. Take the $n$ inputs $e_i\theta^t$ and **any** $m$ independent rational matrices $Y_j$ in $S_K$ killed by $\theta^t$. These exist by dimension. All cross products vanish. Ordinary partial derivatives of the first list against the second read the last $v$ rows of each $Y_j$ in the appropriate output row. Their stack has rank $nm$, since $\theta^tY_j=0$ determines the missing first row. The identities also follow by differentiating the zero products. Rational entries cause no issue by the quotient rule, or one may clear a common denominator before forming the stack. No test at a random field element is involved.

Suppose a binary expansion has length $s\le r$ after dropping zero terms. Let $\alpha,\beta$ be evaluations of hidden labels into $K^s$ and $W$ the matrix of output columns. Denote the two moving word spaces by $U,V$, and their coordinatewise product span by $UV$. No two nonzero coefficient vectors have zero word product. If $uw=0$, then $(\partial u)w=0$ at every position. Applying $W$ discards the differentiated row coefficients by the zero-product identity in the tensor. The stack would kill a nonzero simple tensor. This also proves injectivity of each list, including on their common active positions. Every first tuple is active because the coefficients of the moving first rows span their input. Some second tuples may vanish identically in a punctured space.

For clarity, the following lists the full set of inherited facts needed here. [BASE_LEMMAS.md, §§2–5](BASE_LEMMAS.md) gives the underlying linear-algebra proofs, including the pencil argument for gluing, the second conductor and the three-displacement refinement. The appendix uses its own notation. The arguments in its §§2–3 needing only injective products also apply for $m=1$. In that case $z=0$, the skew and jet arguments are unchanged and gluing is never requested.

Choose a generic basis $L,u_1,\ldots,u_k$ of $U$, $k=n-1$, with $L$ everywhere nonzero and the pair $L,u_1$ of maximal joint product rank. Put $H=\ker W$, $J_0=LV$, $S_i=u_i/L$ diagonally, $F_i:J_0\to H/J_0$ multiplication by $S_i$ modulo $J_0$. Define

$$
 h=r-D-m,\quad \ell=\dim UV=m+q,\quad
 \rho=\operatorname{rk} F_1,\quad Z=(V:U),\quad z=\dim Z .
$$

Here $(V:U)=\{x:Ux\subset V\}$. The common kernel of the $F_i$ is $L^2 Z$. Let $p$ be the rank of the map $ (v_{ij})\mapsto(\sum_j F_jv_{ij})_i$ on symmetric zero-diagonal arrays with entries in $J_0$. Define $G(c,z)$ as zero for $cz=0$, as $c$ for $z=1$, as $z$ for $c=1$, and as $z+2c-3$ otherwise. The necessary inequalities used by `profiles` are

$$
\begin{gathered}
 k\le q\le\min(km,h),\qquad \min(k,m)\le\rho\le\min(q,m),\qquad 0\le z\le m-\rho,\\
 p\ \ge\ (k-1)\rho+\left\lceil\frac{(k-2)(q-\rho)}2\right\rceil+
             \left\lceil\frac{m-\rho-z}{k-1}\right\rceil,\\
 z>0\ \Longrightarrow\ m+q\ge {n+1\choose2}+z-1,\qquad G(n,z)\le m,\\
 nm\le m+q+v(kh-p).
\end{gathered}
$$

Strict rectangular gluing excludes $\rho=k$ for $m>n$ and $m-1>v$. For $k=2$, $p=m-z$ and $z\ge4$ implies $2p-q\ge3$. The full-grid branch optionally uses square completion when $v=1,m=n$, and the appendix's `star` tests when $v=1,n=4,m\ge4$.

Here are the mechanics of the last inequality. The map $(H/J_0)^k\to K^D$ given by $\sum_i WS_i x_i$ kills the skew image by commutation, so has rank at most $kh-p$. Differentiate the two lists, holding any later changes of basis fixed. For a first-row lift $L'$ and second lift $w'$, $Lw'+L'w$ belongs to $H$. Write $u_iw'$ using $S_i$ times this word plus $(L'/L)u_iw$. The first parts cost $kh-p$ per derivative. The remaining parts simultaneously factor through $UV/J_0$ modulo the stacked $L$ row, at cost $q$ plus at most $m$ for that row. This gives the inequality. The full rank of the differentiated stack is essential.

Consequently, using the lower bound for $p$ only enlarges the relaxation. With that minimum value put

$$
 l=\max(0,D-kh+p),\qquad
 u=\min\left(D,\left\lfloor\frac{m+q+n(vb-m)}v\right\rfloor\right).
$$

We must have $l\le u$, by the jet inequality and $p\le kh$. The function `jet` returns the first length admitting a profile, with $D+m+k$ a valid starting floor. If it finds no earlier survivor, the ordinary expansion of length $nab$ suffices as the loop endpoint. Skipping a chart outside its stated range adds no lower claim.


### 3.2. Transfer, including a missing equation

Use $N=\operatorname{im}\gamma$, $\gamma=W^*$, $D_N=(N:U)$, $E=UD_N$, $f=\dim D_N$, $e=\dim E$. Identify $N$ with $n\times b$ test matrices by $\gamma$. Multiplication by $L$ identifies $D_N$ with the subspace of $N$ whose $S_i$ multiples remain in $N$. Equivalently those output tests annihilate the combined image of the $WS_i(H)$ above. Hence $l\le f\le e\le D$. In particular $f=0$ forces $e=0$.

For this paragraph assume $Y\mapsto\theta^tY$ maps $S_K$ onto $K^b$. It does for a full grid. It also does for one missing equation of rank at least two, since failure gives a rank-one relation $\theta g^t$ in its one-dimensional annihilator. The kernel consists of all the moving second columns. Parameterize it by the last $v$ rows of $Y$, with the zeroth determined by $\theta$. These last rows form a subspace $V_0\le(K^b)^v$ of dimension $m$. Write $A_h$ for the column of first moving evaluations at position $h$ and $B_h$ for the functional on $V_0$ given by the second evaluation. Then
$$
 \mathcal P=\langle A_h B_h^t\rangle\le K^n\otimes V_0^*,\qquad \dim\mathcal P=m+q.
$$

For $x\in D_N$ let $\gamma(M_x(u))$ be the word $x$ times moving row $u$. Contraction on another moving row $w$ and arbitrary $Y\in S_K$ proves
$w^t M_x(u)=u^t M_x(w)$ by commutativity and surjectivity of $\theta^tY$. Pair $\gamma(M_x(e_i))$ against the raw first input in row $k$, block $\lambda>0$, and $Y$ in the moving second kernel. This gives row $k$ of $M_x(e_i)$ on row $\lambda$ of $Y$. By reciprocity this is row $i$ of $M_x(e_k)$ on that same row of $Y$. The left side as $i$ varies is a linear combination of $A_h B_h^t$ with coefficients $x_h$ times the raw first label at $(k,\lambda)$. Thus the image of $E^{\oplus v}$ restricted to $V_0$ lies in $\mathcal P$. The loss in this restriction is at most $n(vb-m)$, so $e\le u$. For a full grid the inclusion is literal and we put
$$
 R=m+q-ve\ge0.
$$

There is also a symmetry on a full grid. For $y\in Z$, recover the unique coefficients of $uy\in V$ from the moving second list. Write $B_y^\lambda(u)\in K^b$ for its block $\lambda$. Pair the words $ux,wy$ against a raw first label in block $\lambda$, then interchange $u,w$. This gives $M_x(u)B_y^\lambda(w)=M_x(w)B_y^\lambda(u)$. Using the preceding row reciprocity shows that **$C B_y^\lambda$ is symmetric** for every $C\in E$. This holds on the linear span of all the maps $B_y^\lambda$.

### 3.3. Binary support and substitution

Let $P_x$ span the columns $A_h$ on the support of a nonzero $x\in D_N$. This is the joint column span of $M_x(u)$ as $u$ varies. Contraction on moving rows gives containment in $P_x$. A row killing all the columns, by reciprocity, has $M_x(w)=0$, hence $wx=0$. This gives the reverse containment. All output tests supported there also have columns in $P_x$, by contracting on moving rows and using surjectivity. Their equations in $N$ are binary. Taking a binary basis shows that $P_x$ descends to a binary subspace, and $\dim P_x=\dim Ux$. More generally any nonzero word of $N$ supported where the first tuples are on one common projective point forces that point to be binary, by the same column containment.

For a binary $j$-plane $P$ let $G$ consist of positions where $A_h\in P_K$. All raw first block columns there belong to $P$. Write $s_P=|G|$ and $\delta_P$ for the dimension of output tests supported in $G$. On a full grid restrict each first block to $P^\perp$. If the child has lower bound $L_j$ then
$$
 s_P-\delta_P\le r-L_j-jb .
$$
The output drop is $jb$. The annihilating tests yield $jb-\delta_P$ independent relations among the projected products at the other positions, since exactly the supported tests restrict to zero words outside $G$. A basis of those products suffices for the restricted expansion after changing output labels. This proves the inequality. The same argument for one missing equation and $j=1$ has child $R_{n-1}(S)$ and output drop $b$.

If the supported tests jointly span $P$ in their column factors, a full grid satisfies $s_P-\delta_P\ge vj$. Indeed each test $C$ contracts to $v+1$ diagonal copies of $C$, so these raw first labels span the $(v+1)j$-space of all block copies of $P$. Evaluate each raw second label at a common generic decomposable input $\eta\otimes g$. Every value is nonzero since decomposables span. Map the corresponding coordinate vectors to these scaled first labels modulo $\eta\otimes P$. The map has rank $vj$ and kills the supported tests, whose images before quotienting are $\eta\otimes Cg$. This proves the price.

Let $J$ count the consecutive dimensions starting at 1 for which $r<L_j+jb+vj$. The descent argument gives $\dim Ux\ge J+1$ for every nonzero $x\in D_N$. Shorten $D_N$ on $f-1$ independent coordinates and add back the missing dimensions via $LD_N$. Thus $e\ge f+J$ when $f>0$. If $J>0$ there is no nonzero test supported at a single projective point.

### 3.4. The cost recursion for an arbitrary $S$

The implementation uses only decreasing recursions.

1. For a full rectangle, use the larger of the flattenings, both applicable jet bounds and the full-grid proof. For a proper nonzero space also use $\max(na,nb,d)$ and both orientations of the jet. The zero space costs zero.
2. If $n>1$, add $b$ to a lower bound at repetition $n-1$, with $a\le b$ after transposition. To see this, restrict $X$ to its first $n-1$ rows. The last output row disappears. Before restriction the output labels span the entire $nb$-space. Select $b$ independent labels modulo the retained rows and quotient by their span, preserving the retained rows and deleting those terms. The checker may minimize the smaller cost over all feasible joint supports. This only weakens the assertion.
3. For $d=ab-1$, $a,b\ge2$ and $n\ge3$, split on the rank of the missing equation. In rank one choose bases making it $Y_{11}=0$. Setting the entire first row or column to zero leaves a full grid. For a row deletion the first labels have $n$ independent pivots modulo the smaller first-label space, by concision of the original $S$. Project along these pivots keeping the smaller space fixed. For a column deletion use the output side. This yields $n+\max(L(n,a-1,b),L(n,a,b-1))$, where $L$ is the recursive grid floor.
4. In higher rank the onto hypothesis of §3.2 holds. If $e=f>0$ then $LD_N=E$ is invariant under the commuting diagonal ratios $S_i$. Polynomial interpolation on the finitely many distinct eigenvalue tuples projects onto each projective first point. Every nonzero component gives a binary point with a supported test. These tests are matrices $p g^t$ at fixed $p$. Their contractions have rank $a$, since $Y\mapsto Yg$ is onto for $g\ne0$, again by absence of a rank-one relation. Kill $\delta_P-1$ independent coordinates of the supported test space. The surviving contraction needs $a$ terms, so $s_P-\delta_P\ge a-1$. If $L'$ is a lower bound at repetition $n-1$, stationarity therefore requires $r\ge L'+b+a-1$. Below that threshold impose $e\ge f+1$ for $f>0$. Equivalently take the lesser of the threshold and `jet(...,price=1)`, then maximize over the two orientations.
5. The valid unconditional improvement is the **minimum** of the two rank branches, combined by maximum with the unconditional costs. For example $R_4(S)\ge30$ for a hyperplane of $3\times4$ matrices. This step matters to the one-sided proof at cap 38.

## 4. Four further obstructions for a full grid

Write $b=t$, $m=vt$ from now on. Any no-zero-product assertion for the evaluation words persists over the algebraic closure $\bar K$. If a pair of words there has disjoint support, the two systems of homogeneous linear equations setting the complementary coordinates to zero each have a nonzero solution already over $K$, since ranks are unchanged. No differentiation over $\bar K$ is used.

### 4.1. Projective incidence

**Claim.** If $e\le n+t-2$, then
$$
                     e+R\ge n+t+v-2 .
$$
This is stronger than using a single compressed block. Choose a basis of $E$ and $R$ lifts of a basis of $\mathcal P/E^{\oplus v}$. On three nonzero columns $u,g,\lambda$ of lengths $n,t,v$ impose the $e$ bilinear equations $u^t Cg=0$ and the $R$ trilinear equations from the lifts on $u,g\otimes\lambda$. A common projective solution annihilates $\mathcal P$ on a simple tensor and violates the product property.

Here is a dimension proof without a generic-position assumption. Work over the algebraic closure. In the ring $A$ generated by $u_i g_j$, assign degree one to those generators. Its degree $d$ dimension is
$\binom{d+n-1}{n-1}\binom{d+t-1}{t-1}$, by monomials. Divide by the $e$ linear equations to obtain $Q$. Form the graded ring $B$ whose degree $d$ part is $Q_d\otimes \bar K[\lambda]_d$. It is generated in degree one by the triples. Quotient $B$ by the $R$ remaining linear equations. If this quotient has no nonzero point in its generators it is finite-dimensional. Indeed a nonnilpotent generator could be inverted and a maximal ideal taken. A field finitely generated as an algebra over an algebraically closed field is that field. To see this last fact choose a maximal algebraically independent subset of the generators and invert a common polynomial denominator making the others integral over the resulting polynomial ring. An integral subring under a field integral over it must itself be a field by the monic equation for the inverse of each nonzero element. A polynomial ring in a positive number of variables with just one denominator inverted still has a nonunit linear factor. Thus there are no independent generators. Every nonzero point in the triples gives a projective triple as above, since all flattening minors of size two vanish, and multiplying each bilinear equation by every $\lambda_j$ enforces it at the point.

For any graded ring $F$ and degree-one element $l$, $H_F(d)\le\sum_{j=0}^d H_{F/(l)}(j)$ by the multiplication map, with $H$ denoting dimension. Consequently $Q$ cannot be finite-dimensional when $e\le n+t-2$. Otherwise $H_A$ is eventually zero for $e=0$, or at most of order $d^{e-1}$. If the final quotient is finite-dimensional and $R=0$, this already contradicts infinitude of $Q$. For $R>0$ we obtain $H_B(d)=O(d^{R-1})$. Dividing by $\binom{d+v-1}{v-1}$ gives $H_Q(d)=O(d^{R-v})$. A negative exponent is impossible. Summing back $e$ times now gives $n+t-2\le R-v+e$, as claimed.

### 4.2. Common kernel at the minimum growth

**Claim.** For $1\le J<n-1$, $f>0$ and $e=f+J$, one must have $R\ge vt$.

Choose $f$ positions separating $D_N$ and the dual basis $d_i$ of words on those positions. Evaluation of $E$ there is onto by multiplication by $L$, hence its kernel $K_0$ has dimension $J$. Each $Ud_i$ has dimension at least $J+1$ by §3.3 and evaluates onto a single axis. Therefore it has dimension exactly $J+1$ and contains this same $K_0$.

Let $I$ be the union of supports of $K_0$. On $I$ every $d_i$ is nonzero at every position. Off $I$, any active first direction on the support of $d_i$ is proportional to the direction at pivot $i$, because every row vanishing at that pivot times $d_i$ belongs to $K_0$. The projection of $Ud_i$ onto $I$ is injective. Otherwise a nonzero word in $N$ is supported over a single projective point, already excluded. Thus the directions on $I$ span exactly $J+1$ dimensions. This is the entire span for each $d_i$, so it contains all directions active anywhere on $D_N$. The columns of every matrix in $E$ lie there by §3.3. A nonzero left annihilator kills all $v$ copies. But evaluating $\mathcal P$ on this row must fill all $vt$ columns by absence of a zero product. This proves the claim.

### 4.3. One and two generic rows

Let $i,j$ be the dimensions of the projections of $E$ on the first row and first two rows of the generic frame. Then $0\le i\le\min(t,e)$, $i\le j\le\min(2i,e)$. The corresponding projections of $\mathcal P$ have dimensions $m,m+\rho$ by definition. Projecting the quotient onto the pair and then onto its first row gives surjections of the respective image quotients. Thus
$$
                 0\le m-vi\le m+\rho-vj\le R .
$$
In particular $R=0$ forces divisibility of $\rho$ by $v$.

### 4.4. A singular member of the conductor pencil

**Claim.** Suppose $n=t$, $z\ge2$ and either $z>v$ or $r<n(zt+v+1-z)$. Then
$$
                             R\ge n+v-2 .
$$

First exclude a subtle exception. The span of all $B_y^\lambda$ could in principle be a single line even with several independent $y$. Its generator $B$ would be invertible, since $u\mapsto uy$ is injective for $y\ne0$. Write $B_y^\lambda=c_\lambda(y)B$. The map $c$ is injective, so $z\le v$. At each position $h$ the evaluation identity is
$$
 \sum_\lambda c_\lambda(y)(B_h^\lambda)^t B = y_h A_h^t ,
$$
where $B_h^\lambda$ denotes the raw second functional evaluated on the moving second block $\lambda$. Thus the right label restricted to the $z$-space of block coefficients $c(Z)$ has rank at most one. These block coefficients embed in the raw $(v+1)$-space by adjoining the zeroth row determined by $\theta$. Restrict the right input to their tensor product with $K^t$. The surviving grid has $z$ blocks. Its first-label space uses only $nz$ dimensions. Choose $n(v+1-z)$ independent first-label pivots modulo it, quotient by their span and keep the restricted tensor unchanged. The remaining right labels all have rank at most one.

To see the resulting cost, split the $z$-block tensor into a matrix with rows $((i,\lambda),j')$ and columns $(\mu,(i',j))$. Its entries $[i=i'][\lambda=\mu][j'=j]$ give rank $nzt$. Each term contributes at most the matrix rank of its right label, by tensoring it with the first and output vectors on opposite sides. Hence $r\ge nzt+n(v+1-z)$, contrary to the guard. This proves that the pencil has dimension at least two.

Over $\bar K$ a two-dimensional space of square matrices contains a nonzero singular member $B$ by the homogeneous determinant on a projective line, also when the determinant vanishes identically. Let its rank be $i\in[1,n-1]$. Symmetry of every $CB$ gives $u^t Cg=0$ for $u\in\ker B$, $g\in\operatorname{im}B$. Restrict $\mathcal P$ to $\ker B$ and $(\operatorname{im} B)^{\oplus v}$. This kills $E^{\oplus v}$, so its dimension is at most $R$. The product on these two spaces still has no zero pair. The product dimension is at least the sum of input dimensions minus one. For example, on common active coordinates kill all but one of a basis of evaluations of the second space, keep its nonzero word and multiply by the first space. A generic first word times the second adds back the other independent positions. Thus
$$
 R\ge n-i+vi-1\ge n+v-2 .
$$
For MM355 a proportional invertible family at $z=2$ would already cost $5(10+1)=55$ terms.

### 4.5. Saturation test used in grid recursion

For completeness the inherited full-grid saturation check has a short proof. For $v\ge2$, a raw right label of rank at least two still has rank at least two on the generic hyperplane of block coefficients. A fixed kernel is either zero or is not contained in that generic hyperplane. If $R=0$, every component $A_h(B_h^\lambda)^t$ belongs to $E$. By symmetry all $B_y^\mu(u)$ for $u\in\ker A_h^t$ are killed by all $(B_h^\lambda)^t$. This would force $\dim (\ker A_h^t)Z\le v(t-2)$ in the product coordinates.

For any $c$-dimensional row subspace $U'$ the lower bound is $G(c,z)$. Indeed the logarithmic derivative in the appendix proves that no formal quadric vanishes on the support of $0\ne y\in Z$. Thus $yU'$ and $y'U'$ for independent multipliers intersect in dimension at most one by cross multiplication and unique factorization. On the active positions of $U'$, kill $z-2$ independent tests of $Z$, apply the pair bound and add back the missing positions with a generic row of $U'$. The one-dimensional cases use injectivity. Consequently $G(n-1,z)>v(t-2)$ forbids every high label at saturation. Splitting as in §4.4 now forces $r\ge n(v+1)t$.

### 4.6. A short arithmetic proof for MM355

Here $n=t=5$, $v=2$, $r=45$, $m=h=10$. The child floors in [the frame](proofs/MM355-45.json) are $39,32,25,15$. They give the strict support exclusions through $J=3$. The algebra implies

$$
\begin{gathered}
 5\le\rho\le q\le10,\quad z>0\Rightarrow 14+z\le 10+q,\quad
 z\ge2\Rightarrow z\le3,\\
 3p\ge6\rho+3q+10-\rho-z,\qquad
 f\ge p-15,\qquad R=10+q-2e\ge0 .
\end{gathered}
$$

For $z\ge2$ this gives $f\ge q-4$. For $z\le1$ it gives $f\ge q-3$. Hence $f>0$ and $e\ge f+3$. Equality would require $R\ge10$ by §4.2, whereas $e\ge q-1$ gives $R\le12-q<10$. Thus $e\ge f+4$.

* For $z\ge2$, $q\ge6$, $e\ge q$ and $R\le10-q\le4$. The pencil bound gives $R\ge5$.
* For $z\le1$, $e\ge q+1$. If $e\le8$ then §4.1 requires $e+R\ge10$, equivalently $e\le q$. Otherwise $e\ge9$ and $2e\le10+q$ force $q=8,e=9,R=0$. The skew inequality then forces $\rho=5$. This contradicts divisibility in §4.3.

[Counts.lean](Counts.lean) checks this contradiction with signed integers. [pressure355.json](pressure355.json) records the equivalent rejection of all 99 lower-envelope rows using these four rules alone. In code order there are 47 projective, 37 support, 8 projection and 7 pencil rejections. The separate 98-row census in §1.1 uses all original tests and all actual $p$ values. Those two lists have different definitions.

## 5. Disjoint supports and two successive projections

Write a tested trace as $\operatorname{tr}(XBC)$ with slot sizes $a\times b$, $b\times n$, $n\times a$. Assume an expansion of length $s\le r$ with nonzero terms. For a test $X$ let $I(X)$ be positions where its first label evaluates to one, and $w=|I(X)|$. The contraction has rank $n\operatorname{rk}X$, so $w$ is at least that large. Let $m_0$ be a proved lower bound on $w$ for every rank-one test in this slot for every such decomposition, initially $n$.

Fix a rank-one $X$. The space $Z_B$ of tests disjoint from $I(X)$ is the kernel of the active second labels. It has dimension $d\ge nb-w$. For $B\in Z_B$ we have $XB=0$ by evaluating the contraction on every third test. Thus its joint supports $x,y$ satisfy $x\le b-1$, $y\le n$, $d\le xy$. If zero, take $x=y=d=0$. The opposite space $Z_C$ has dimension $d'\ge na-w$. The active label matrices have ranks $nb-d,na-d'$. Their product has rank $n$ and factors through the $w$ active positions. Subtracting the maximum possible kernel loss gives
$$
                       d+d'\ge(a+b-1)n-w .
$$

### 5.1. How many projected labels remain independent?

Restrict $B$ to $Z_B$. This kills $w$ terms. Its compressed tensor has rank $R_a(Z_B)$ and lies in first and third label subspaces of dimensions $ax,ay$, respectively. These subspaces correspond to the joint column and row supports of $Z_B$, as one sees by choosing bases on each shared index. The complementary quotient dimensions are $A=a(b-x)$ and $C=a(n-y)$. The original labels span both quotients because the full trace is concise.

For either quotient, after deleting $t_0$ positions the loss of span is exactly the dimension of the space of tests in the dual strip whose evaluation words are supported on those positions. Indeed this is the annihilator of the remaining projected labels, and evaluation of the whole list is injective. For a strip of size $a\times u$ and repetition $N$, a supported space of dimension $d_0$ therefore satisfies

$$
  \operatorname{anyspan}(N,a,u,d_0)\le t_0,\qquad
  \sum_{j=0}^{d_0-1}\left\lceil\frac{M}{2^j}\right\rceil\le t_0 .
$$

The first follows by restricting to that test space and using §3.4 with unknown joint supports. The second is the binary Griesmer bound for a code of minimum weight at least $M$. For a minimum word of weight $D'$, puncturing its support loses exactly one dimension. Every other independent word and its translate have weight at least $D'$, so the punctured distance is at least $\lceil D'/2\rceil$. Induct on dimension. Take the largest admissible $d_0$ without assuming monotonicity of any intermediate lower bound. Let the resulting losses be $L_A(t_0), L_C(t_0)$.

In the first strip use $N=n,u=b-x$ and $M=m_0$ when $u=1$, otherwise $\min(m_0,2n)$. In the third strip use $N=b,u=n-y$ and the basic floor $b$. When $b=n$ the third slot is the same matrix type up to transpose, so the uniform inductive bound $m_0$ applies there as well, truncated to $2b$ for width above one. A zero-width strip has zero loss. In the first strip $X$ itself belongs to the dual strip because $XZ_B=0$. If $w<2M$ the loss on exactly $I(X)$ is at most one. A second independent supported word and its translate by $X$ would partition $I(X)$ into two sets of size at least $M$.

### 5.2. The two orders

Let $l=A-L_A(w)$, improving $L_A(w)$ by the preceding one-word bound when applicable, and $s_0=C-L_C(w)$. Choose exactly $l$ first pivots outside $I(X)$. They are independent modulo the retained first subspace. Now at least $C-L_C(w+l)$ independent third pivots remain outside both sets. Project along each chosen family, preserving the retained subspaces. This is possible by basis extension. Both maps fix the restricted tensor, and every selected term vanishes. The third-first order gives the second expression below. Use the one-word improvement only on the unaugmented first deletion.

$$
 R_a(Z_B)\le r-w-
 \max\{l+C-L_C(w+l),\ s_0+A-L_A(w+s_0)\}.
$$

Apply the same argument to the opposite neighbor with $a,b$ interchanged. The verifier retains all triples $(d,x,y)$ satisfying the support tests and lower bound in §3.4 within this budget. Each side must have a partner satisfying the preceding sum inequality. Maximizing the opposite dimension is safe since this condition is increasing. There is no assumption of independence between the two neighbors.

Recompute the smallest possible weight and use it as $m_0$ in the next pass. This is an induction on uniform lower bounds over all decompositions of the given type. The integer either increases or the loop terminates, and an empty admissible set refutes the cap. No assertion about a particular hidden expansion becomes a premise. The simpler version in [first.py](first.py) uses only the $a$-dimensional strip cut out by $X$. Its loss is at most $\min(a,\lfloor w/n\rfloor)$ by flattening or at most one below twice the inductive minimum.


## 6. Exact character counts and reverse pairs

Let $N_j(a,b)$ count binary $a\times b$ matrices of rank $j$. For any rank-$k$ matrix $F$ of that size let $K_j(k)$ be the sum of $(-1)^{\langle F,X\rangle}$ over rank-$j$ matrices $X$. The pairing is entrywise. Changes of bases on the two sides permute the tests and give the dual action on labels, so the sum depends only on $k$. With out-of-range coefficients zero,
$$
 {a\brack i}_2=\prod_{l=0}^{i-1}\frac{2^a-2^l}{2^i-2^l},\quad
 N_j={a\brack j}_2\prod_{l=0}^{j-1}(2^b-2^l),
$$
$$
 K_j(k)=\sum_{i=0}^j(-1)^{j-i}2^{\binom{j-i}2+bi}
                {a-k\brack i}_2 {a-i\brack j-i}_2 .
$$
The first formula divides ordered independent lists by bases per subspace. The second chooses a column span and then a surjection. To prove the third, sum the character on all matrices with columns in an $i$-space. This gives $2^{bi}$ if the space annihilates $F$ and zero otherwise by translation. The number of such spaces is $\displaystyle {a-k\brack i}_2$. Invert containment to count exact column span. The inversion coefficient at codimension $c$ is $(-1)^c2^{\binom c2}$ because the Gaussian binomial sum with these coefficients is $\prod_{l=0}^{c-1}(1-2^l)$, zero for $c>0$. The polynomial identity with an indeterminate multiplying each $2^l$ follows by expanding the product and using the recurrence from intersection with a fixed hyperplane. This also gives an independent triangular recurrence for checking the formula.

### 6.1. First moment and capacity

For a fixed label of rank $k$, the exact number of activating rank-$j$ tests is $(N_j-K_j(k))/2$. A minimum weight times $N_j$ cannot exceed the sum of these counts over the terms. For $j=1$ the maximum is attained at full label rank. If $a\le b$, it is $(2^a-1)2^{b-1}$, since each nonzero left vector gives at most $2^{b-1}$ choices on the right.

For a $d$-space inside $M_{x,y}$, average the characters over its annihilator. A matrix contributes one exactly when in the space. With $h=xy-d$ we obtain the upper bound
$$
 \min\left(2^d-1,\left\lfloor
 \frac{N_j+(2^h-1)\max_{k>0}K_j(k)}{2^h}\right\rfloor\right)
$$
on the number of rank-$j$ partners for $j>0$. This computation is in the actual compressed support. Zero spaces and impossible ranks have capacity zero.

### 6.2. A quadratic lower bound from the other direction

For a square of side $n\ge3$, count disjoint pairs between rank-one and rank-$(n-1)$ tests in different slots, marked by their ranks. Put $c=n^2+n$, $M=N_{n-1}$, $\mu=\min_{0\le k\le n}K_{n-1}(k)$. Suppose every rank-one test has at most $B$ partners across its two adjacent slots, by §5 and §6.1.

Fix instead a rank-$(n-1)$ test of weight $w$. The partner spaces both consist entirely of matrices of rank at most one by matrix multiplication with this test. Their dimensions sum to at least $c-w$ by the same rank inequality, now with contraction rank $n(n-1)$. Balancing the dimensions minimizes the sum of powers of two. There are at least
$$
 P(w)=2^{\lfloor d/2\rfloor}(2+(d\bmod2))-2,\qquad d=\max(0,c-w)
$$
nonzero partners. For $\sigma=r-c+2>0$ the checker verifies $\sigma P(w)\ge(c-w)(r-w)$ individually at every $0\le w\le r$. It declines this test if any comparison fails.

Pad the list by zero terms to length $r$ for the moment calculation. At test $Y$ let $S$ sum the signs of its evaluations, so $2w=r-S$. Then
$$
 4(c-w)(r-w)=(2c-r)r+2cS+S^2.
$$
Summing on a single slot, $\sum S\ge r\mu$ and $\sum S^2\ge r M+r(r-1)\mu$. The second bound uses the character at the sum of each ordered pair of distinct label positions, including zero sums. The same lower estimate holds on each of three slots. Counting from the rank-one end and cancelling the factor three proves the necessary inequality
$$
 (2c-r)r M+r M+(2cr+r(r-1))\mu
                  \ \le\ 4\sigma N_1 B .
$$

### 6.3. Decisive traces

| Root and cap | Repetition and tested slot | Successive rank-one floors | Contradiction |
|---|---|---|---|
| MM444 at 37 | $4,\ 4\times4$ | $4,12,20$ | $4500>4440$ |
| MM444 at 38 | $4,\ 4\times4$ | $4,8,12,20$ | $3677184>0$ |
| MM555 at 56 | $5,\ 5\times5$ | $5,39$ | $37479>27776$ |
| MM555 at 57 | $5,\ 5\times5$ | $5,25,39$ | $37479>28272$ |
| MM555 at 58 | $5,\ 5\times5$ | $5,15,30,33$ | $31713>28768$ |
| MM455 at 52 | $5,\ 4\times5$ | $5,10,17,28$ | $13020>12480$ |

At 38 on the four-square every surviving weight has zero rank-three neighbor capacity. Even a single disjoint pair is impossible. Conversely every rank-three test must then have weight at least 20. The ordinary first moment on that rank gives $20\cdot37800>38\cdot19008$, a second way to see the last step. At 58 on the five-square the minimum 33 on 961 rank-one tests already exceeds the activation budget of 58 labels with at most 496 activations each.

The square results also have a useful reduction in proof dependencies. [diagnostics.py](diagnostics.py) checks the literal root and child restrictions and runs [first.py](first.py) with one pivot family, without the four new pressure tests, square completion or the three-map improvement. The final spectra and recursively derived floors are in [ablation.json](ablation.json). At 38 the bound is $B=204$, $M=37800$, $\mu=-216$, and the necessary inequality reads $3677184\le3672000$. At 58 it is $B=20352$, $M=19373760$, $\mu=-22848$, giving $3215987712\le2346992640$. The small margin in the first of these is one reason to retain the two-pivot route. The two versions share the basic chart arguments.


## 7. MM245 and the remaining rectangles

### 7.1. A new restriction on the three-color construction

This paragraph addresses only the full stationary saturated case of the supplied Round 4 report, §7. Here $v=1$, $n=4,t=5$, $f=e=\ell=12$, $r=32$. I use its following necessary configuration. Write $V=\mathbb F_2^4$, $W=\mathbb F_2^5$ and $P=P_A\oplus P_B\oplus P_C\subset V\otimes W$, a direct sum of binary rank-one-spanned spaces of total dimension 12. There must be eight triangles
$$
 x\otimes g\in P_A,\quad y\otimes h\in P_B,\quad
 (x+y)\otimes(g+h)\in P_C
$$
whose cross classes $[y\otimes g]=[x\otimes h]$ form a basis modulo $P$. The equality comes by adding the three samples. All samples in a selected triangle are nonzero. Each color can play any role.

For context, stationarity splits the tests into point spaces $p\otimes G_p$. A space of dimension $\delta$ needs at least $2\delta$ rank-one first labels. Splitting on the first label gives at most $2(r-nt)=24$ such labels in total. Equality forces a basis of $K^2\otimes G_p$ on the right at each point, descending to the binary field. Factoring $p$ out of the contracted tests $I_2\otimes g$ shows that the dual basis elements are $a_i\otimes\gamma_i$ where $a_i$ is the raw first color and $\gamma_i$ the test coefficient functional. The three spans of $\gamma_i$ grouped by $a_i$ have total dimension $2\delta$ and zero triple intersection by independence. Their annihilators in $G_p$ therefore sum directly to $G_p$. On each annihilator only the other two colors occur. Resolving the two coordinates of $I_2\otimes g$ gives a single-color sample of $p\otimes g$ from either group. These twelve independent single-color samples exhaust the dimension bound $r-nt$ on the span of sample triples, since all output-test words kill those triples. The raw moving pair is a homogeneous quadratic in two block coordinates evaluated at the three binary projective points, using the coordinate swap on the second side. Hence the remaining eight pairs have their three samples in the prescribed color spaces. Their cross classes must span by contracting the equal diagonal blocks of the raw tensor. The point terms have zero cross class. This recovers the configuration used here.

**A color of dimension three is impossible.** For a color of dimension $d_A$, let $L_A,G_A$ be its joint left and right supports. The quotient is spanned using that color's left factor and also using that color's right factor. Consequently
$$
 5\dim L_A\ge8+d_A,\qquad 4\dim G_A\ge8+d_A .
$$
This first implies $d_A\ge3$. At $d_A=3$ both support dimensions must equal three. A rank-one basis $x_i\otimes g_i$, $1\le i\le3$, has both lists independent. In those bases its span is diagonal, so these are **all** its nonzero rank-one matrices over the binary field.

Group the eight triangles by this first sample. Each group has size at most three because the cross classes lie in $V\otimes g_i$ modulo a space already containing $x_i\otimes g_i$. At least two groups have size three. For such a group choose a nonempty subset of its triangles whose $h$'s sum into $G_A$. This is possible in the two-dimensional quotient $W/G_A$. The sum $D_i$ of their $B$ and $C$ samples is
$$
 D_i=Y_i\otimes g_i+x_i\otimes H_i,\qquad H_i=\sum h,\quad
 Y_i=\sum(y+x_i).
$$
Both displayed summands represent the same nonzero class modulo $P$, by independence of the eight classes. In particular $Y_i$ is independent of $x_i$, and $H_i$ of $g_i$, so $D_i$ has rank two.

The projection of $P_B\oplus P_C$ onto $V\otimes(W/G_A)$ is onto, since the quotient classes are all represented inside $V\otimes G_A$. Its kernel has dimension $9-8=1$. Both $D_i$ and $D_j$ from the two groups are nonzero members and must coincide. Their common column space is $\langle x_i,x_j\rangle$ and their common row space $\langle g_i,g_j\rangle$. Thus $[Y_i\otimes g_i]=[x_j\otimes g_i]=[x_j\otimes H_j]$. Two disjoint nonempty subsets of the eight classes have equal sums, impossible.

This removes $(3,3,6)$ and $(3,4,5)$. **The case $(4,4,4)$ remains**, and the other conductor regimes remain unresolved. A color with four generators need not have independent factors on both sides. Applying the diagonal argument to it would be unsound. No color-test verdict is imported into the checker.

### 7.2. What stops the other caps

At MM344 cap 32 the $4,4,2$ support budgets on the two sides both start at $32-26-4=2=v$, so neither point flip fires. MM345 at 39 starts at $39-32-5=2$ on the left and $39-32-4=3$ on the right. The first six-tuples retained by the diagnostic cuts are $(4,4,9,2,1,1)$ and $(4,4,9,4,2,2)$ respectively. The disjoint-support lower floors on their $3\times4$ slots with repetitions four and five are only 6 and 7, respectively. Neither suffices for the activation count. At MM334 cap 26, a right child of 22 would give $26-22-3=1<2$ against a left budget of two, as observed in the supplied audit. There is no such graph-free child in this replay.


## 8. Additional deductions and their status

These deductions explain the exploratory cuts. They are outside the three-module decision path.

**Point flip and the relaxed cone.** A full-grid binary point with supported test dimension $\delta$ needs at least $(v+1)\delta$ positions, by the combined row span of its diagonal contractions. When $r-L_1-t=v$ this forces $\delta=1$ and exactly $v+1$ positions. Their second labels then span exactly the block copies of a single direction $g$. They support the same test on the opposite side. A right budget below $v$ forbids this configuration.

For $n=t$ and $e\ge2$ suppose $n-i+z-1>v(t-i)$ for all $2\le i<n$, $z>v$ and $G(n,z)>v(t-1)$. A rank-$i$ test in $E$ maps its left kernel under every $B_y^\lambda$ into its right kernel by symmetry. The product dimension on the left kernel is at least $n-i+z-1$, also over the algebraic closure, so every nonzero singular member has rank one. There is such a member by the determinant on a pencil. If it is $p g^t$ and $C$ is invertible, take $u^t C=g^t$. Symmetry makes every $C B_y^\lambda u$ proportional to $p$, forcing $z\le v$ by injectivity in $y$. Thus all nonzero members have rank one. A linear space of rank-one matrices has a common factor, since adding two with independent factors on both sides gives rank two. A common left factor forces $\dim Ux\le1$ for $0\ne x\in D_N$, excluded already at $J\ge1$. With a common right factor, two independent left factors force that right factor to annihilate every $B_y^\lambda$ by symmetry, contradicting $G(n,z)>v(t-1)$. This justifies the relaxed trigger.

**Stationary binary distance.** When $e=f$, the interpolation proof in §3.4 splits $E$ into entire supported test spaces, since a word supported on a point remains in $N$ under every diagonal ratio and thus belongs to $LD_N$. These spaces admit binary rank-one bases. For every nonzero left row the evaluation of $E$ has dimension at least $t-\lfloor R/v\rfloor$ by surjectivity of the projected $\mathcal P$. For every right row in one block it has dimension at least $n-R$. The left and right factors of a binary point basis of $E$ therefore give codes obeying the two Griesmer inequalities in [feedback.py](feedback.py) whenever the respective distances are positive. The separate `projection-growth` label for $R<v$ and $e<n+t-1$ is a special case of §4.1.

**Higher exterior defects.** In each block apply $C\mapsto CB_y^\mu+(CB_y^\mu)^t$ for all basis multipliers $y$ and all $\mu$. The total image has dimension at most $R$ by symmetry on $E^{\oplus v}$. Each component on a generator of $\mathcal P$ is a bivector divisible by $A_h$. Choose one generic linear combination of components nonzero on every generator whose tuple is nonzero. Its span has a basis of at most $R$ such simple bivectors. All their column spaces together have dimension at most $2R$ and contain the respective $A_h$ for **every** nonzero tuple.

By §4.5 no high label can have zero tuple when $G(n-1,z)>v(t-2)$. In the weaker case tested in the script, $G(n-1,z)>v(t-3)$ forces each such high label to have compressed right span of dimension two. If two first directions were independent, $G(n-2,z)>v(t-3)$ forces the right spans to agree by applying the same argument to the common kernel. Their first kernels sum to the full space, contradicting $G(n,z)>v(t-2)$. This permits at most one more first direction. If the high directions thus span at most $h$ dimensions, the raw first labels there span at most $(v+1)h$ by homogenizing all vanishing minors and specializing to each block. Let $H$ count the high positions. The split rank requires
$$
 n(v+1)t\le r+(\min(v+1,t)-1)H,\quad
 (v+1)(n-h)t\le r-H .
$$
For the second inequality restrict the first input to kill the raw high labels. The split identity matrix retains the remaining first dimension times $t$ in rank. Remaining terms have rank at most one. These inequalities are safe for $R\ge2$. They add no decisive exclusion on this inventory.

**One missing equation at equality.** [refine.py](refine.py) records a further small improvement. In the higher-rank branch of §3.4 write the relation as rows $F_0,\ldots,F_v$ of joint span $G$ of dimension $g\ge2$. If $l=u$ and $ve=m+q+n$ with $e=l$, then $f=e$ and the transfer must lose the full $n$ dimensions. Its kernel is all of $K^n$ tensored with the single relation $(F_\lambda+T_\lambda F_0)_{\lambda=1}^v$ on the moving second coordinates. Thus $E$ contains all matrices with right factors in the span of these components. Stationarity gives a binary basis as above. Coefficient comparison in its constant quotient proves $K^n\otimes G\subset E$. For $g=t$ this forces $e=nt$. Otherwise projecting $E$ modulo $G$ leaves a space with no rank-one annihilator. Indeed any such annihilator would also annihilate the entire transferred image in one block, which at equality equals $\mathcal P$, using a vector on the right annihilating $G$. Section 4.1 with one block and zero residual gives $e\ge ng+n+t-g-1$. Combining this with the rank-one branch improves the cost for $(n,a,t,d)=(4,2,4,7)$ from 23 to 24, $(4,2,5,9)$ from 29 to 30 and $(5,2,5,9)$ from 35 to 36. These improvements are documented separately to keep the main punctured-space argument short.

## 9. Exact certificate interface

Only [assembly.py](assembly.py), [linear.py](linear.py) and [bounds.py](bounds.py) are required for checking a given certificate. The prototype uses an independent JSON frame. No numeric SDT opcode has been assigned and the bytes are not a claim of compatibility with the production Rust codec.

* Both files are UTF-8 JSON of at most $2^{20}$ bytes apiece. Reject duplicate object keys and nonfinite constants. The proof bytes must equal Python's `json.dumps(obj, sort_keys=True, separators=(",",":"), allow_nan=False).encode()` exactly, including no trailing newline. All expected numerical fields are integers. Booleans are rejected as integer inputs. Derived data are compared by exact canonical encoding, which also distinguishes booleans and floating-point values.
* The raw tensor has exactly `field,dims,bits`. The field string is `f2`. Dimensions $A,B,C$ lie in $1..32$. There are $AB$ words in row-major order. Bit $k$ of word $iB+j$ is the coefficient $(i,j,k)$, with no bits above the indicated width. Caller cap is an integer in $0..65535$.
* The proof has exactly `version,op,cap,bind,body`. Its version is 2 and its operation is `projection-moments-v1`. Its cap must equal the caller cap. The lowercase hexadecimal binding is SHA-256 on ASCII `sudriter-v2`, the three dimension bytes in original order, cap as eight little-endian bytes and every original word as four little-endian bytes, concatenated with no separators. All mathematical inputs are still rechecked after binding.
* The body has exactly `rect,defect,bonus,children,result`. The rectangle has `perm,a,b`, where `perm` is a permutation of $0,1,2$ giving the new factor order. The mask arrays have shapes $P\times x$ and $P\times z$, each of $P,x,z$ in $2..7$. Masks are nonzero and fit the permuted inputs. Check both list ranks and all quotient bits by §2. The derived `defect` and `bonus` are $\dim X,b_0$.
* `children` is the lexicographically ordered list of **all** positive sorted triples dominated by the sorted root, including the root grid. Each node is `[[x,y,z],L,method]`. Methods are `["flat"]` or `["chart",n,t,a,[L1,...,L(n-1)]]`. The final array denotes the $n-1$ child integers, with $a=v+1$. Recompute the recursive grid function, scanning distinct ordered triples lexicographically, starting at $yz$. From the current floor advance one unit per refuted length until an open length or the ordinary expansion size. Keep the last strictly improving method. Equal-cost ties leave the previous record intact. Punctured-space computations are derived functions of the dimensions. They carry no unverified subspace oracle.
* At adjusted cap $r$, `result` is `["child",L]` when $r<L$, `["size"]` for the ordinary expansion shortcut, or `["survives"]` upon exhaustion. Otherwise it is `[n,a,b,history,rows,reason]`. Scan distinct permutations in reverse lexicographic order with $2\le a\le b$. Rows of the final iteration are `[weight,dLeft,dRight,capacityLeft,capacityRight]` in increasing weight order. Dimensions are the per-side maxima, capacities use partner ranks $b-1,a-1$ and the sum constraint. The first conclusive reason is `["empty"]`, `["mean",lhs,rhs]` or `["moment",B,lhs,rhs]`. The entire derived body must match. Only a verified refutation accepts. An honest OPEN trace is distinguishable from an invalid proof.

### 9.1. Replay

From the extracted evidence directory, the following commands use only the Python standard library. The checker uses explicit exceptions for failed premises. Its arithmetic stays exact with Python integers. The example exclusions exit 0. An OPEN trace exits 1 and an invalid frame exits 2.

~~~bash
sha256sum --check SHA256SUMS
python3 -B assembly.py inputs/sudriter-MM444.json 38 proofs/MM444-38.json
python3 -B assembly.py inputs/sudriter-MM555.json 58 proofs/MM555-58.json
python3 -B assembly.py inputs/sudriter-MM355.json 45 proofs/MM355-45.json
python3 -B recheck.py frames known stored
python3 -B random_cut.py
~~~

For runs in the research workspace use the included Visualis wrapper with a distinct title for each run. Its telemetry dependency is separate from replay. The scripts `inventory.py`, `feedback.py`, `counts.py`, `generate.py`, `controls.py`, `random_cut.py make`, `diagnostics.py`, `refine.py`, `tamper.py` and `check_lean.py` rebuild the associated outputs. Run regeneration in a disposable copy because measurement times in `results.json` change. The raw controls and literal upper decompositions are included under [inputs](inputs/). They were copied from the supplied local ASTRA Char2 Growth materials, including its extra MM245 files. The supplied moving-products appendix also comes from those materials. Its references to other runs concern the earlier report.

### 9.2. Controls and corruption tests

| Population | Size | Result |
|---|---:|---|
| Stored frames | 31 | 20 UNSAT, 11 OPEN |
| Known upper-witness entries | 30 | 170 checked charts, all OPEN at the supplied lengths |
| Independent unrestricted random plants | 160 | No false UNSAT, all chart-discovery abstentions |
| GL-scrambled bases | 80 | OPEN at planted lengths, accepted at excluded caps |
| GL with $X\ne0$ | 80 | Same, with 30, 29, 21 cases at error ranks 1, 2, 3 |
| GL with extra output directions | 80 | Same, with bonuses 1 to 3 |
| Random residual tensors with both noise and bonus | 80 | Same, with error rank 1 and bonuses 1 to 8 |
| Restricted upper expansions | 384 | All lower costs within available surviving term counts |
| Altered inputs and proof frames | 11,162 | All rejected |
| Single-term deletions from upper witnesses | 1,157 | All rejected |

The 30 entries consist of 28 fixture entries plus two additional MM245 files. They need not be distinct decompositions. [known.json](known.json) lists each term count. Two independent XOR expansions check positive witnesses, one using individual packed output words and one using a single large integer. A planted length certifies an upper bound and need not be minimal. The unrestricted trials use dimensions 2 through 8 and 1 through 26 planted terms. The active mixed cases reuse the first 80 of these as independent tensor summands. Thus the active tests also exercise arbitrary residual products. The stored GL changes are generated by independent binary transvections and inverse-transpose changes on masks.

[The tamper counts](tamper.json) include every truncation of four frames, every scalar leaf, missing, reordered or duplicated children, invalid permutations and masks, structure and type errors, wrong caps, 1,448 changed tensor words with stale bindings and the same 1,448 changes with **freshly computed** bindings. Further tests change bonuses and defects in GL frames. Character checks use triangular inversion through axis seven and literal enumeration of rank characters for the three- and four-square cases. The 384 restricted upper tests include 49 full spaces, 41 hyperplanes and 294 higher codimensions. These controls do not replace a mathematical soundness proof.

### 9.3. Lean 4 and engineering recommendation

[Counts.lean](Counts.lean) and [lean.log](lean.log) contain the Lean 4.36.0 proofs and axiom lists. They check the MM355 integer contradiction, the MM555 mean, the direct MM444 rank-three contradiction and both one-sided moment endpoints. All assume the geometric and counting premises in their statements. The Python checker's implementation and the mathematical reduction remain trusted.

A formalization can separate the following obligations.

1. Model a tensor by its trilinear form on finite binary coordinate spaces. Prove contraction, restriction, reorientation, quotient pivot selection and the supported-word annihilator identity. Relate bit elimination to spans by induction on the list.
2. Establish evaluation-word products and the derivative stack over the fraction field of multivariate polynomials. Prove gluing and the skew bounds from the appendix. Prove binary descent before moving into the algebraic closure for the singular pencil and incidence arguments.
3. For the projective step formalize the diagonal graded pieces and multiplication-by-one-form inequality from §4.1. The proof only needs the weak field lemma for finitely generated algebras and dimension counts of monomials. Track both the proportional and singular cases in §4.4.
4. Define the grid recurrence by decreasing sum of vertex sizes and the arbitrary-space recurrence by repetition, with transposition normalized first. Model the minimum-weight induction separately using fuel $r+1$. Establish the character sums by subspace inversion, then the moment minorant by bounded finite checking.
5. Prove that the strict decoder and each computed decision imply the mathematical premises. Use signed integers for budget differences and unbounded naturals or checked widened arithmetic for powers and moment products. Treat a failed resource or range check as inconclusive. Keep discovery and all fixture names outside the soundness theorem.

**Recommendation.** Review the one-sided square proof first as a smaller independent route to both square targets. Review the four full-chart tests together for MM355. The two-pivot strengthening is valuable for rectangular cases and for the much larger square margin. The open MM344 and MM345 caps still need a mechanism that handles cheap supported points. The MM245 color result leaves a balanced configuration and other growth regimes. No repository files were changed and no implementation opcode was reserved.

