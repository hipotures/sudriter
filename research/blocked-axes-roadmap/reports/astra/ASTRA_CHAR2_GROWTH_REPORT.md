# ASTRA Round 4 | Binary growth one and two-sided support

**GO for three local bounds.** The coupled rule excludes lengths through **26 for MM334**, **31 for MM344**, and **36 for MM444** over $\mathbb F_2$. The MM334 proof includes a binary restriction-graph proof of a child bound. The other two proofs use polynomial charts and finite arithmetic.

**NO-GO for exact 33 on MM245.** The suggested growth-one case is impossible. The previous report listed the **first** feasible tuple. Its relaxation admits 27 rows at cap 32, with 86 choices after expanding both conductor dimensions. This round leaves 67. A five-second GPU sanity search retained a verified 33-term expansion and returned UNKNOWN. I have neither a length-32 witness nor an exclusion of length 32. MM255 at 38 is also open.

| Input | Requested cap | Result | Interval from this package | Rows | Six-tuples examined | Left |
|---|---:|---|---:|---:|---:|---:|
| MM245 | 32 | OPEN | 32–33 | 27 | 86 | 67 |
| MM255 | 38 | OPEN | 38–40 | 12 | 40 | 27 |
| MM334 | 26 | UNSAT | **27**–29 | 28 | 88 | 0 |
| MM344 | 31 | UNSAT | **32**–38 | 39 | 78 | 0 |
| MM444 | 36 | UNSAT | **37**–47 | 142 | 503 | 0 |

Intervals combine the strongest rejection replayed here with a literal upper expansion. Each row also has trials at the adjacent caps. An OPEN result is an inconclusive necessary-condition test. All parameter counts concern a particular chart. They count neither decompositions nor orbits of decompositions.

**Assurance.** The proof is mathematical with source-level, exact replay. Every negative decision is tied to a separate input and cap. The verifier derives the dimensions and rechecks every child. It takes no solver verdict, hidden factor, search status or table of named ranks on faith. Python and, for the graph, compiled C++ still belong to the trusted implementation. Lean 4 checked eight conditional arithmetic lemmas and 28 packed expansions. End-to-end lower soundness in Lean remains open. I would keep the opcode experimental pending independent review.

## 1. Scope and provenance of the question

The starting points were `astra_moving_gen/ASTRA_MOVING_GEN_REPORT.md`, especially sections 1, 6 and 7, and `math_round3/UNIFIED_AND_ETG.md`, where the frontier argument is numbered 5.1 in the copy on disk. The claim there of a sole survivor does not follow from the first-return result. The original `verifier.decide` exits at the first viable triple. `inventory.py` recovers the larger list. A row $(q,\rho,p,z,l,h')$ records **bounds** $l\le f\le e\le h'$. In particular $(4,4,9,0,8,9)$ initially permits $(f,e)=(8,8),(8,9),(9,9)$. The triple $(4,4,10)$ is also present at the same product dimension.

The [Justus42 status record](https://github.com/Justus42/matmul-rank-n2m/blob/8f764110248da1bc1ddf65024f876147b0f54dbe/STATUS.md) reports a length-32 construction when $2\ne0$. Its [characteristic-two discussion](https://github.com/Justus42/matmul-rank-n2m/blob/8f764110248da1bc1ddf65024f876147b0f54dbe/erkundung/n2n/chatgpt-425-char2.md) also considers multiple profiles. A bound 33 uniform over all fields would contradict that construction. The finite incidence, distance and line-cover arguments below use **binary coefficients**, a stronger hypothesis than characteristic two over an arbitrary extension field. I make no assertion that each multiblock inequality individually requires characteristic two.

These are improvements over the supplied **local** moving-products replay. For external context [Wu and Peng, section 1](https://hexagonmath.org/pdf/2612.00461v1) discuss the lower bounds 27 for MM334, 32 for MM344 and 39 for MM444. I make no priority claim. No external lower bound is an input to any certificate here.

## 2. A sufficient condition for any binary tensor

Permute the three factors of an arbitrary map $T:A\times B\to C$. The proof supplies independent binary masks $a_{\lambda i}$ and $b_{\lambda j}$ in the respective inputs, with $0\le\lambda\le v$, $1\le i\le n$, $1\le j\le t$. Write $P=v+1$. Let $C_{ij}=T(a_{0i},b_{0j})$. Form the space
\[
 X=\left\langle T(a_{\lambda i},b_{\mu j})+
                 [\lambda=\mu] C_{ij}\right\rangle .
\]
Require the $nt$ images of $C_{ij}$ to be independent modulo $X$. The checker performs binary elimination on these entries. It also checks the quotient identities if $X\ne0$. No ambient shape, tensor name, standard basis or prescribed output ordering enters the test. The condition admits arbitrary additional inputs and arbitrary extra output slices on the tested rectangle.

Let $d_0$ be the full output span dimension and put $b_0=d_0-nt-\dim X$. **The tested cap is $r=r_{\rm caller}-b_0$.** Indeed the unprojected restriction has span dimension $nt+\dim X$. From any shortest parent expansion choose $b_0$ output factors independent modulo this span and quotient by their span. This deletes at least $b_0$ terms and is injective on the restricted outputs. Restrict both inputs, recover this image by a linear left inverse and finally quotient by $X$. Thus a parent witness implies a restricted witness of length at most $r$. In particular there is no bonus for dimensions thrown away *within* the restriction.

We may now take the entries to be $[\lambda=\mu]C_{ij}$ and work in their $nt$-dimensional span. All subsequent propositions are implications of this checked restriction. Universality means soundness for every binary tensor presenting the premises. Discovery can abstain.

### 2.1. Hidden words and the inherited filters

Suppose there is a length $s\le r$ expansion, dropping zero terms. Let $\alpha,\beta$ evaluate the two lists of hidden forms into words of length $s$, and let $W$ have the output factors as columns. Products of words are coordinatewise. Extend scalars to the infinite field $K=\mathbb F_2(T_1,\ldots,T_v)$. Use
\[
 a_i=a_{0i}+\sum_{\lambda=1}^vT_\lambda a_{\lambda i},
 \qquad b_{\lambda j}'=b_{\lambda j}+T_\lambda b_{0j}\quad(\lambda>0).
\]
Write $U,V$ for the evaluation spaces of these lists, $m=vt$, $d=nt$, $k=n-1$, $h=r-d-m$. At each position the two tuples of evaluations are nonzero as formal polynomials. The products vanish under $W$. The ordinary partials of the first list against the second give $v$ disjoint copies of the independent $C_{ij}$. If $u w=0$ for $u\in U,w\in V$, then $(\partial u)w=0$ at every position. Applying $W$ removes derivatives of row coefficients. Injectivity of the partial stack forces $u=0$ or $w=0$. This also proves injectivity of both lists.

Choose a generic basis $L,u_1,\ldots,u_k$ of $U$, with $L$ nonzero at every coordinate. Define $S_i=u_i/L$, $H=\ker W$, $J_0=LV$, and $F_i:J_0\to H/J_0$ by multiplication by $S_i$ modulo $J_0$. The unknowns are
\[
 \ell=\dim UV=m+q,\quad \rho=\operatorname{rank}F_1,\quad
 p=\operatorname{rank}\big((x_{ij})\mapsto(\sum_j F_j x_{ij})_i\big)
\]
where $x$ is alternating with entries in $J_0$. Also put
\[
 Z=(V:U),\quad z=\dim Z,\quad N=\operatorname{im}W^*,\quad
 D=(N:U),\quad f=\dim D,\quad E=UD,\quad e=\dim E .
\]
Here $(Y:U)=\{x:Ux\subseteq Y\}$. In particular $L^2 Z$ is the common kernel of the $F_i$.

[BASE_LEMMAS.md](BASE_LEMMAS.md) reproduces the mathematical proofs from the supplied moving-products report, sections 2–7. They are part of the proof package. The checker uses its skew, gluing, quadric, second-conductor, three-map, transfer, width and three-row binary tests. The main inequalities used below are
\[
\begin{aligned}
 k&\le\rho\le q\le h,\\
 p&\ge (k-1)\rho+\left\lceil(k-2)(q-\rho)/2\right\rceil+
              \left\lceil(m-\rho-z)/(k-1)\right\rceil,\\
 d-kh+p&\le f\le e,\qquad ve\le m+q .
\end{aligned}
\]
The rank $\rho$ is at least $n$ in a strict rectangle with $m-1>v$ by rectangular gluing. When $k=2$, $p=m-z$ and $z\ge4$ implies $q\le2p-3$. For $k=3$ the displayed lower bound gives $2p\ge3\rho+q+2\lceil(m-\rho-z)/2\rceil$. For the dual lower bound, $LD$ is the annihilator in $N$ of the displacements $S_iH$. The map from $(H/J_0)^k$ to the outputs given by $\sum_i W S_i$ kills the skew image by commutation. Its rank is at most $kh-p$.

### 2.2. Growth on a subspace

For every $U'\subset U$ of dimension $a$ we use
\[
 \dim U'Z\ge G(a,z)=
 \begin{cases}
 0&az=0,\\
 a& z=1,\\
 z&a=1,\\
 z+2a-3& a,z\ge2.
 \end{cases}
\]
For $x\ne0$ in $Z$, multiplication by $x$ injects on $U$ since $xL\in V$ is nonzero. The logarithmic derivative argument in [BASE_LEMMAS.md, section 3](BASE_LEMMAS.md) shows that no formal quadric in $U$ vanishes on the support of $x$. Thus for independent $x,y\in Z$, $xU'\cap yU'$ has dimension at most one. Two independent simultaneous equalities $xa=yb, xc=yd$ would give the formal identity $ad=bc$. Unique factorization makes the two pairs proportional with a common ratio, contradicting injectivity on $Z$. Restrict $Z$ to the coordinates active for $U'$. This restriction is injective. Kill $z-2$ independent tests there, take the remaining pair, then add back $z-2$ dimensions via a generic element of $U'$ nonzero on the killed positions. The one-dimensional cases follow by injectivity. In particular $G(n,z)\le m$.

## 3. Coupling the two conductors

Identify $N$ with $n\times t$ test matrices through the basis $C_{ij}$. Write $\gamma=W^*$ and use $E$ also for its preimage under $\gamma$. For a position $h$ write $A_h$ for the column of its $n$ moving first evaluations and $B_h^\lambda$ for the column of its $t$ moving second evaluations in block $\lambda$. Set
\[
 \mathcal P=\langle (A_h(B_h^\lambda)^t)_{\lambda=1}^v:h=1,\ldots,s\rangle.
\]
It has dimension $\ell$ by transposition of the product map. For $x\in D$, let $\gamma(M_x(u))=ux$. For $y\in Z$, write $B_y(u)\in K^{t\times v}$ for the coefficients of $uy$ in the moving second basis. These are linear in $u$.

**Transfer and symmetry.** We have
\[
 E^{\oplus v}\subseteq\mathcal P,\qquad
 C B_y^\lambda:K^n\to K^n\ \text{is symmetric for every } C\in E,
\]
where $B_y^\lambda(u)$ is column $\lambda$. Indeed contracting $ux$ with another moving row $w$ and the raw second block zero gives
$w^tM_x(u)=u^tM_x(w)$ by commutation. Let $a_{h,k,\lambda}$ denote the raw first coefficient for position $h$. Then
\[
 \sum_h x_h a_{h,k,\lambda} A_{h,i} B_{h,j}^\mu
       =[\lambda=\mu]M_x(e_i)_{kj}
       =[\lambda=\mu]M_x(e_k)_{ij}\qquad(\lambda>0).
\]
Thus every copy of $E$ occurs separately. Pairing $ux$ and $wy$ against the raw first block $\lambda$ gives $M_x(u)B_y^\lambda(w)=M_x(w)B_y^\lambda(u)$. Applying the first swap once more gives the symmetry for $C=M_x(e_k)$, hence for its span. In particular $R=\ell-ve\ge0$.

### 3.1. A support price for a whole plane

For a binary $j$-dimensional subspace $J$ of the first directions, take all positions with $A_h\in J_K$. Equivalently **all** raw first columns there belong to $J$. Denote their number by $t_J$ and the dimension of output tests supported there by $\delta_J$. Let $L_j$ be a checked common lower bound after restricting the first input in every block to $J^\perp$. The output dimension drops by $jt$. The $jt$ tests vanishing after restriction give $jt-\delta_J$ independent relations among the projected products at the other positions. Expressing the restricted expansion in a basis of these products proves
\[
 t_J-\delta_J\le B_j=r-L_j-jt .
\]
This holds with the roles reversed and $jn$ in place of $jt$ on the right.

**Lower bound for the same difference.** If the supported tests have joint column span exactly $J_K$, then $t_J-\delta_J\ge vj$. A test $C$ contracts to the block diagonal matrix with $P$ copies of $C$. Its columns are combinations of the selected raw first labels, so those labels span $K^P\otimes J_K$. Evaluate the raw second labels at a generic decomposable input $\lambda\otimes b$ with $P$ block coefficients. Every value is nonzero, since decomposables span and only finitely many nonzero forms must be avoided. Send each selected coordinate vector to its raw first label scaled by this value, modulo $K\lambda\otimes J_K$. The resulting map has rank $vj$. It kills every supported test, since contraction gives $\lambda\otimes Cb$. This proves the price.

For $0\ne x\in D$, take the span of $A_h$ on its support. This equals the joint column span of $M_x(u)$ as $u$ varies. One containment follows by contraction with block zero. For the other, any row killing all these columns gives $M_x(w)=0$ by reciprocity and thus $wx=0$. All tests supported on the support of $x$ have columns in this same span. Their space has a binary basis since the support equations are binary. The span therefore descends to a binary $J$ of dimension $\dim Ux$. Enlarging to all positions over $J$ keeps the columns there. The lower price applies.

For a point, $\delta_J>0$ gives $t_J\ge P\delta_J$. The matrices are $p g^t$ for fixed $p$ and a $\delta_J$-space of right directions. The row spaces of their raw contractions collectively have dimension $P\delta_J$. If $B_1=v$, this forces $\delta_J=1$ and $t_J=P$. The raw second labels at those positions must span exactly the $P$ copies of a single binary direction $g$. They support a test at that right point, impossible if the right price budget is less than $v$.

Consequently, if the first $J_*$ dimensions are excluded in succession by these criteria, every nonzero $x\in D$ has $\dim Ux\ge J_*+1$. Kill $f-1$ independent coordinate tests on $D$ and add back the missing $f-1$ positions using $LD$. This proves
\[
                         f>0\quad\Longrightarrow\quad e\ge f+J_* .
\]
If $f=0$, then $e=0$.

### 3.2. Growth one forces a single growing plane

Normalize $D'=LD\subset E$. Then $E=D'+\sum S_iD'$ and $D'=\{w\in N:S_iw\in N\ \forall i\}$. In the stationary case $D'=E$, all the ratios preserve $D'$. Polynomial interpolation in the diagonal entries gives the simultaneous projectors onto equal projective first directions. Every nonzero component descends to a binary point by the support argument. At such a point every supported test belongs to $D'$ because every ratio is scalar there. Therefore a basis consists of independent binary matrices $p g^t$.

Suppose $e=f+1$. Choose $w$ with $E=D'\oplus Kw$, and write $S_i d\bmod D'=\phi_i(d)w$. Commutation implies
\[
              \phi_j(d)[S_iw]=\phi_i(d)[S_jw]\quad\bmod E.
\]
If two functionals were independent, both corresponding classes would vanish, then all would vanish. The resulting invariance of $E$ would imply $E\subset D'$. Thus the functionals span exactly one dimension. Change the displacement basis so only $S_1$ has a nonzero functional. The other $k-1$ operators preserve $D'$ and also $E=D'+S_1D'$ by commutation.

Project both spaces onto their joint eigenvalue classes for $S_2,\ldots,S_k$. Interpolation is exact on this finite list. On each class the first tuples span at most a two-dimensional space since the ratios other than $S_1$ are fixed. The sum of the dimension increases is one. All stationary components split further into binary points. The unique growing component spans exactly a plane on its active coordinates, since a single direction would make $S_1$ scalar. A generic vector in that component of $D'$ sees its whole active support, so the support argument descends the plane to the binary field. Denote the dimension in $E$ of this component by $c\ge2$. All of its matrices have columns in the plane. The other $e-c$ dimensions have a binary point basis outside it. This proves the splitting without assuming a lower bound $f-3$ for a maximal invariant subspace. The kernel of a first leakage map need not itself be invariant.

When point-supported tests are excluded, all $E$ lies over the plane. Take the $(n-2)$-dimensional common left annihilator of that plane. Symmetry forces every row of every $C\in E$ to annihilate the columns of $B_y(u)$ there. Those columns span at least $\lceil G(n-2,z)/v\rceil$ right directions. Hence
\[
                    e\le 2\big(t-\lceil G(n-2,z)/v\rceil\big).
\]

## 4. Small residual dimension and high-rank labels

Call a position high when its raw $P\times t$ second label has rank at least two. Write $H_2$ for the number of such positions, and $F_h=\langle B_h^1,\ldots,B_h^v\rangle$. These rows are the images of a generic hyperplane in $K^P$. A raw rank $b$ gives compressed rank $\min(v,b)$, since the hyperplane misses containing any fixed nonzero kernel. In this section $v\ge2$.

**Split count.** Use rows $((\lambda,i),j')$ and columns $(\mu,(i',j))$, where $j'$ is the **raw second** within-block coordinate and $(i',j)$ indexes the output. Entries are $[\lambda=\mu][i=i'][j'=j]$. Each term now has rank equal to the raw second rank, with the first and output factors on opposite sides. Thus
\[
             nPt\le s+(\min(P,t)-1)H_2 .
\]
If the moving high first directions span dimension $a$, their raw first labels span at most $Pa$. Indeed all $(a+1)$-minors of the moving list vanish identically. Homogenize and specialize to each coordinate block, including the block at infinity. Kill the raw high first labels by restriction. Every remaining term has raw second rank one and contributes rank at most one to the restricted split. This gives
\[
                         P(n-a)t\le s-H_2 .
\]

**Defect space.** On a tuple of matrices in $\mathcal P$ take, for every block $\lambda$, every $y$ in a basis of $Z$ and every $\mu$, the alternating part of $C_\lambda B_y^\mu$. For generator $h$ this gives
\[
       A_h\wedge\big(u\mapsto (B_h^\lambda)^t B_y^\mu(u)\big).
\]
Record the whole tuple, using the exterior square in characteristic two. Its image has dimension at most $R=\ell-ve$ by Section 3. For a high position with zero tuple all $B_y^\mu(\ker A_h^t)$ are annihilated by $F_h$. Therefore $G(n-1,z)\le v(t-2)$.

* If $R=0$ and $G(n-1,z)>v(t-2)$, no high position is possible. This contradicts the split when $nPt>r$.
* Suppose $R=0$ and two high directions are independent. If $G(n-2,z)>v(t-3)$, their common kernel forces the sum of their right spaces to have dimension at most two. The two spaces then coincide. The sum of the two first kernels is the whole domain. Hence $G(n,z)\le v(t-2)$. When that fails, $a\le1$ and the split count applies.
* Suppose $R=1$ and $G(n-1,z)>v(t-2)$. Every high tuple is nonzero. A common nonzero component of this line of tuples is a decomposable bivector. All high first directions lie in its two-dimensional support. Thus $a\le2$.

**The remaining two-transfer case.** Let $v=2$, $R=1$, $G(n-1,z)>v(t-2)$ and $G(n-2,z)>v(t-3)$. If $a\le1$ use the split count. Otherwise two independent high directions divide every common wedge component, so each component lies in the exterior square of their common plane. For every high $h$, the linear form paired with $A_h$ in each wedge belongs to that plane, also for zero components. Thus every $F_h$ kills every $B_y^\mu(u)$ for $u$ in the common $(n-2)$-space. Growth makes $\sum F_h$ at most two-dimensional. All are the same plane.

If one raw high rank is two, this plane is constant and binary. Every raw high label has its entire row space there, by comparing the coefficients of its moving rows. All high ranks are two, so $nPt\le s+H_2$. Restrict the right within-block input to the annihilator of this common plane. The remaining split gives $nP(t-2)\le s-H_2$.

Otherwise all raw high ranks are three. Their injective maps from the three-dimensional block space have the same generic hyperplane image. Their full images agree by coefficient comparison modulo either full image. The relative automorphism preserves the generic hyperplane and hence every hyperplane by polynomial identity. It is scalar, and over the binary field it is the identity. Thus the raw second labels agree. For two independent first directions take a nontrivial linear combination canceling their proportional defect tuples. With this fixed second label the defect is linear in the first direction. This produces a nonzero first direction of zero defect, contradicting $G(n-1,z)>v(t-2)$. The one-direction split therefore suffices in this case.

### 4.1. A square rank obstruction

Assume $n=t$, $J_*\ge n-1$, $e\ge2$, $z>v$, $G(n,z)>v(t-1)$ and
\[
           n-i+z-1>v(t-i)\qquad(2\le i<n).
\]
No such expansion exists. For $C\in E$ of rank $i$, symmetry makes all columns from its left kernel land in its right kernel. This gives an upper bound $v(t-i)$ for that product space. The elementary lower bound on it is $n-i+z-1$, valid also over the algebraic closure. Indeed absence of a zero product persists by support descent. If two words of the extended spaces have disjoint support, the two independent homogeneous linear systems of coordinate vanishings each have a nonzero solution over $K$. This would contradict injectivity over $K$. The elementary growth estimate then follows by killing $z-1$ independent tests on $Z$ active for the left subspace and adding them back. No derivative on the algebraic closure is required.

Consequently every nonzero singular matrix in the extended $E$ has rank one. There is one, by taking a homogeneous determinant on a pencil of independent elements over the algebraic closure. If $C$ is invertible and $p g^t$ is rank one, choose $u$ with $u^t C=g^t$. Symmetry gives
\[
          (C B_y^\lambda(u))^t = g^t B_y^\lambda
                    \ \in\ K p^t
\]
over the extended field, since $p g^t B_y^\lambda$ is symmetric. Injectivity in $y$ forces $z\le v$. Thus all nonzero matrices have rank one. Such a linear space has a common left or right factor, since summing two matrices with independent factors on both sides gives rank two. A common left factor contradicts the support bound on $Ux$ for $0\ne x\in D$. A common right factor with independent left factors kills all columns of $B_y$ by symmetry, contradicting $G(n,z)>v(t-1)$. The same argument for these two alternatives can be made directly over $K$.

## 5. Arithmetic closing the three caps

The following are certificate data after replay. Each child is reconstructed by looping over **all** binary annihilators in reduced row echelon form. Express outputs in the first independent basis and check equality of the resulting arrays before sharing a proof. A number in parentheses is the number of restrictions.

| Root | $(n,t,v)$ | Left child lower bounds by increasing $j$ | Right child | Left price budgets | $J_*$ |
|---|---|---|---|---|---:|
| MM334 at 26 | 3, 4, 2 | 20 (7) | 22 (15) | 2 | 1 |
| MM344 at 31 | 4, 4, 2 | 26 (15), 20 (35) | — | 1, 3 | 2 |
| MM444 at 36 | 4, 4, 3 | 31 (15), 26 (35), 16 (15) | — | 1, 2, 8 | 3 |

The right budget for MM334 is $26-22-3=1<2$. The graph proving 22 is the independently replayed child discussed below. The 26 child for MM344 uses a nested chart with a 20 child. The 16 child for MM444 is a flattening. All other listed lower bounds come from the supplied moving-products lemmas. They do not depend on the new root conclusions.

**MM334.** We have $3\le p=8-z$, $q\le6$, $f\ge p$, $e\ge f+1$, $2e\le8+q$. If $z\ge4$ then $q\le2p-3$. If $e=f+1$, the growing-plane bound yields $e\le8-z$, impossible. The remaining possibilities have $z=3,R=0$ or $z\ge4,R\le1$ by integer substitution. For $z=3$, $G(1,3)=3>2$ and $G(3,3)=6>4$, forcing $a\le1$. This requires both $36\le s+2H_2$ and $24\le s-H_2$, impossible for $s\le26$. For $z\ge4$, $G(2,z)>4$ and $G(1,z)>2$. Saturation excludes all high positions or the one-defect argument applies. The rank-two right alternative would require $36\le s+H_2$ and $18\le s-H_2$, again impossible.

**MM344.** Here $4\le\rho\le q\le7$, $f\ge p-5$, $2e\le8+q$ and positive $f$ costs two extra dimensions. The three-map lower estimate for $p$ in Section 2 and $z\ge2\Rightarrow 8-z\ge5$ force $z\ge2$ and $R=0$. Now $G(3,z)\ge5>4$ and $48>31$, giving the saturation contradiction.

**MM444.** We have $4\le\rho\le q\le8$, $f\ge p-8$, $3e\le12+q$ and positive $f$ costs three extra dimensions. The same skew estimate with $m=12$, along with $z\ge2\Rightarrow 12-z\ge5$, gives $e\ge4$ and either $z\ge6$ or $z\ge4,R\le1$. In the first case Section 4.1 applies. For ranks two and three the elementary lower bounds are at least 7 and 6 versus upper bounds 6 and 3. In the second case $G(3,z)\ge7>6$. Saturation is impossible. One defect forces $a\le2$, so $64\le s+3H_2$ and $32\le s-H_2$, impossible at 36.

These reductions use fewer inequalities than the full checker. `Counts.lean` proves the three arithmetic implications and the split contradictions. `audit.py` independently loops over a larger integer system and records the surviving $(z,R)$ before geometry in `audit.json`. The richer checker assigns each full tuple to its first rejection.

| Root | Reason counts |
|---|---|
| MM334 | 54 support, 26 growing-plane width, 3 one-defect right, 2 saturation, 3 one direction |
| MM344 | 75 support, 3 saturation |
| MM444 | 483 support, 15 square rank, 2 one-defect left, 2 saturation, 1 common right factor |

### 5.1. What the graph verifies

[GRAPH_KERNEL.md](GRAPH_KERNEL.md) includes the proofs for the binary child, extracted from the earlier local MM333 report. In brief, for every subspace $F$ of the first label space a length-$s$ decomposition has at most $s-L(F^\perp)$ terms in $F$. Restricting kills precisely those terms. Each proposed edge transports a hyperplane to a lower-dimensional child by verified invertible slice actions. Check the entire graph and derive the bounds in increasing dimension from zero.

Elementary flattenings, support loss, contraction capacities and square-zero pencils handle some nodes. At the others, exhaust admissible multiplicities and residual rank-one assignments with verified symmetry reductions. Each deletion updates all active contractions by XOR. Tight residual rank forces both factors to lie in the appropriate column and row spaces and the rank to drop. With slack one, at least one of the two membership conditions is necessary. A shortest decomposition has independent factors on both sides within each repeated-label block, allowing the basis reductions specified in the appendix. A budget exit or an unverified shard cannot prove a bound.

The replay checked **496 nodes, 15,311 edges and 186 exhaustive trials**. Its root split has rank 27. At cap 21 the child bounds allow at most one copy of each weight-one first label and zero copies of heavier labels. The total available split weight is at most 21. This certifies the child bound 22 from the supplied bits. The name of this tensor is never queried by the graph evaluator.

## 6. Binary growth one, points and triangles

For this section $v=1$, so $\mathcal P$ is a space of $n\times t$ matrices. Evaluating it on any nonzero first direction surjects onto $K^t$ by the no-zero-product property. The analogous statement holds on the other side. In particular at most $q=\ell-t$ independent matrices can have their columns in any fixed first hyperplane.

### 6.1. The proposed MM245 survivor

Here $n=4,t=5,\ell=9,q=4$. For $e=f+1=9$, let $c\ge2$ be the growing component from Section 3.2. Its binary plane is contained in three hyperplanes. Each of the $9-c$ other point matrices occurs in one of these. Thus $3c+9-c\le3\cdot4$, contradicting $c\ge2$. This works at $z=0$ and requires no separate invariant-dimension conjecture.

For $f=e$, use the binary point basis. If the hyperplane counts are $h_H$, then
\[
        \sum_H h_H=7f,\qquad
        7f+3f(f-1)\le\sum_H h_H^2\le 4\cdot7f.
\]
There are 15 hyperplanes. Repeated points only raise the pair count. The first moment excludes $f=9$. For $f=8$ equality requires every count to be 0 or 4, with one empty hyperplane. Each generator $(p+Tq')(g+Th')^t$ has its first direction in at least three binary hyperplanes since it has only two binary coefficient vectors. In one of these the four basis matrices already fill the allowed intersection. Thus every generator belongs to $E$, contradicting $\ell=9>8$. This disposes of **all** rows at $\ell=9$. In the program some of these are rejected earlier by the distance bound.

In general the point moment counts use $2^n-1$, $2^{n-1}-1$, $2^{n-2}-1$ for total hyperplanes, incidence at a point and incidence at two distinct points. For a growing plane the counts through that plane and through the plane plus an outside point are $2^{n-2}-1$ and $2^{n-3}-1$. These formulas explain `binary_shadow`.

### 6.2. A two-sided distance bound

Suppose an $a\times b$ space with the same evaluation surjectivity has a spanning list of at most $l$ elements, of which all but at most $u$ are binary rank-one matrices. Pad the uncontrolled part to $u$ if needed. The first factors of the controlled part form columns of a binary generator matrix. A nonzero binary row must meet at least $b-u$ such columns or surjectivity fails. When $b>u$ this gives
\[
      l-u\ge \sum_{i=0}^{a-1}\left\lceil (b-u)/2^i\right\rceil .
\]
Interchange $a,b$ for the other bound. For completeness, choose a minimum-weight word of weight $D$ and puncture its support. The dimension drops by one. Every independent word and its translate by that word have weight at least $D$, so at least $\lceil D/2\rceil$ entries remain. Induction gives the displayed Griesmer bound.

For $e=f$ take $(l,u)=(\ell,\ell-f)$. For growth one project the first factor modulo the growing plane. This preserves surjectivity for the reduced dimensions and leaves at most $e-2$ point matrices plus $\ell-e$ other generators. Thus take $(a,b,l,u)=(n-2,t,\ell-2,\ell-e)$. These are upper budgets, so extra dependencies only strengthen the obstruction.

### 6.3. Binary triangles under full stationary transfer

Let $f=e=\ell<nt$. Then $\mathcal P=E$ has a binary basis. At each position write the moving pair as $p+Tq',g+Th'$. Coefficient comparison in the binary quotient by $\mathcal P$ shows that
\[
             pg^t,\quad q'(h')^t,\quad(p+q')(g+h')^t
             \quad\text{all belong to }\mathcal P .
\]
In the quotient write $\lambda_h=[q'g^t]=[p(h')^t]$. These classes span the entire $nt-\ell$ dimensional quotient. For any test matrix $C$, contraction of its word against raw first block one and raw second block one gives $C=\sum_h\gamma(C)_h q'_h g_h^t$. Equivalently this is the full ordinary derivative evaluated at zero. A nonzero class requires both pairs independent, and the three displayed matrices are then independent. Projecting away their left plane or their right plane removes at least three dimensions from a point-spanned space. Apply Section 6.2 at $(n-2,t,\ell-3,0)$ and, if $t\ge3$, at $(n,t-2,\ell-3,0)$. This eliminates three full stationary rows on MM255.

### 6.4. The nine-line check

For $n=4,t=5,\ell=11$, quotient by a single first point. The remaining first dimension is three and the distance bound requires at least $5+3+2=10$ point generators. Therefore the subspace at any one first point has dimension at most one. Every occupied $x$ has a unique nonzero binary partner $g_x$. A nonzero triangle gives a binary line $\{x,y,x+y\}$ with $g_{x+y}=g_x+g_y$. At any of its vertices $x$ the class is represented by $y g_x^t$. The choice of the other endpoint leaves the class unchanged. Nine independent classes require nine distinct lines. At each common vertex their other endpoints must be independent modulo that vertex.

`lineproof.py` starts with the empty set and extends by every unused binary line. A candidate may be discarded as equivalent only by applying an explicitly invertible binary map. Every extension of an equivalent parent is transported to an extension of its retained representative. At a prefix take the vector space $W_0$ freely generated by occupied points, modulo the three-term line sums. Any possible $g_x$ assignment factors through it. In $K^n\otimes W_0$ check nonzero generators and independence of the cross classes modulo the span of $x\otimes g_x$. Failure persists under every further quotient and every extension of the prefix. This justifies early pruning.

The retained prefix counts at depths 1 through 9 are **1, 2, 5, 13, 32, 77, 90, 36, 1**. The last representative has $\dim W_0=6$. For an image of dimension $b\le5$ the node matrices have rank at least $\max(b,\dim\langle x\rangle)$ by contraction on either side. Require this rank plus nine to fit in $4b$. Enumerate every remaining kernel by binary reduced row echelon bases. Postcomposition with an injective map does not change any of the ranks. All **714** kernels fail. `lines.json` records the representative. No orbit count in this paragraph is trusted by replay.

This excludes the full stationary $\ell=11$ case, including eight rows here. The generic implementation only invokes this expensive test when the distance inequality proves uniqueness, the dimensions are small and at least nine independent classes are required. Omitting it elsewhere is conservative.

### 6.5. What survives

| Input | First remaining $(q,\rho,p,z,f,e)$ | By $\ell$ | By $e-f$ |
|---|---|---|---|
| MM245 | $(5,4,9,1,8,8)$ | 10 gives 11, 11 gives 16, 12 gives 40 | 0 gives 34, 1 gives 24, 2 gives 8, 3 gives 1 |
| MM255 | $(5,5,15,0,8,8)$ | 10 gives 5, 11 gives 5, 12 gives 7, 13 gives 10 | 0 gives 15, 1 gives 8, 2 gives 4 |

For MM245 the first-failure counts are 1 binary span, 1 growing quotient, 9 distance and 8 line cover. For MM255 they are 4 growing quotient, 6 distance and 3 triangles. The full lists are in `verified.json`. MM245 still admits, for example, $(5,4,10,0,9,10)$ with growth one and $z=0$. The full stationary $\ell=12$ rows also remain. At that dimension quotient by a point permits **two** independent partners. The uniqueness premise in the line proof fails. A search imposing one partner per point there would risk a false exclusion.

## 7. A further exact reduction for full stationary saturation

This result gives a finite target for some remaining rows. It is separate from the negative checker. Let $v=1$, $f=e=\ell$ and $r=nt+\ell$. Color the three binary projective points by nonzero vectors $a\in\mathbb F_2^2$. Write $\tau$ for the swap of the two coordinates. A raw first and second pair defines the homogeneous quadratic matrix
\[
           Y(\theta)=A(\theta)B(\tau\theta)^t .
\]
The three samples are at $\theta=\tau a$. A homogeneous binary quadratic is determined by the two coordinate samples and their sum-point sample.

**Necessary configuration.** There is an internal direct sum $\mathcal P=P_1\oplus P_2\oplus P_3$ of binary rank-one-spanned spaces of total dimension $\ell$. There are $nt-\ell$ raw pairs, both raw ranks two, whose three samples lie in the respective $P_a$. Their cross classes from Section 6.3 form a basis modulo $\mathcal P$.

**Proof.** Split on the raw first label, reversing the sides of Section 4. The number of rank-one first labels is at most $2(s-nt)\le2\ell$. The stationary point tests of total dimension $\ell$ use at least $2\ell$ such labels by Section 3.1. Thus equality holds, all such labels are accounted for, and each point $p$ with right space $G_p$ of dimension $\delta$ uses exactly $2\delta$ terms. The remaining $nt-\ell$ pairs must supply the entire cross quotient of Section 6.3. All have both ranks two.

At $p$ the raw right labels form a basis of $\mathbb F_2^2\otimes G_p$. Write the raw first labels as $a_i\otimes p$. For $g\in G_p$ write $\gamma_i(g)$ for the coordinate of the supported test $p g^t$. Factoring off $p$, its raw contraction is $I_2\otimes g$. Hence the basis dual to the raw right labels consists precisely of $a_i\otimes\gamma_i$. Indeed applying dual functional $i$ to the right of that contraction gives the two coordinates of $a_i\gamma_i(g)$.

Let $\Gamma_a$ span the $\gamma_i$ with $a_i=a$ and $S_a=\Gamma_a^\perp$ inside $G_p$. Independence of the dual basis gives $\sum\dim\Gamma_a=2\delta$ and $\bigcap\Gamma_a=0$, since the three binary directions sum to zero. Therefore $G_p=\bigoplus_a S_a$. Fix $g\in S_a$ and write $b,c$ for the other two directions. In the contraction for $g$ only the $b,c$ terms occur. Combining the right labels with their test coefficients in these two groups gives respectively $\tau c\otimes g$ and $\tau b\otimes g$, the dual directions to $b,c$. The first group alone gives a polynomial with sample $pg^t$ in color $a$ and zero in both other colors. The second group gives the same samples.

Thus the span of the sample triples contains $\ell$ independent elements supported in single colors. Its dimension is at most $s-nt=\ell$ since all $nt$ output-test words annihilate these triples. This gives the claimed spaces with the stated direct sum by independence of the point basis.

**Converse construction.** For each rank-one basis element $pg^t\in P_a$, use the two raw pairs
\[
       (b\otimes p,\tau c\otimes g),\qquad
       (c\otimes p,\tau b\otimes g).
\]
Their sum gives the diagonal test $I_2\otimes pg^t$. Each alone supplies the single-color sample. Cancel all three samples of each proposed double pair by adding such individual pairs in the span. Zero samples imply zero quadratic, hence zero off-diagonal blocks and equal diagonal blocks. The adjusted diagonals represent the prescribed cross classes modulo $\mathcal P$. They complete a basis of all diagonal tests. Inverting that basis supplies actual output weights with at most $2\ell+(nt-\ell)=nt+\ell$ terms. Here span operations reuse the fixed pair list. The point basis already has supported words on the corresponding raw first directions, so full stationary transfer holds for this construction.

For MM245 at $\ell=12$ this asks for **eight** independent cross classes. Each color dimension $d_a$ is at least three. In fact one can represent every cross class with its first factor from the given color, so $nt-\ell\le(t-1)d_a$ by accounting for $P_a$ itself in that span. The other side gives $nt-\ell\le(n-1)d_a$. The possible sorted color dimensions are $(3,3,6),(3,4,5),(4,4,4)$. A color space may contain additional rank-one elements beyond its chosen basis. Exhausting just the basis elements would be unsound.

`colors.py` implements the converse and checks the resulting arrays by complete XOR expansion. `colorcheck.py` exercised 40 systems obtained by binary changes of basis on disjoint $2\times2$ blocks, and rejected 120 malformed systems. These are construction tests. I did not exhaust the three color dimension patterns for MM245, and this result covers only the saturated stationary regime.

## 8. Clean replay and measured work

The archive [ASTRA-Char2-Growth-evidence-v1.zip](ASTRA-Char2-Growth-evidence-v1.zip) contains the checker sources, raw binary tensors, certificates, proposed graph, witnesses, logs, Lean files and both proof appendices. Extract to a new directory. No repository checkout or network access is needed for lower replay. No precompiled verifier is shipped.

On the research host with `~/.local/bin/visualis-protocol`, these commands rebuild and run the complete suite. The launcher writes experiments into the designated spool. Run the Lean group with Lean 4.36.0, setting `LEAN` to the executable if it is installed elsewhere.

```bash
sha256sum --check SHA256SUMS
bash recheck.sh build frames core controls audit
bash recheck.sh lean
```

The replay used a fresh directory without any shared objects or old benchmark outputs. All 15 frames regenerated byte for byte. The verifier itself has no telemetry dependency. For a minimal source-only replay in a separate environment, compile the two graph helpers once and give each caller input, cap and frame explicitly. Python assertions must be enabled. The last two examples intentionally exit with status 1.

```bash
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
for unit in separate engine
do
  g++ -std=c++20 -O3 -march=native -fPIC -shared "graph/$unit.cpp" -o "graph/$unit.so"
done
python3 -B coupling.py inputs/sudriter-MM334.json 26 coupled/MM334-26.sdt graph/bound.sdt
python3 -B coupling.py inputs/sudriter-MM344.json 31 coupled/MM344-31.sdt
python3 -B coupling.py inputs/sudriter-MM444.json 36 coupled/MM444-36.sdt
python3 -B coupling.py inputs/sudriter-MM245.json 31 coupled/MM245-31.sdt
python3 -B coupling.py inputs/sudriter-MM255.json 37 coupled/MM255-37.sdt
python3 -B coupling.py inputs/sudriter-MM245.json 32 coupled/MM245-32.sdt
python3 -B coupling.py inputs/sudriter-MM255.json 38 coupled/MM255-38.sdt
```

Only a normal **exit 0 with UNSAT** proves the lower decision. OPEN gives exit 1. INVALID gives exit 2. A crash, resource limit, interrupted trial, missing dependency or incomplete graph supplies no exclusion. The CLI may stop at the first viable tuple. `bench.py` requests the full diagnostic list, with a conservative OPEN cutoff of 4,096 survivors. None of the 15 measured runs hit that cutoff. The single-case commands do not read `verified.json`.

### 8.1. Timings

AMD Ryzen 9 7950X3D, Python 3.14.4, GCC 15.2, Linux, 12 requested graph workers. Six calls per cap. Times include reading the main tensor and frame, checking children and computing all diagnostics. The graph bytes were loaded once before timing. Compilation and Visualis publication are excluded. The first call at the requested cap includes all graph or line enumeration for that root. The following column is the median of five additional calls with process-local memoization. In particular the 3 ms figure **cannot** replace the cold graph replay.

| Root | Frame bytes | Graph bytes | First ms | Warm median ms | At cap minus one / plus one |
|---|---:|---:|---:|---:|---|
| MM245 | 662 | 0 | 1,727.08 | 4.68 | UNSAT / OPEN |
| MM255 | 695 | 0 | 8.68 | 8.57 | UNSAT / OPEN |
| MM334 | 572 | 149,880 | 20,863.63 | 3.05 | UNSAT / OPEN |
| MM344 | 937 | 0 | 8.32 | 8.55 | UNSAT / OPEN |
| MM444 | 906 | 0 | 19.52 | 19.05 | UNSAT / OPEN |

The graph itself took 20.846 s. The graph cache keys on the exact child bytes, cap and graph bytes. The line cache uses the finite dimension parameters. No verdict is loaded from disk. [verified.json](verified.json), [audit.json](audit.json), [verification.log](verification.log) and [controls-final.log](controls-final.log) give the full records.

### 8.2. Positive and negative controls

All upper terms are checked for range and nonzero factors, then expanded by coordinatewise XOR and an independent packed-integer assembly. The matrix multiplication inputs were also checked against the entry formula in the audit harness. Only the harness, fixture generator and frame proposer know case names.

| Positive controls | Tested lengths |
|---|---|
| MM234 through MM239 | 20, 25, 30, 35, 40, 45 |
| MM244, MM245, MM255 | 26, 33, 40 |
| MM333, MM334, MM344 | 23, 29, 38 |
| MM444 | 47 and 49 |
| SS4 | two separate length-32 lists |
| Additional controls | MM222, MM223, MM233, MM246, MM247, MM248, MM335, MM345, MM355, MM445, MM455, MM555 |

* **28 known term lists.** All expanded exactly. All 103 applicable coupled chart calls stayed OPEN at the supplied lengths. The full graph-backed MM334 frame also stayed OPEN at 29 in the benchmark. For MM222, MM223 and both SS4 lists, the coupled proposal search found no accepted chart. Both SS4 expansions still received the exact upper checks and a negative applicability check.
* **128 active random plants.** With seed 2027010204, permute known lists and apply invertible random transvections. In 96 cases extend by extra slices and output directions. Every produced tensor had a valid chart, stayed OPEN at its planted length and verified a separate smaller excluded cap. These trials omit the expensive graph child and use a correspondingly weaker MM334 bound.
* **64 further plants with noise in the tested rectangle.** Random rank-one slices in new output coordinates and random basis changes require a nonzero quotient $X$. Its dimensions 1, 2, 3 and 4 occurred 20, 16, 12 and 16 times. All 64 accepted their smaller excluded cap and stayed OPEN at their planted lengths.
* **160 unrestricted plants.** Draw each dimension from 2 through 8 and 1 through 26 independent random nonzero triples. All reconstructed. Discovery found no applicable moving chart. These are abstentions. They provide no evidence for the strength of the theorem on unstructured inputs.
* **6,952 negative checks.** This includes 3,772 proper truncations, 966 bit changes with freshly rebound tensors, 460 coefficient changes, inflated child bounds, missing or surplus graphs, graph changes including recomputed outer hashes, duplicate keys, invalid ranges, false claims, OPEN boundary rebindings and 1,091 single-term deletions from upper lists. Every negative test declined the corrupted claim. The separate color suite added 120 malformed systems.

There were **zero observed false UNSAT decisions**. These tests are regression evidence. The universal claim rests on the proofs and correct implementation. Stored inputs and outputs include `positive.json`, `active.json`, `noisy.json`, `free.json`, `tamper.json` and `colorchecks.json`.

### 8.3. Sanity search at length 32

A pre-existing CUDA Sudriter executable was run from scratch space with the verified MM245 33-term seed, cap 32, two CPU threads, GPU auto, a five-second limit and a five-second warmup. The RTX 4090 performed **2,654,066,061 flips**, 1,251 batches. It reported TimeLimit, UNKNOWN, zero proof nodes, and upper 33. The emitted witness re-expanded correctly. See `quick.log`, `seed33.json` and `quick.json`. This is a short heuristic sanity check. It contributes no lower-bound evidence.

## 9. SDT v2 proposal

The implemented outer prototype is a **canonical JSON** envelope. It is not installed in the Sudriter decoder. The external API takes tensor bytes, cap, proof bytes and at most one graph blob. Validate lengths and strict integers first. Each file is capped at 1 MiB. Tensor fields are `field="f2"`, `dims=[a,b,c]` and row-major `bits`, bit zero first. Each dimension is in 1 through 32 and the cap is in 0 through 65,535.

```text
Envelope = {version:2, op:"coupled-products", cap, bind, body}
Body     = {perm:[i,j,k], a:[[mask]], b:[[mask]], children:[Child]}
Child    = {side:0|1, j, lower, method:"chart"|"flat"|"graph", proof}
```

`bind` is lowercase SHA-256 of ASCII `sudriter-v2` followed by the three one-byte dimensions, cap as eight little-endian bytes and each entry as four little-endian bytes. The decoder compares the caller cap separately and requires exact re-encoding with sorted keys and compact separators. It rejects duplicate keys, unknown fields, booleans in integer positions and extra bytes. The graph reference is a content digest. Graph replay separately compares the actual child and cap against its own header and verifies every mathematical assertion. A digest alone establishes no mathematical premise.

For the root the implementation supports $2\le P\le7$, $3\le n\le6$, $2\le t\le10$, $n\le vt\le28$ and at most six distinct side/dimension children, $1\le j\le3$ on a side of dimension at most six. For a chart the proof is a full earlier moving-products body. For a flattening it is null. For a graph it is a digest of the supplied auxiliary frame. Children are derived from the quotient restriction, never supplied as replacement tensors. No field exists for $q,\rho,p,z,f,e$, accepted ranks, orbit counts or an asserted final verdict.

For a native SDT v2 extension I would allocate a fresh rule tag through the registry and retain the standard tensor binding. Encode lengths and dimensions with minimal bounded varints, masks as fixed-width little-endian words, and each child as a length-delimited verified subproof. Encode the graph once in a length-delimited section with a bounded index. Reject trailing bytes, cycles, duplicate side keys, noncanonical integers and unconsumed sections. Recompute the quotient and every lower implication before returning success. Resource exhaustion must return an inconclusive result. No tag reservation or repository change was made.

## 10. Lean 4 status and next proof obligations

`Counts.lean` uses signed integer arithmetic and `omega` for the three broad reductions, the three split contradictions, growing-line incidence and binary point moments. `Fixtures.lean` reconstructs the 28 packed arrays with `decide +kernel` and checks lengths, widths and mask ranges. Both files compiled with warnings as errors using Lean 4.36.0, in 0.418 s and 3.814 s respectively. The logs show the reported axioms. No `sorry` or native decision oracle is used. A packed identity still needs a theorem relating the packed representation to the tensor semantics.

A proof architecture for the remaining work is as follows.

1. Define `Expansion T s` over `ZMod 2` by sums of pure tensors on finite index types. Prove the XOR, orientation, linear restriction, quotient and support-loss lemmas. Prove correctness of row reduction, canonical coordinate extraction and the subspace iterator.
2. Model the moving columns over the fraction field of a multivariate polynomial ring. Establish the formal derivative, generic-rank and no-zero-product lemmas there. Extend only the rank arguments requiring an algebraically closed field, using support descent.
3. Define both conductors as submodules of functions on the term index. Formalize the skew map, transfer embedding, joint support, commuting diagonal projectors and the rank-one leakage map. Prove the finite price and defect inequalities with `finrank`.
4. Implement a small verified check for binary point codes and line arrangements. For a faster untrusted proposer, allow a parent-extension cover with explicit invertible transporters and recomputed quotient ranks. Formalize the graph by dimension induction with exhaustive local covers or a verified residual recursion.
5. Compose these lemmas with a theorem of the following form, with the input and target cap independent of the bytes. A separate refinement theorem must connect the production decoder and arithmetic to these definitions.

```lean
-- Interface sketch only
theorem coupled_sound (T : BinaryTensor) (r : Nat) (w : Certificate)
    (h : checkCoupled T r w = .unsat) :
    ∀ s ≤ r, ¬ Nonempty (Expansion T s)
```

## 11. Sources and handoff

The base checker and data came from the supplied local `astra_moving_gen` material and its earlier ASTRA Frontier controls. The restriction graph, binary algebra and C++ search sources came from `astra_mm333_22`. The graph entry point was adapted to accept the reconstructed child. The inherited boundary data file is included only for context. The two proof appendices preserve the respective source arguments and local notation. The root coupling, quotient handling, binary incidence and line proofs, color construction, harnesses and conditional integer reductions are isolated in this scratch package.

The seed and several other expansions use [AlphaTensor binary factorizations](https://github.com/google-deepmind/alphatensor/blob/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms/factorizations_f2.npz), © 2022 DeepMind Technologies Limited, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The inherited preparation reduces modulo two, transposes output indexing and packs masks. Additional cases use reorientation, concatenation or tensor products. The rectangular controls in `inputs/rect.json` record the upstream [MM236](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper3x2x6.lean) and [MM244](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper4x2x4.lean) witnesses. The two SS4 lists accompany the explicitly supplied SS4 input.


The recorded baseline was Sudriter `6f9ee12421feb5940c85b29f1c256bace8dad237` and Nodus `2541d7c363b5608022743290662ab6a8241d5567`. Sudriter HEAD changed during the study, including to `8b51d7feea8b14131d98991fbd28e1d03d118ab5` on a later read. The executable was already present. I made no edits, builds, commits or pushes in either repository. The native helpers were built only in the requested scratch directory.

The isolated Visualis spool held **61 experiments and 123 measurements**. All layouts passed validation. There were 56 completed runs and five failed development attempts, retained for audit. These involved initial child generation, two positive-control runs with overly large diagnostics, a Lean warning and an incorrect block index in the first color constructor. The corrected versions passed. [experiments.json](experiments.json) indexes the runs. I moved the entire spool, including pending records, to `visualis/` under the requested scratch root and confirmed that no `/tmp/astra_char2_growth*` path remained. Central ingestion was not confirmed.

**Decision.** The three multiblock exclusions are ready for independent mathematical review and formalization. Keep both two-block targets open. The most concrete remaining finite task is to determine whether the three-color system of Section 7 admits eight independent classes in dimensions four by five. A positive configuration would immediately produce an actual length-32 expansion. A negative answer there would still leave the other 57 MM245 tuples in this relaxation.

