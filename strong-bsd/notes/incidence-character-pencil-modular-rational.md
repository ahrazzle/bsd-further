# The rational dyadic test on sparse nonnegative coefficients

**Research draft, 20 December 2026.** The proposed obstruction concerns a fixed averaging procedure. The program checks finite normalizations and numerical interpolation. The sign and asymptotic rate require the argument below. The note has no Lean verification or external review.

The fixed rational averaging procedure of [`rational-torsor-scale.md`](rational-torsor-scale.md) has an obstruction for sparse nonnegative coefficients. It needs no choice of a new test function. The result also determines a sign of the excursions and their exponential rate.

## 1. Statement

Fix an integer $`b\ge0`$, let $`d_b(m)`$ count ordered positive factorizations with $`b`$ factors and use $`d_0(m)=\mathbf1_{m=1}`$. For each $`n\ge1`$ let
```math
U=\prod_{i=1}^n(1+j_i/n^2),\qquad
 J_n(s)=\frac1{n^2}\sum_{j=1}^{n^2}(1+j/n^2)^s ,
```
where the $`j_i`$ are independent and uniform in $`\{1,\ldots,n^2\}`$. Define the same finite rational kernels as in that note,
```math
K_{n,b}(x)=\mathbb E\sum_{m\ge1}\frac{d_b(m)}m(1-mx/U)_+^n,
  \qquad D_{n,b}(x)=\tfrac12 K_{n,b}(x/2)-K_{n,b}(x).
```
Take $`a_d\ge0`$ with summatory function $`A(Y)=\sum_{d\le Y}a_d`$ satisfying
```math
A(Y)=o(Y),\qquad A(Y)\ge Y(\log Y)^{\delta-1+o(1)}
                  \qquad(Y\to\infty),\qquad 0<\delta\le1 .           \tag{1}
```
For the lower bound it suffices that for every $`\epsilon>0`$ one has $`A(Y)\gg_\epsilon Y(\log Y)^{\delta-1-\epsilon}`$ for all sufficiently large $`Y`$.

**Theorem.** Write $`\mathcal S_n(a)=\sum_{d\ge1}a_d D_{n,b}(d)`$. Then
```math
\boxed{\begin{aligned}
       \mathcal S_n(a)&=o\big((3/2)^n/n\big),\\
       \limsup_{n\to\infty}
          n^{3-\delta+\epsilon}(2/3)^n\big(-\mathcal S_n(a)\big)
                       &=+\infty\qquad(\epsilon>0).
  \end{aligned}}                                                    \tag{2}
```
In particular the $`n`$-th roots of the negative parts have limsup $`3/2`$. The hypotheses allow the density in an individual short interval to vary arbitrarily subject to (1). We do not assert divergence for every $`n`$.

## 2. The effective positive scale

Normalize at the pole of the constant-coefficient series. Set
```math
A_n(h)=\frac{n+1}{J_n(1)^n}\sum_{d\ge1}a_d h^{-1}K_{n,b}(d/h),
     \qquad A_n=A_n(1),\qquad S_n=A_n(2)-A_n(1).
```
We claim
```math
A_n(1),A_n(2)=o(1),\qquad
         A_n\gg_\epsilon n^{\delta-1-\epsilon}.                    \tag{3}
```
Indeed tilt the law of $`U`$ by the density $`U/J_n(1)^n`$, denoting the new expectation by $`\mathbb E_*`$. Then exactly
```math
A_n(h)=\mathbb E_*\sum_{m\ge1}\frac{d_b(m)}{m^2}
                 W_n(hU/m),\qquad
 W_n(y)=\frac{n+1}{y}\sum_{d\ge1} a_d(1-d/y)_+^n .
```
Thus the effective interval in $`d`$ at fixed $`U,m,h`$ has length of order $`hU/(mn)`$. In fact with $`z=y/n`$ we have
```math
W_n(y)\le\frac{2}{z}\sum_{d\ge1} a_d e^{-d/z}
             =\frac2{z^2}\int_0^\infty A(u)e^{-u/z}\,du .
```
The right side is uniformly bounded by $`A(u)\ll u`$ and tends to zero as $`z\to\infty`$ by (1) and dominated convergence. For $`0<c_0<\log(3/2)`$, the tilted probability of $`U<e^{c_0n}`$ is at most $`e^{c_0n}/J_n(1)^n`$, exponentially small since $`J_n(1)=3/2+1/(2n^2)`$. This proves the upper assertion of (3) by fixing $`m`$ first and using $`\sum_m d_b(m)/m^2=\zeta(2)^b`$.

For the lower bound keep $`m=h=1`$ and $`e^{c_0n}\le U\le2^n`$. For $`n\ge2`$ the kernel is at least $`1/4`$ on $`d\le U/n`$, since $`(1-1/n)^n\ge1/4`$. Thus $`W_n(U)\ge (n+1)A(U/n)/(4U)`$. Here $`\log(U/n)\asymp n`$ uniformly, giving (3) by (1). This also proves the first part of (2), since $`S_n=(n+1)\mathcal S_n(a)/J_n(1)^n`$ and $`J_n(1)^n=(3/2)^n(1+O(1/n))`$.

## 3. Expressing a consecutive difference by six dyadic differences

We show that for all large $`n`$ there are real $`c_{n,j}`$ with limits $`c_j`$ for $`0\le j\le5`$, such that
```math
\begin{aligned}
    A_{n+1}-A_n &=\sum_{j=0}^5 c_{n,j}S_{n+j}+O(n^{-3}),\\
          \sum_{j=0}^5 c_j&=\frac{J'(1)}{J(1)\log 2}>0,
                  \qquad J(s)=\int_1^2 u^s\,du .
 \end{aligned}                                                       \tag{4}
```
This step uses only $`a_d\ge0,\ A(Y)\ll Y`$.

Write
```math
F(s)=\sum_{d\ge1}a_d d^{-s},\quad
 B_n(s)=\frac{n!}{s(s+1)\cdots(s+n)},\quad
 \Phi_n(s)=(n+1)B_n(s)\left(\frac{J_n(s)}{J_n(1)}\right)^n .
```
On the line $`\Re s=\sigma_n=1+1/n`$, partial summation gives $`|F(s)|\le F(\sigma_n)\ll n`$. By the beta integral and Mellin inversion,
```math
A_{n+j}(h)=\frac1{2\pi i}\int_{(\sigma_n)}
                F(s)\zeta(1+s)^b h^{s-1}\Phi_{n+j}(s)\,ds .        \tag{5}
```
The line is the same for all $`j`$ under consideration. All series and integrals here converge absolutely, by $`B_{n+j}(\sigma_n+iv)=O_n((1+|v|)^{-n-j-1})`$ and boundedness of $`J_{n+j}`$ on this line.

### Matching the Taylor coefficients at one

Near $`s=1`$ let $`R_{n,j}=\Phi_{n+j}/\Phi_n`$. On a fixed closed disk about one of sufficiently small radius we have
```math
R_{n,j}(1)=1,\qquad
 R_{n,j}(s)\longrightarrow \left(\frac{J(s)}{J(1)}\right)^j
```
uniformly for $`0\le j\le5`$. Indeed $`(n+j+1)B_{n+j}(s)/((n+1)B_n(s))`$ is a product of $`j`$ factors tending uniformly to one. The Riemann sum estimate $`J_n(s)=J(s)+O(n^{-2})`$ on compact sets gives relative error $`O(n^{-1})`$ after taking powers on this disk, where $`J`$ is bounded away from zero.

The function $`(R_{n,1}(s)-1)/(2^{s-1}-1)`$ has a removable singularity at one and converges uniformly on a smaller disk to the corresponding quotient for $`J(s)/J(1)`$. Match its Taylor coefficients of orders zero through five by a real linear combination of the six $`R_{n,j}`$. Indeed the limiting matrix of these Taylor coefficients is nonsingular. The functions $`1,z,\ldots,z^5`$ with $`z=J(s)/J(1)`$ span the powers $`(z-1)^j`$, whose first nonzero terms have degrees $`j`$ since $`J'(1)>0`$. The solutions $`c_{n,j}`$ therefore converge by continuity of inversion, and evaluating at one gives the limiting sum in (4). Cauchy's estimates on a smaller fixed disk give the uniform bound
```math
R_{n,1}(s)-1-(2^{s-1}-1)\sum_{j=0}^5 c_{n,j}R_{n,j}(s)
                                    =O(|s-1|^7).                   \tag{6}
```

### Estimating the Mellin integral

Take $`\eta>0`$ small enough that (6) applies on $`|v|\le\eta`$, $`s=\sigma_n+iv`$ for all large $`n`$. There are constants $`C,c>0`$ with
```math
|\Phi_n(\sigma_n+iv)|\le C e^{-c n v^2}
                                   \qquad(|v|\le\eta).              \tag{7}
```
In fact $`(n+1)|B_n(s)|\le(n+1)B_n(1)=1`$, and
$`J_n(\sigma_n)/J_n(1)\le2^{1/n}`$. For the remaining ratio $`J_n(\sigma_n+iv)/J_n(\sigma_n)`$, use the characteristic function of $`\log u`$ with masses proportional to $`u^{\sigma_n}`$ at $`u=1+j/n^2`$. The variance tends to a positive limit by Riemann sums, and $`\log u`$ is bounded. For independent copies $`Z,Z'`$ the squared characteristic modulus is $`\mathbb E\cos(v(Z-Z'))\le1-c'v^2`$ on a small fixed interval by the lower bound for $`1-\cos x`$ there. This proves (7).

For each $`k=n,\ldots,n+5`$, the contribution in (5) from $`|v|\ge\eta`$ is exponentially small in $`n`$. For $`\eta\le|v|\le k`$, the bound
```math
|J_k(s)-J(s)|\ll(1+|v|)/k^2,\qquad J(s)=\frac{2^{1+s}-1}{1+s}
```
gives $`|J_k(s)|/J_k(1)\le1-\rho`$ for some $`\rho>0`$ independent of large $`n`$. This follows from decay of $`J`$ at large $`|v|`$ and strictness in the triangle inequality for $`J(1+iv)`$ on compact sets away from zero. For $`|v|\ge k`$, bound the moment ratio to the power $`k`$ by $`2^{k/n}`$ and use
```math
(k+1)!\int_k^\infty v^{-k-1}\,dv
                       =(k+1)!k^{-k-1}=O(\sqrt k\,e^{-k}).
```
The other factors in (5) cost $`O_b(n)`$ in absolute value for $`h=1,2`$.

Consequently after applying (6) the error in (4) is bounded, apart from exponentially small terms, by a constant times
```math
n\int_{-\eta}^{\eta}e^{-cnv^2}(n^{-1}+|v|)^7\,dv
                  =O(n^{-3}) .
```
This proves (4) using only the half-plane of absolute convergence.

## 4. Sign and lower bound

For $`u\in\mathbb R`$ write $`u_-=\max(0,-u)`$. We prove that for each $`0<\epsilon<\delta`$ and all sufficiently large $`N`$,
```math
\sum_{m\ge N}(S_m)_-\gg_\epsilon
                                    N^{\delta-1-\epsilon}.          \tag{8}
```
The sum may be infinite.

Average the telescoping identities
```math
A_{L+1}-A_k=\sum_{n=k}^L(A_{n+1}-A_n)
```
over $`k=N,\ldots,2N-1`$, with $`L\ge2N`$. The triangular weight on the summands is
```math
q_N(n)=\min(1,\max(0,(n-N+1)/N)).
```
After substituting (4), the total error is $`O(N^{-2})`$. For $`N\le m\le L`$ the coefficient of $`S_m`$ is
```math
w_N(m)=\sum_{j=0}^5 c_{m-j,j} q_N(m-j).
```
The remaining at most five terms above $`L`$ tend to zero as $`L\to\infty`$ with $`N`$ fixed, by (3). There is a constant $`c_*>0`$ such that for large $`N`$ the coefficient sums $`\sum_j c_{m-j,j}`$ are at least $`c_*`$ for every $`m\ge N`$. Moreover $`|q_N(m-j)-q_N(m)|\le5/N`$. Thus
```math
|w_N(m)|\ll1,\qquad
         w_N(m)\ge c_* q_N(m)-O(1/N).
```
These coefficients are nonnegative except possibly for a bounded number of indices immediately above or at $`N`$, where they are $`O(1/N)`$. Since $`S_m=O(1)`$, we obtain, on sending $`L\to\infty`$,
```math
\frac1N\sum_{k=N}^{2N-1} A_k
                \ \le\ O(1/N)+ C\sum_{m\ge N}(S_m)_- .
```
This use of the finite telescoping sums does not require absolute summability of the signed series. The lower bound (3) for the left side proves (8).

If $`(S_m)_-=O(m^{\delta-2-\epsilon})`$ for some $`\epsilon>0`$, its tail would be $`O(N^{\delta-1-\epsilon})`$, contradicting (8) with a smaller positive exponent loss. Thus $`\limsup m^{2-\delta+\epsilon}(S_m)_-=\infty`$ for every $`\epsilon>0`$. Undoing the normalization in (3) proves (2).

## 5. Application to the rank-two curve

Take $`E:y^2=x(x-10)(x-17)`$, $`G=E(\mathbb Q)`$, $`b=2`$, and use $`A_d,N_d=|A_d|,K_d,I_d=[G:K_d]`$ of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md). Put $`f(d)=d/N_d`$, and let $`\mu_d`$ be Haar probability on the closure of $`K_d`$ in $`\widehat G`$. For a continuous weight $`l`$ there and fixed $`r\ge1`$, set
```math
\mathcal S_n(l,r)=\sum_{r\mid d}f(d)\mu_d(l)D_{n,2}(d).
```
Write $`C_E=L''(E,1)/2`$ and $`c=\prod_p c_p(E)=16`$. For the constant test $`\mathcal S_n(1,r)=C_E/(4c)+O_{E,r}(e^{-\eta_r n})`$ for some $`\eta_r>0`$, by the rational scale note cited above with the finite Euler replacements in (7) of [`incidence-character-pencil-modular-selectors.md`](incidence-character-pencil-modular-selectors.md). They preserve the holomorphic continuation, polynomial bounds and quadratic Taylor coefficient there.

Here are three applications of (2).

* Restrict the constant test to $`d\in\mathcal D`$ of [`incidence-character-pencil-modular-support.md`](incidence-character-pencil-modular-support.md), the divisors of at least one $`B(2P+S)`$ for a rational point $`P`$, with $`S=(10,0)`$ and $`B`$ the positive square root of the reduced abscissa denominator. For $`a_d=f(d)\mathbf1_{\mathcal D}(d)`$, (1) holds with $`\delta=215/2688`$ by that note. Hence the restricted sums have the negative excursions (2).
* For any continuous real nonconstant $`l`$ extremal at zero take $`a_d=f(d)|\mu_d(l)-l(0)|`$. Equations (6) and (8) of the selectors note give (1) for some $`\delta>0`$. If $`l(0)`$ is a maximum, the excursions for $`\mathcal S_n(l,1)`$ are positive since this sum is $`l(0)\mathcal S_n(1,1)-\mathcal S_n(a)`$. For a minimum they are negative. The maximum case includes nonconstant continuous positive-definite weights by taking their real parts. In particular for a nontrivial character modulo two one can take the corresponding explicit $`\delta_\chi`$ from (1) of [`incidence-character-pencil-modular-projections.md`](incidence-character-pencil-modular-projections.md).
* For $`l`$ of fixed finite level $`m`$, suppose some generator orbit of a cyclic subgroup of $`G/mG`$ has average different from $`l(0)`$. By (9) of the selectors note, for some $`r=pq`$ with distinct good primes outside $`m`$, and some complex constant $`\lambda\ne0`$,
```math
\mathcal S_n(l,r)-l(0)\mathcal S_n(1,r)
                                    =\lambda\,\mathcal S_n(a)
```
with $`a_d\ge0`$ satisfying (1). This forces exponential growth in absolute value on a subsequence. Conversely if every generator orbit has mean $`l(0)`$, all these discrepancies vanish term by term for every $`r`$. Thus boundedness of the rational dyadic tests over $`n`$ for **each fixed** such $`r`$ is equivalent to this orbit condition.

### Transfer to the arithmetic sums at fixed finite level

Use exactly the rank-two choices $`X=2^n,\ t=X^3,\ M=((X^2)!)^{1+10n}`$, the rational cutoff $`b_t`$, torsor groups $`\mathcal W_{M,d}`$ and weight $`w_*`$ in [`rational-torsor-mean.md`](rational-torsor-mean.md). In (2) of that note insert $`l((P-Q)\bmod mG)`$ and restrict to $`r\mid d`$. Denote the result by $`Z_n(w_*,l,r)`$. Then with $`L_t(w_*)=t^{-1}\sum_P b_t(P)w_*(P)`$, $`d_E=4`$ and $`x_M=|\operatorname{Sha}(E/\mathbb Q)[M]|`$,
```math
Z_n(w_*,l,r)=
       L_t(w_*)\frac{d_E\pi}{\sqrt{R_E}\,x_M}
                      \mathcal S_n(l,r)+O_{E,m,l,r}(e^{-\eta n})    \tag{9}
```
for some $`\eta>0`$.

Indeed for each fixed $`P`$ split the $`Q`$-coset into the classes of $`K_d\cap mG`$, indexed by $`H_d(m)=(K_d+mG)/mG`$. Its index is $`I_d|H_d(m)|\le I_d|G/mG|`$. The proof of (5) in the rational torsor mean note applies to this subgroup with the same uniform relative error $`O_{E,m}(X^{-57/20})`$, since the extra index is bounded and the torsion multiplicity is included in the covolume calculation. On summing these estimates with the weights, the main term has the factor $`\mu_d(l)`$ and the absolute error on the normalized second variable is $`O_{E,m,l}(X^{-57/20}/I_d)`$. Use the estimate (8) of that note for $`1/(I_d|\mathcal W_{M,d}|)`$. Both errors remain exponentially small after summing against $`d|D_{n,2}(d)|`$ of total size $`O(X^2(1+n)^2)`$. These steps keep the exact factor $`L_t(w_*)`$ in (9), since a small absolute error in this factor alone might be magnified by the dyadic sum. The same proof permits inserting $`\mathbf1_{\mathcal D}(d)`$ on both sides.

The first-variable factor $`L_t(w_*)`$ tends to a positive constant by (6) and (9) of the rational torsor mean note. Hence if $`\operatorname{Sha}(E/\mathbb Q)`$ is finite, so $`x_M`$ is eventually constant, all the finite-level growth results and the boundedness equivalence transfer to the arithmetic sums. Without this finiteness hypothesis (9) still holds but the growing divisor $`x_M`$ may affect the rate. The unrestricted comparison with the real leading term remains open.

## 6. Checks

The [companion program](../checks/incidence-character-pencil-modular-rational-check.py) verifies the tilted normalization at $`b=2`$, $`n=1,2,3`$ and both $`h=1,2`$ by exact rational sums with test coefficients. It computes the six-scale Taylor matches numerically at $`n=4,12,28`$, including the limiting coefficient sum $`4/3-1/(2\log2)`$. These finite checks do not establish the asymptotic assertions.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
