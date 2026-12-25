# Reduction indices and the rank-two variance

Fix $`E/\mathbb Q`$ of rational rank two, in a global minimal equation. Use the full logarithmic abscissa height $`H`$, its regulator $`R_E`$, the torsion subgroup $`\mathcal T`$ of order $`d_E`$, and $`B(P)=\sqrt{\operatorname{den}(x(P))}`$ for $`P\ne O`$, with $`B(O)=1`$. Put
```math
g_*(P)=H(P)/2-\log B(P),\qquad
   \theta_t=\sum_{P\in E(\mathbb Q)}e^{-H(P)/(2t)}
             \sim A_E t,\qquad A_E=\frac{2\pi d_E}{\sqrt{R_E}} .
```
Here $`g_*(O)=0`$, and off the origin $`g_*`$ is the real Néron function plus bounded corrections at bad primes, by [`incidence-character-pencil-heat.md`](incidence-character-pencil-heat.md). In particular $`g_*`$ is bounded below. The formula for $`\theta_t`$ follows by Gaussian summation on the free rank-two lattice.

Take $`t\ge 3,\ h=t(\log t)^2`$ and the random divisor $`D`$ of $`B_h`$ with parameter $`z=1/t`$ in [`incidence-character-pencil-divisor-law.md`](incidence-character-pencil-divisor-law.md). Define
```math
X_t=\sum_{H(P)\le h}
                         e^{-g_*(P)/t}\mathbf1_{B(P)\mid D} .
```
For every prime power $`p^j`$ denote the rational formal reduction kernel by
$`K_{p^j}=E(\mathbb Q)\cap E_j(\mathbb Q_p)`$. Write $`\Gamma=E(\mathbb Q)/\mathcal T`$ and $`\Lambda_{p^j}`$ for the image of $`K_{p^j}`$ in $`\Gamma`$. There are two relevant indices
```math
\iota_{p^j}=[E(\mathbb Q):K_{p^j}],\qquad
 I_{p^j}=[\Gamma:\Lambda_{p^j}],\qquad
 \iota_{p^j}=I_{p^j}\frac{d_E}{|\mathcal T\cap K_{p^j}|}.             \tag{1}
```
This is the index formula through the intermediate subgroup $`K_{p^j}+\mathcal T`$.

The relative variance satisfies
```math
\boxed{\displaystyle
   \frac{t\operatorname{Var}(X_t)}{\theta_t^2}
      \asymp_E S_E(t):=\sum_{I_{p^j}\le t}\frac{\log p}{I_{p^j}^2},
          \qquad 1\ll_E S_E(t)\ll_E \log t .}                         \tag{2}
```
More precisely, split the variance into the ordered pairs with dependent free projections and those with independent free projections. Both contributions are nonnegative. Their respective limits after multiplication by $`t/\theta_t^2`$ are
```math
\boxed{\displaystyle
       \frac{1}{A_E}
       \sum_{\substack{a>0,\ b\ne0\\(a,b)=1}}
        \frac{1}{(a^2+b^2)(a^2+b^2-1)},
                 \qquad
       \sum_{p^j}\frac{\log p}{\iota_{p^j}^{\,2}} .}                  \tag{3}
```
The first limit is finite and positive. The second holds in the extended positive reals. We do not assume convergence of the index series. In particular the dependent contribution recovers $`\sqrt{R_E}/d_E`$ from a fluctuation, even when the other term is unbounded.

## 1. Counting pairs by their common denominator

Set
```math
L(P,Q)=\log\gcd(B(P),B(Q)).
```
For $`Y\ge1`$ we claim
```math
\begin{aligned}
      \sum_{H(P),H(Q)\le Y}L(P,Q)&\ll_E Y^2(1+S_E(Y)),\\
      \sum_{\substack{H(P),H(Q)\le Y\\
                         \bar P,\bar Q\ \mathrm{dependent}}}L(P,Q)
                                  &\ll_E Y^2 ,
 \end{aligned}                                                       \tag{4}
```
where bars denote free projections. First note the estimate
```math
\sum_{I_{p^j}\le Y}\log p\ll_E Y^2.              \tag{5}
```
By Minkowski in $`\Lambda_{p^j}`$ there is a nonzero vector of height at most $`C_E'Y`$ when $`I_{p^j}\le Y`$. Lift it to $`P\in K_{p^j}`$, so $`p^j\mid B(P)`$. Thus the left side of (5) is bounded by $`\sum_{H(P)\le C_E'Y}\log B(P)\ll_E Y^2`$, using $`\log B(P)\le H(P)/2+O_E(1)`$. This counts all prime powers, even when the same point supplies several. By dyadic summation $`S_E(Y)\ll_E\log(2Y)`$, and $`S_E(CY)-S_E(Y)=O_{E,C}(1)`$ for each fixed $`C>1`$.

For an independent pair contributing to the $`p^j`$-term of $`L`$, the lattice $`\Lambda_{p^j}`$ has two independent vectors of norm at most $`\sqrt Y`$. In particular $`I_{p^j}\ll_E Y`$ by the determinant bound. There are $`O_E(Y/I_{p^j})`$ points of $`K_{p^j}`$ of height at most $`Y`$. Indeed a fundamental domain of $`\Lambda_{p^j}`$ can be chosen in a ball of radius $`2\sqrt Y`$ about zero, since rounding coefficients in the two independent vectors gives that covering bound. Compare the areas of disjoint translates with the ball of radius $`3\sqrt Y`$ and allow at most $`d_E`$ lifts. Thus the independent part of (4) is bounded by $`O_E(Y^2 S_E(CY))`$ for a fixed $`C\ge1`$.

For dependent pairs with one torsion member the total is $`O_E(Y)`$, since its denominator is bounded. If both free projections are nonzero there are unique coprime integers $`a>0,\ b\ne0`$ and a unique $`v\in\Gamma`$ with $`\bar P=av,\ \bar Q=bv`$. This uses the rational line through the two vectors, absorbing the common integer factor into $`v`$. Then $`bP-aQ`$ is torsion.

* If $`bP-aQ\ne O`$, the common denominator divides $`B(bP-aQ)`$, because each $`K_{p^j}`$ is a subgroup. Thus $`L(P,Q)`$ is bounded. The number of dependent pairs with nonzero projections is $`O_E(Y\log(2Y))`$. Indeed $`H(v)\le Y/\max(a^2,b^2)`$, and the number of nonzero vectors of height at most $`U`$ is $`O_E(U)`$ for every $`U>0`$. Sum over $`\max(a,|b|)\ll_E\sqrt Y`$, allowing at most $`d_E^2`$ lifts.
* If $`bP-aQ=O`$, there is a unique nontorsion $`R`$ with $`P=aR,\ Q=bR`$. Use $`R=uP+wQ`$ where $`ua+wb=1`$. The same identity in both directions gives
```math
\gcd(B(P),B(Q))=B(R) .                      \tag{6}
```
It works at bad primes and at the primes dividing the torsion order. In particular there is no factor from choices of division points.

In the second case $`\sum_{0<H(R)\le U}\log B(R)\ll_E U^2`$ for all $`U>0`$, using the positive minimum of the height on nontorsion points. Summing with $`U=Y/\max(a^2,b^2)`$ gives $`O_E(Y^2)`$. This finishes (4). The convention $`B(O)=1`$ causes no issue with the subgroup argument, since the nonzero torsion difference and the three points in (6) are all different from the origin.

## 2. Variance and higher moments

The exact first and second moment formulas from divisibility are
```math
\begin{aligned}
  \mathbb E X_t&=\sum_{H(P)\le h}e^{-H(P)/(2t)}
                             =\theta_t+O_{E,N}(t^{-N}),\\
  \operatorname{Var}(X_t)
     &=\sum_{H(P),H(Q)\le h}
       e^{-(H(P)+H(Q))/(2t)}\big(e^{L(P,Q)/t}-1\big) .             \tag{7}
 \end{aligned}
```
The first error holds for all fixed $`N`$ by the Gaussian tail. The second line uses $`\Pr(B(P),B(Q)\mid D)=\operatorname{lcm}(B(P),B(Q))^{-1/t}`$, meaning that both divisibilities hold. In particular the covariances are nonnegative.

The summand in (7) multiplied by $`t`$ is bounded by
```math
C_E'' L(P,Q)\exp\big(-(H(P)+H(Q))/(4t)\big),
```
because $`L(P,Q)\le (H(P)+H(Q))/4+O_E(1)`$. For each fixed $`a_0>0`$, (4)–(5) imply
```math
\sum_{P,Q}L(P,Q)e^{-a_0(H(P)+H(Q))/t}
                   \ll_{E,a_0} t^2(1+S_E(t)) .                     \tag{8}
```
Indeed split into the box of height $`t`$ and the boxes of height $`2^it`$ with the previous box deleted, using $`S_E(2^it)\ll_E S_E(t)+i`$. This proves the upper bound of (2) since $`S_E(t)`$ is eventually bounded below by a fixed positive constant.

For a lower bound restrict (7) to both heights at most $`t`$ and use $`t(e^{L/t}-1)\ge L`$. When $`I_{p^j}\le\epsilon_E t`$ there are $`\gg_E t/I_{p^j}`$ nonzero vectors of $`\Lambda_{p^j}`$ in the ball of radius $`\sqrt t`$, if $`\epsilon_E>0`$ is sufficiently small. To see this, average the count in translates of the ball of radius $`\sqrt t/2`$ over a fundamental domain and subtract one of the vectors in a translate attaining at least the average. This places the differences in the larger ball, and the loss of one vector is harmless by the restriction on $`I_{p^j}`$. Take one lift in $`K_{p^j}`$ of each nonzero vector. Their ordered pairs give the lower bound $`t\operatorname{Var}(X_t)/\theta_t^2\gg_E S_E(\epsilon_E t)`$. By (5), $`S_E(t)-S_E(\epsilon_E t)=O_E(1)`$, proving (2).

We will also use that for every fixed positive integer $`k`$,
```math
\frac{\mathbb E X_t^k}{\theta_t^k}
                         =1+O_{E,k}\big((1+S_E(t))/t\big).          \tag{9}
```
The joint expectation for a tuple has the product of the Gaussian weights multiplied by $`e^{\Delta/t}`$, where
```math
\Delta=\sum_{i=1}^k\log B(P_i)-
                    \log\operatorname{lcm}_{1\le i\le k} B(P_i) .
```
At each prime the difference between the sum and the maximum of the exponents is at most the sum of the pairwise minima. Hence $`\Delta\le\sum_{i<j}L(P_i,P_j)`$. Also $`\Delta\le(1-1/k)\sum_i \log B(P_i)`$ by the maximum bound. Using $`e^{\Delta/t}-1\le(\Delta/t)e^{\Delta/t}`$ and the two estimates, the total surplus is at most
```math
\frac{C_{E,k}}{t}
      \sum_{P_1,\ldots,P_k}\ \sum_{i<j} L(P_i,P_j)
                          \prod_{\nu=1}^k e^{-H(P_\nu)/(2kt)} .
```
Apply (8) to the pair and ordinary Gaussian summation to the others. This proves (9), including the negligible first-moment truncation.

## 3. The two limiting constants

First take the dependent part of (7). By the bounds in §1 and Gaussian summation as in (8), the pairs with a torsion member or a nonzero torsion difference $`bP-aQ`$ contribute $`O_E((\log t)/t)`$ after scaling by $`t/\theta_t^2`$. For the remaining pairs fix $`a,b`$ from (6), put $`q=a^2+b^2\ge2`$ and consider
```math
\frac1t\sum_{\substack{R\notin\mathcal T\\
                          \max(a^2,b^2)H(R)\le h}}
         e^{-qH(R)/(2t)}\big(e^{\log B(R)/t}-1\big).                \tag{10}
```
Its limit is $`A_E((q-1)^{-1}-q^{-1})`$. In fact replacing $`\log B(R)`$ by $`H(R)/2`$ gives that limit by ordinary Gaussian summation. To justify the replacement it suffices to prove
```math
\frac1t\sum_{R\notin\mathcal T}e^{-(q-1)H(R)/(2t)}
                               |e^{-g_*(R)/t}-1|\longrightarrow0 .
```
The absolute value is bounded uniformly because $`g_*`$ is bounded below. The tail $`H(R)>At`$ is arbitrarily small for sufficiently large fixed $`A`$. In the remaining ball the factor tends uniformly to zero off any real neighborhood of $`O`$. For a fixed nontorsion point $`P_0`$, choose the neighborhood so its translates by $`jP_0`$, $`1\le j\le N`$, are disjoint. Each rational point in this neighborhood and the ball gives $`N`$ distinct translates in the ball of radius $`\sqrt{At}+N\sqrt{H(P_0)}`$, and distinct points give disjoint sets. Thus their count divided by $`t`$ has limsup $`O_E(A/N)`$. Sending $`N`$ to infinity proves the replacement.

Each expression (10) is $`O_E(q^{-2})`$ uniformly in $`t`$. Indeed $`\log B(R)\ll_E H(R)`$ for nontorsion $`R`$, so (10) is bounded by
```math
\frac{C_E'''}{t^2}\sum_{R\notin\mathcal T}
                       H(R)e^{-(q-1)H(R)/(2t)}
                       \ll_E (q-1)^{-2}
```
using lattice counting. Summing by dominated convergence, then multiplying by $`t^2/\theta_t^2\to A_E^{-2}`$, yields the first constant in (3). The sign convention counts both orders of every pair. For instance the diagonal $`P=Q`$ and the antidiagonal $`P=-Q`$ have respective parameters $`(1,1),(1,-1)`$.

For the independent part use the nonnegative expansion
```math
t(e^{L/t}-1)=\sum_{p^j\mid\gcd(B(P),B(Q))}
                     (\log p)\int_0^1 e^{uL/t}\,du .               \tag{11}
```
For each fixed $`p^j`$ the corresponding contribution to $`t\operatorname{Var}(X_t)/\theta_t^2`$ tends to $`(\log p)/\iota_{p^j}^2`$. Replacing the integral by one costs $`o(1)`$ for fixed $`p^j`$, by the bound $`|e^{uL/t}-1|\le (L/t)e^{L/t}`$ and (8). The Gaussian mass fraction on $`K_{p^j}`$ tends to $`1/\iota_{p^j}`$ by (1) and lattice counting, and deleting dependent pairs and the origin costs $`o(1)`$ by §1. The Gaussian truncation is harmless.

For domination use again $`L\le (H(P)+H(Q))/4+O_E(1)`$. The number of independent pairs in $`K_{p^j}`$ in each box of height $`Y\ge1`$ is $`O_E(Y^2/I_{p^j}^2)`$, including the case of no independent pair. Applying the same dyadic Gaussian bound as in (8) gives a majorant $`O_E((\log p)/I_{p^j}^2)`$ in (11) after normalization. If the second series of (3) converges, (1) gives summability of this majorant. Otherwise positivity and every fixed finite subsum imply divergence to $`+\infty`$. This proves (3).

## 4. Checks and scope

For the universal sum in (3), restricting to $`\max(a,|b|)\le N`$ has error at most $`2/N^2`$. Indeed for maximum $`n`$ there are at most $`4n`$ pairs before the coprimality restriction, and the summand is at most $`n^{-4}`$. The companion check brackets the sum this way. On $`y^2=x(x-10)(x-17)`$ it also verifies (6) on integer combinations and torsion translates, checks the obstruction from nonzero torsion differences and tests (1) on the generated reduction subgroups. Those finite subgroup checks require no saturation assumption.

The two terms of (3) depend respectively on the rational height lattice and on its actual images in reduction. Replacing the latter by the full groups of local points would require separate information. Neither term alone gives a leading-term identity for the elliptic $`L`$-function.

The companion calculation is in [`incidence-character-pencil-divisor-index-check.py`](../checks/incidence-character-pencil-divisor-index-check.py).
