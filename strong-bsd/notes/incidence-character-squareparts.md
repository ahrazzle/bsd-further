# Square factors and an exact comparison of two rank-one means

Start with $`E:y^2=x(x-10)(x-17)`$, $`M=57120`$, $`S=\{2,3,5,7,17\}`$, $`\Omega=\Omega_E^+`$, $`f(t)=t(t-10)(t-17)`$, and the algebraic endpoints $`\alpha,\beta`$ of [`incidence-character-quartic.md`](incidence-character-quartic.md). We extend its four-prime family by allowing square factors in every coordinate. The regulator sum gives the opposite sign law to the prime-derivative measure at *all* good primes outside $`S`$. Their absolute masses are related by $`36\pi`$ with the normalization below. We also keep the bounded part of the logarithmic height and compute its distribution.

The inputs through §4 are the two-descent and fixed-system prime-counting hypotheses of the quartic note. The sign comparison in §5 additionally uses the prime mean, rank and low-rank leading formula inputs of [`prime-spectrum.md`](prime-spectrum.md) and the modular-degree certificate of [`incidence-character-degree.md`](incidence-character-degree.md). The central limit in §6 uses the analytic rank and prime estimate assumed in the quartic note. We need no leading formula for a rational rank-two curve.

## 1. Two scales and a uniform sign law

Fix $`Z\ge2`$. Take four pairwise coprime positive integers $`r_i`$ prime to $`M`$, with $`Z<r_i\le2Z`$. Set $`r_*=\prod_i r_i`$. Use the region and progression
```math
X\le u<2X,\qquad \alpha\le 9v/u\le\beta,\qquad
                  (u,v)\equiv(179,383)\pmod M .
```
In place of four prime values require
```math
(u,v,9v-10u,(9v-17u)/4)=(p_1r_1^2,p_2r_2^2,p_3r_3^2,p_4r_4^2)
                                                                    \tag{1}
```
with all $`p_i`$ prime. Write $`D=p_1p_2p_3p_4`$, $`t=9v/u`$, and $`R_D`$ for the full logarithmic $`x`$-height regulator of $`E_D:y^2=x(x-10D)(x-17D)`$ over $`\mathbb Q`$. Each tuple in the sum determines a rank-one twist with an explicit full generator, and each such twist occurs at most once for large $`X`$.

Put $`\zeta^S(2)=\prod_{p\notin S}(1-p^{-2})^{-1}`$. For a function $`F\ge0`$ of finitely many signs $`\chi_D(p)=(D/p)`$, $`p\notin S`$, define
```math
\mathcal B_{X,Z}(F)=
        \frac{9M^2\zeta^S(2)(\log X)^3}{(\log2)^5}
             \sum_{(1)}\frac{R_D}{\sqrt D} F(\chi_D).
```
At each fixed set of primes the signs are nonzero for large $`X`$. For smaller $`X`$ assign value zero to the test when a required sign is zero. Let $`\nu^-`$ denote the product probability law with
```math
\nu^-_p(\varepsilon)
                        =\frac{p+1-\varepsilon a_p}{2(p+1)},
                       \qquad \varepsilon\in\{-1,1\},
 \qquad a_p=p+1-\#E(\mathbb F_p).
```
For every $`\epsilon>0`$,
```math
\boxed{\displaystyle
       \lim_{X\to\infty}\mathcal B_{X,Z}(F)
           =\Omega\,\nu^-(F)\big(1+O_\epsilon(Z^{-1/2+\epsilon})\big).} \tag{2}
```
The relative error in (2) is uniform over **all** nonnegative finite sign tests, even indicators of prescribed sign patterns of arbitrarily small probability. It is a bound on the result of the inner limit. The convergence in $`X`$ uses fixed $`Z`$ and fixed test primes and has no asserted uniformity as they grow.

## 2. Primitivity and the exact regulator

For any fixed $`0<\delta<1/3`$ the following arithmetic assertions hold uniformly for $`2\le Z\le X^\delta`$ and sufficiently large $`X`$. Each $`p_i\gg X/Z^2>2Z`$ eventually. The residues of the primes have the same classes modulo 8 and the same quadratic characters at $`5,7,17`$ as those of $`179,383,1657,101`$, respectively. In fact the squares $`r_i^2`$ are all one modulo 8. The pair consisting of the residue modulo 4 and the sign at 5 distinguishes the four labels. Thus the primes are distinct, the factorization of $`D`$ recovers the ordered tuple of primes, and $`\gcd(u,v)=1`$.

The three images in the Kummer calculation (6) of the quartic note are unchanged. For the new point use
```math
Q_D=(9Dv/u,6D^2r_*/u^2),                   \tag{3}
```
since $`u^4 f(t)=36D r_*^2`$. At the old primes the matrices are unchanged since their entries depend only on the square classes just given. For the mutual Legendre symbols, reducing the forms in (1) modulo $`p_i`$ gives the same three relations with the first prime and the same multipliers $`-10,-17,-7`$ in the other three relations. All extra factors $`r_j^2`$ are nonzero squares there. Reciprocity still uses the same mod-four classes. Thus either value of $`[p_2]_{p_1}`$ in the notation of the quartic note gives two-Selmer dimension three. The twist has rank one, torsion exactly its four points killed by two, and trivial two-primary Tate–Shafarevich group.

The geometric $`x`$-coordinate of (3) on $`E`$ is $`t`$ in lowest terms, since $`3\nmid u`$. As in the quartic note the full canonical height is $`\log X+O(1)`$, and the height of any nontorsion point of the twist is at least
```math
\tfrac14\log D-O(1)
                       \ge(1-2\delta)\log X-O(1).
```
An expression as $`nP+T`$, $`T`$ torsion, has height $`n^2H(P)`$ exactly. Since $`4(1-2\delta)>1`$, (3) generates modulo torsion. Two tuples giving the same $`D`$ now give generators differing by a sign and torsion. Their Kummer images coincide because the ordered primes coincide. The sign has no effect on the Kummer image, and no nonzero rational torsion point is a double. Hence the torsion difference is zero. Positivity of the ordinate selects the same sign, and the reduced fraction $`v/u`$ recovers $`u,v`$ and then all $`r_i`$. This proves uniqueness including all torsion shifts.

We can retain the bounded height term exactly. Put
```math
\begin{split}
 \mathcal T(A,B)&=\big((A^2-170B^2)^2,\ 4AB(A-10B)(A-17B)\big),\\
 \lambda(t)&=\lim_{n\to\infty}4^{-n}
                        \log\|\mathcal T^{\,n}(t,1)\|_\infty .
 \end{split}
```
The limit converges uniformly on the sector since $`\mathcal T`$ is homogeneous of degree four and is bounded above and away from zero on the real unit sphere. This is the duplication map on $`x`$-coordinates. Every iterate starting from $`(9v,u)`$ is primitive. At good primes the forms have no common projective zero. At $`2,5,17`$ the first entry reduces to $`A^4`$ and starts with a unit $`A`$. At 7 the first entry minus three times the second reduces to $`(A-3B)^4`$, initially nonzero since $`9v-10u`$ is a unit there. Consequently
```math
R_D=\log u+\lambda(t).                  \tag{4}
```

## 3. From the local conditions to four harmonic sums

Take first a prescribed vector $`(\varepsilon_p)_{p\in J}`$ on a finite set $`J`$ of primes outside $`S`$, and let $`F`$ be its indicator. At $`p\notin S`$ use
```math
\begin{gathered}
       j_p=\frac{p-1}{p-3},\\
       h_{0,p}=\frac{1-\varepsilon_p a_p/(p-3)}{2},\quad
       h_{1,p}=\frac12\qquad(p\in J),\\
       h_{0,p}=h_{1,p}=1\qquad(p\notin J).
 \end{gathered}
```
The zero subscript refers to $`p\nmid r_*`$ and the one subscript to $`p\mid r_*`$. In the first case the local counting factor before the prime normalization is $`(p-1)(p-3)/p^2`$ and the sign test contributes $`h_{0,p}`$ by (8) of the quartic note. In the second case suppose $`p^k\Vert r_i,\ k\ge1`$. The $`i`$-th form must have valuation exactly $`2k`$, with the other three units. Its density is $`p^{-2k}(1-1/p)^2`$, since the point modulo $`p`$ must be a nonzero point on the indicated line. The leading unit of that form is uniform in $`\mathbb F_p^\times`$ by varying in the transverse direction at depth $`2k`$. The other three residues stay fixed, so $`(D/p)`$ is balanced and gives $`h_{1,p}`$.

For clarity about the prime theorem at these places, one may refine by classes modulo $`p^{2k+1}`$, imposing these exact valuation and sign conditions before dividing the form by $`r_i^2`$. All divided forms on the resulting progression are integral and avoid zero modulo $`p`$. Thus the same prime normalization $`(1-1/p)^{-4}`$ occurs in both local calculations. The linear parts remain pairwise nonproportional. The Chinese remainder theorem combines all fixed classes and the strong prime asymptotic used here is precisely the fixed-system one in the quartic note.

For fixed $`r_i`$, $`1/\sqrt D`$ gains the factor $`r_*`$ over the undivided weight. In particular the local ratio of the second density to the first with this weight included is $`j_p p^{-k}`$. Formula (4) gives $`R_D=\log X+O(1)`$. The same archimedean integral as before contributes $`\Omega\log2/9`$. With $`\kappa`$ as in (3) of the quartic note, this yields
```math
\begin{split}
 \lim_{X\to\infty}\mathcal B_{X,Z}(F)
       &=\frac{\Omega M^2 \zeta^S(2)\,\kappa}{(\log2)^4}
                   \left(\prod_{p\in J}h_{0,p}\right) W_Z,\\
 W_Z&=\sum_{\substack{Z<r_i\le2Z,\ (r_*,M)=1\\(r_i,r_j)=1\ (i\ne j)}}
                         \frac1{r_*}\prod_{p\mid r_*} w_p,\qquad
 w_p=j_p h_{1,p}/h_{0,p}.                                         \tag{5}
 \end{split}
```
The denominator $`h_{0,p}`$ is bounded away from zero absolutely since $`p\ge11`$ and $`2\sqrt p<p-3`$. Hasse gives $`w_p=1+O(p^{-1/2})`$ uniformly.

Set $`w_p=0`$ for $`p\in S`$. After extracting four ordinary zeta factors from the Dirichlet series of these harmonic weights, the remaining product is
```math
\mathcal D(\mathbf s)=\prod_p\left(
   \prod_{i=1}^4(1-z_i)+w_p\sum_{i=1}^4 z_i\prod_{j\ne i}(1-z_j)
                  \right),\qquad z_i=p^{-1-s_i}.
```
Indeed the original local series is $`1+w_p\sum_i z_i/(1-z_i)`$. The coefficient of a squarefree monomial in distinct variables of degree $`k>0`$ in the new polynomial is $`(-1)^k(1-kw_p)`$. Thus for $`0<\sigma<1/2`$ the coefficients $`b(\mathbf d)`$ in $`\mathcal D=\sum b(\mathbf d)\prod_i d_i^{-1-s_i}`$ satisfy
```math
\sum_{\mathbf d}|b(\mathbf d)|
                       \prod_i d_i^{-1+\sigma}\ll_\sigma1
```
uniformly in the sign pattern and $`J`$. The degree-one terms use $`O(p^{-1/2})`$, and all higher degrees cost $`O_\sigma(p^{-2+2\sigma})`$ per prime. Also $`\mathcal D(\mathbf 0)\asymp1`$ uniformly by absolute convergence and positivity of the individual factors.

Convolution expresses $`W_Z`$ as $`\sum b(\mathbf d)\prod_i d_i^{-1}`$ with an extra factor $`\sum_{Z/d_i<n\le2Z/d_i}1/n`$ for each $`i`$. Each such factor is bounded and differs from $`\log2`$ by $`O_\sigma((d_i/Z)^\sigma)`$, including empty intervals. We get
```math
W_Z=(\log2)^4\mathcal D(\mathbf 0)
                              +O_\epsilon(Z^{-1/2+\epsilon}).       \tag{6}
```

In the absence of sign tests, the factors at $`p\mid M`$ in $`\kappa\mathcal D(\mathbf 0)`$ cancel. At each remaining prime the factor is
```math
\frac{p^2(p-3)}{(p-1)^3}
              (1-1/p)^4\left(1+\frac{4j_p}{p-1}\right)=1-p^{-2}.
```
The result is $`1/(M^2\zeta^S(2))`$. With the inserted tests the ratio including $`h_{0,p}`$ is exactly
```math
\frac{h_{0,p}+4j_p h_{1,p}/(p-1)}
                   {1+4j_p/(p-1)}
                             =\frac{p+1-\varepsilon_p a_p}{2(p+1)}.
```
This proves (2) for indicators with relative error uniform in the pattern. Nonnegative linear combinations prove the full assertion. The local change is substantial. The excluded four branch directions in the prime-only count have been replaced by a contribution of total mass $`4/(p+1)`$ with balanced sign.

## 4. Distribution of the excess height

For the same family put
```math
\mathcal H_D=R_D-\tfrac14\log D-2\log Z,\qquad
  B(t)=\lambda(t)-\tfrac14\log f(t)+\tfrac12\log6.
```
By (4) and $`u^4 f(t)=36D r_*^2`$,
```math
\mathcal H_D=B(t)+\frac12\sum_i\log(r_i/Z).       \tag{7}
```
Let $`T`$ be distributed on $`[\alpha,\beta]`$ with probability element
$`6\,dt/(\Omega\sqrt{f(t)})`$, and let $`L_1,\ldots,L_4`$ be independent uniform variables on $`[0,\log2]`$, independent also of $`T`$. For a bounded Lipschitz function $`\Psi`$, insert the extra weight $`\Psi(\mathcal H_D)`$ into $`\mathcal B`$. Then
```math
\lim_{X\to\infty}\mathcal B_{X,Z}\big(F\Psi(\mathcal H_D)\big)
     =\Omega\,\nu^-(F)
        \left(\mathbb E\Psi\left(B(T)+\tfrac12\sum_i L_i\right)
                       +O_{\epsilon,\Psi}(Z^{-1/2+\epsilon})\right). \tag{8}
```
Indeed the archimedean integration first gives the indicated $`T`$ density by (9) of the quartic note. In the convolution proof the harmonic measure in each variable $`\rho_i=d_i n/Z`$ is replaced by $`d\rho_i/\rho_i`$ on $`(1,2]`$. For a bounded Lipschitz test the Riemann sum error is $`O_\Psi(d_i/Z)`$ when $`d_i\le Z`$ and $`O_\Psi(1)`$ otherwise. By (7) the needed Lipschitz constants in $`\rho_i`$ are uniform in $`t`$, and the absolute coefficient bound of §3 applies. Normalizing gives independent uniform logarithms as claimed. Thus the bounded height information persists in the limiting measure, independently of every finite sign test.

## 5. Exact mass comparison with prime twists

Let $`H=24N`$, $`N=19040`$, $`\delta_H=1/\varphi(H)`$ with Euler's totient, and take a nonnegative smooth $`\Phi`$ of integral one supported on $`(1,2)`$. For primes $`q\equiv-1\bmod H`$ put $`\xi_q(p)=(-q/p)`$. The prime mean of [`prime-spectrum.md`](prime-spectrum.md) §§1–3 specializes to
```math
\mathcal A_W(F)=\frac1{2\delta_H W\log W}
     \sum_{q\equiv-1\bmod H}(\log q)\Phi(q/W)
       \mathbf 1_{\operatorname{rank} E_{-q}=1}
       \frac{R_{-q}\,\#\operatorname{Sha}(E_{-q}/\mathbb Q)}{4\sqrt q}
                         F(\xi_q).
```
Indeed the new component factor is four and the torsion order is four. Inertia at $`q`$ kills all prime-to-$`q`$ torsion beyond the points killed by two, and good reduction at 3 rules out $`q`$-torsion for large $`q`$. The old component product is 16. Under the hypotheses there, with the exact constant of the degree note,
```math
\lim_{W\to\infty}\mathcal A_W(F)
                         =\frac{\Omega}{36\pi}\,\nu^-(F^\vee),
             \qquad F^\vee(\xi)=F(-\xi).
```
The reversal changes every individual prime sign. Thus
```math
\boxed{\displaystyle
         \lim_{Z\to\infty}\lim_{X\to\infty}\mathcal B_{X,Z}(F)
            =36\pi\lim_{W\to\infty}\mathcal A_W(F^\vee).}          \tag{9}
```
This is an equality of absolute arithmetic limits. It compares the four-prime twists with a specified primitive point and no order weight to an independent prime family weighted by both regulator and Tate–Shafarevich order.

## 6. Recovering the central constant

For $`Y>1,\ \theta=(\log Y)^{-1/2}`$ set
```math
F_Y(\xi)=\prod_{\substack{p\le Y\\p\notin S}}
                  (1+p^{-\theta}\xi(p))(1+p^{-1-\theta}\xi(p)).
```
This is positive. Its mean in (2) is
$`\prod_{p\le Y,\ p\notin S}(1-a_pp^{-1-\theta}+p^{-1-2\theta})`$.
Consequently, under the central inputs of the quartic note with $`C=L''(E,1)/2`$ and $`L_S(1)=595/1152`$,
```math
\lim_{\substack{Y\to\infty\\ Z\to\infty}}\lim_{X\to\infty}
             \frac{\theta^2}{L_S(1)}\mathcal B_{X,Z}(F_Y)
                                        =\frac{\Omega}{C}.
```
The two outer variables may grow independently by (2). No cutoff depending on $`X`$ has been justified for that inner limit, and the convergence in $`W`$ of the prime law in (9) is only used at each fixed test.

The height statistic in (8) has the same distribution after inserting these growing tests. In particular it supplies no extra factor depending on the regulator or the order of the Tate–Shafarevich group of the original curve. The comparison of the reciprocal limit with the full rational rank-two lattice and that order remains open.

The companion script [`incidence-character-squareparts-check.py`](../checks/incidence-character-squareparts-check.py) checks a tuple with $`r_i=19,23,29,31`$, the prime and square-class constraints, the point equation and four primitive duplication steps. It verifies the local densities and sign identities at the 30 primes outside $`S`$ through 150 and an exact dyadic harmonic convolution at $`Z=18`$.
