# Real modular fibers over the rational rank-two lattice

Work with $`E:y^2=x(x-10)(x-17)`$, of conductor $`N=19040`$, with minimal differential $`\omega_E=dx/(2y)`$. The primitive positive real period is $`\omega=\Omega_E/2`$, where $`\Omega_E=\int_{E(\mathbb R)}|\omega_E|`$. Use the rational rank two, analytic rank two and root number $`+1`$ from [`cassels-full-analytic.md`](cassels-full-analytic.md) and the modular parametrization input of [`cassels-period-proof.md`](cassels-period-proof.md). Fix a rational modular parametrization $`\phi:X_0(N)\to E`$ with
```math
\phi(\infty)=O,\qquad
       \phi^*\omega_E=2\pi i c_\phi f(z)\,dz,\qquad c_\phi>0 .
```
Here $`f`$ is the normalized newform of $`E`$, and we take a parametrization through the optimal quotient with integral $`c_\phi`$. We do not assume $`c_\phi=1`$. Put $`C_E=L''(E,1)/2`$.

For $`P\in E(\mathbb R)`$, define the signed sum over actual preimages
```math
W(P)=\sum_{\substack{y>0\\\phi(iy)=P}}
                  \operatorname{sgn}(f(iy))\log^2(\sqrt N\,y).        \tag{1}
```
We take sign zero at a critical point. At $`P=O`$ we retain only the finite preimages in (1), with no term at either endpoint cusp. Write $`\mu=|\omega_E|/\Omega_E`$.

We prove the following statements.

* $`W`$ is even and zero on the component away from $`O`$. On the identity component off $`O`$ it is continuous and has a strictly positive lower bound. A rational interval certificate for the single turning point on the positive Fricke half is in §2.
* Its Haar mean is $`2c_\phi C_E/\Omega_E`$. The singularity is the square of a logarithm of the local Néron height, up to a bounded continuous remainder. We compare it with the ordinary height of the full preimage divisor in §3.
* If $`P`$ is rational, all points of $`X_0(N)`$ counted in (1) are algebraic. The weights can be replaced uniformly in a height ball by squared logarithms of algebraic numbers obtained from real two-isogeny steps.
* No truncation of the singularity is needed to average on the rational height lattice. The signed fiber over the **difference** of two rational points gives the leading quotient when the points are counted on Selmer coverings, as in (11) below.

## 1. Orientation and Haar mean

Write $`\mathsf F(q)=\sum_{n\ge1}a_n q^n/n`$ with $`f(z)=\sum a_n q^n,\ q=e^{2\pi iz}`$. Along the imaginary axis a real lift of $`\phi`$ in the coordinate given by $`\omega_E`$ is
```math
u(y)=c_\phi \mathsf F(e^{-2\pi y}),\qquad
                    u'(y)=-2\pi c_\phi f(iy).
```
It tends to zero at infinity and at zero, the latter by $`L(E,1)=0`$. The positive root number gives $`f(i/(Ny))=Ny^2 f(iy)`$. Consequently
```math
u(1/(Ny))=-u(y),\qquad u(1/\sqrt N)=0.                  \tag{2}
```
This proves evenness in (1) and confines the image to $`E(\mathbb R)^0`$. Two distinct points of this axis cannot be identified by $`\Gamma_0(N)`$. For a matrix with rows $`(a,b),(c,d)`$ this would require $`ac y^2+bd=0`$. Opposite nonzero signs would make $`ad`$ and $`bc`$ nonzero of opposite signs, contradicting determinant one. The remaining possibilities are a scalar matrix or an antidiagonal matrix, the latter excluded by $`N>1`$.

The first two vanishing Mellin moments at $`s=1`$ give
```math
C_E=\pi\int_0^\infty f(iy)\log^2(\sqrt N y)\,dy .
```
The shift in the logarithm uses both vanishings. The integral is absolutely convergent by (2) and cusp decay. On each monotone arc use $`|du|=2\pi c_\phi |f(iy)|\,dy`$, counting all lifts before reducing modulo $`\omega`$. This gives
```math
\boxed{\displaystyle
                    \int W\,d\mu=\frac{2c_\phi C_E}{\Omega_E}.}     \tag{3}
```
There is no extra component factor. Haar probability on the whole real group already assigns weight $`1/2`$ to this circle.

## 2. Positivity for this curve

Let $`A(q)=\sum_{n\ge1}a_n q^{n-1}=f(z)/q`$ and $`q_0=e^{-2\pi/\sqrt N}`$. We have $`3/4<q_0<24/25`$. The following are strict rational bounds:
```math
\begin{gathered}
        q^{-3}A'(q)<-2\qquad(0<q\le24/25),\\
        A(74/100)>0,\quad A(75/100)<0,\quad
                                \mathsf F(74/100)>3/5 .             \tag{4}
 \end{gathered}
```
Here are reproduction details. Generate $`a_n`$ through $`1000`$ by point counting at good primes, with $`a_2=0,\ a_5=a_7=a_{17}=-1`$, the Hecke recurrence and multiplicativity. The coefficients $`a_2,a_3,a_4`$ vanish. By $`|a_n|\le \sqrt n\,\tau(n)\le2n`$ the tail in each of the three series of (4) is bounded by
```math
\sum_{n>1000}2n^2(24/25)^{n-5}<1/100 .
```
For the derivative polynomial use the 96 intervals $`[j/100,(j+1)/100]`$, starting at $`j=0`$. Bound each positive term $`(n-1)a_n q^{n-5}`$ at the right endpoint and each negative term at the left endpoint. The 96 upper bounds are all below $`-3`$. The companion check rounds the two powers outward with denominator $`2^{64}`$ after each multiplication. Direct rational endpoint bounds for the other inequalities in (4) are given there as well.

On $`y\ge1/\sqrt N`$, the lift rises from zero to
$`L=c_\phi\mathsf F(q_*)`$, then decreases to zero, where $`q_*\in(74/100,75/100)`$ is the unique zero of $`A`$ there. The derivative bound makes the turning point simple. Moreover $`L>\omega/2`$, since
```math
\omega=\frac{\pi}{\operatorname{AGM}(\sqrt{17},\sqrt7)}
                        \le\frac{\pi}{119^{1/4}}<1 .
```
For $`0<v<L`$ let $`s_<(v)<s_>(v)`$ be the two values of $`\log(\sqrt N y)\ge0`$ on this half with $`u(y)=v`$. Put
```math
K(v)=s_>(v)^2-s_<(v)^2.
```
This is strictly positive and decreasing, with limit zero at $`L`$. For $`P`$ of coordinate $`x\bmod\omega`$, the finite sum in (1) away from $`O`$ is
```math
W(P)=\sum_{\epsilon=\pm1}\
               \sum_{\substack{0<v<L\\v\equiv\epsilon x\bmod\omega}}
                                                              K(v). \tag{5}
```
The signs follow from $`u'=-2\pi c_\phi f`$ and (2). The two signs of $`x`$ are counted separately, including when $`P`$ has order two. Thus the mean in (3) comes from a nonnegative kernel. In fact (5) gives $`W(P)\ge K(\omega/2)>0`$ on the punctured identity component. The cancellation at the turning point also proves continuity there.

## 3. The full divisor and the signed real part

Let $`j:X_0(N)\to\mathbb P^1`$ be the usual modular invariant and $`w_c`$ the width of a cusp $`c`$. Then $`j^*[\infty]=\sum_c w_c[c]`$. Take a number field containing all cusps and their images. At every place $`v`$, for $`P`$ off their images, there is a local height comparison
```math
\boxed{\displaystyle
       \sum_{\phi(Z)=P} e_Z(\phi)\log^+|j(Z)|_v
         =\sum_c w_c\,g_v(P-\phi(c))+O_{\phi,v}(1).}                \tag{6}
```
Here the fiber is taken over an algebraic closure, with local multiplicities, and $`g_v`$ is the Néron function in the minimal tangent normalization of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md), using the extended absolute value. We use (6) on local points of the chosen number field. The error vanishes outside finitely many places.

Indeed, in a parameter at a cusp above $`P_0`$, the pole has order $`w_c`$ and a parameter at $`P_0`$ pulls back with order $`e_c(\phi)`$. Near that cusp the $`e_c(\phi)`$ sheets, counted with multiplicity, therefore contribute $`w_c`$ times the logarithmic singularity at $`P_0`$ up to bounded terms. Contributions from the remaining sheets are bounded. This proves the local comparison by compactness away from these points. For the assertion outside a finite set, spread out the two curves, the finite flat maps and the cusp sections over the integers with finitely many primes inverted, retaining the divisor identity for $`j`$. Pulling the pole divisor back to the fiber over a local section $`P`$ and taking the norm of its local equations computes the intersection with $`\phi_*j^*[\infty]`$ on $`E`$. Equivalently the valuation of the determinant of multiplication by the equation is the sum over the geometric fiber with its multiplicities. At a good prime of these models the intersections with the sections $`\phi(c)`$ are the formal depths, hence precisely the stated Néron functions after including $`\log p`$.

For rational $`P`$ away from the cusp images this gives
```math
\sum_{\phi(Z)=P}e_Z(\phi)\,h_{\mathbb P^1}(j(Z))
               =\frac{\deg j}{2}H(P)+O_\phi(1),
                   \qquad \deg j=[\operatorname{SL}_2(\mathbb Z):
                                             \Gamma_0(N)] .         \tag{7}
```
Indeed in summing (6) with normalized place weights the left side computes the absolute heights of the full Galois-stable multiset. On the right all $`\phi(c)`$ are torsion by the Manin–Drinfeld theorem and $`\phi(\infty)=O`$. The full logarithmic canonical abscissa height is invariant under these translations. For this level $`\deg j=41472`$.

The real branches in (1) have a different size. For $`P`$ on the identity circle sufficiently close to $`O`$, write $`v`$ for its positive distance from zero in the real coordinate of length $`\omega`$. Then
```math
g_\infty(P)=-\log v+O_E(v^2),\qquad
     2\pi y_>(v)=\log(c_\phi/v)+O_\phi(v),
```
where $`y_>(v)`$ is the larger inverse on the upper half of (5). The first assertion is the smooth even tangent expansion and the second uses $`\mathsf F(q)=q+O(q^2)`$. The smaller inverse tends to $`1/\sqrt N`$. Thus
```math
W(P)=\log^2\!\left(
       \frac{\sqrt N}{2\pi}(g_\infty(P)+\log c_\phi)\right)
                            +W_{\rm rem}(P)                         \tag{8}
```
near $`O`$ off the origin, where the remainder is bounded and has a common finite limit from both sides. In fact the difference between the two singular squares tends to zero. The other terms of (5) have finite limits by continuity at $`L`$, and the two sides agree by evenness. Multiplying the first term by a smooth cutoff equal to one near $`O`$ and supported where the argument is positive makes the remainder continuous on the full real group after assigning its limiting value at $`O`$.

On the rational lattice the exact argument of (8) uses
```math
g_\infty(P)=H(P)/2-\log B(P)+
                    \tfrac14\sum_{p=2,5,7,17}\chi_p(P)\log p
                            \qquad(P\ne O),                        \tag{9}
```
where $`B(P)>0`$ is the square root of the reduced denominator of $`x(P)`$ and $`\chi_p`$ is one on the singular reduction class and zero otherwise. This follows from the duplication losses in §6 of [`incidence-character-mahler.md`](incidence-character-mahler.md). In its convention $`e_p=\tfrac12\chi_p\log p`$ corrects the full abscissa height, so $`g_p=v_p(B(P))\log p-e_p/2`$. In particular a direct replacement of (1) by the full pushforward (6) would lose both the orientation and the logarithmic scale in (8).

## 4. Algebraic evaluation on a height ball

For rational $`P`$, every inverse point $`Z`$ of $`\phi`$ is algebraic by finiteness. The complex parameter $`iy`$ need not be algebraic. On the imaginary arc one can use the real Legendre parameter $`\lambda=\lambda(iy)\in(0,1)`$, with
```math
j(Z)=256\frac{(1-\lambda+\lambda^2)^3}{\lambda^2(1-\lambda)^2},
  \qquad y=\frac{\operatorname{AGM}(1,\sqrt{1-\lambda})}
                  {\operatorname{AGM}(1,\sqrt{\lambda})} .
```
These are the classical Legendre period and Gauss mean formulas. Equivalently, for $`Y^2=X(X-1)(X-\lambda)`$ the real period is $`\pi/\operatorname{AGM}(1,\sqrt{1-\lambda})`$ and the absolute imaginary period is $`\pi/\operatorname{AGM}(1,\sqrt\lambda)`$, by the complete elliptic integrals of the two intervals. Their ratio is strictly decreasing in $`\lambda`$, with nonzero derivative by differentiation of the integrals. The marked cyclic subgroup on this arc is the order-$`N`$ subgroup of the real identity component, generated analytically by $`1/N`$ in the lattice $`\mathbb Z+iy\mathbb Z`$. Thus for a given algebraic $`Z`$ one tests the finitely many real Legendre roots by this algebraic modular datum. The sign in (1) is the sign of the real algebraic differential ratio $`\phi^*\omega_E/d\lambda`$ on the marked Legendre family, since both $`d\lambda/dy<0`$ and $`u'(y)=-2\pi c_\phi f(iy)`$. The identity component's $`N`$-torsion is locally constant as a marking on the open Legendre interval. The differential ratio can be taken on the finite étale marking cover there. This also treats $`\lambda=1/2`$, where the unmarked $`j`$-coordinate is ramified.

For each AGM start at $`a_0=1,\ b_0=\sqrt{\lambda}`$ or $`\sqrt{1-\lambda}`$. Write $`a_{i+1}=(a_i+b_i)/2,\ b_{i+1}=\sqrt{a_i b_i}`$. Each logarithm of an arithmetic mean is a sum of logarithms of the algebraic factors $`(1+b_i/a_i)/2`$. The log gap $`r_i=\log(a_i/b_i)`$ satisfies
```math
r_{i+1}=\log\cosh(r_i/2)\le r_i/2 .
```
In the height ball $`H(P)\le h`$, each initial gap is $`O_\phi(1+h)`$ by the displayed formula for $`j`$ and (7), since the degrees of the fiber points are bounded by $`\deg\phi`$. The finitely many rational cusp images omitted from (7) have only finitely many interior inverse points and can be included in this bound. Thus replacing each AGM by its $`k`$-th arithmetic mean, with $`k=\lceil(A+3)\log_2(2+h)\rceil`$, approximates each squared logarithm in (1) with absolute error $`O_{\phi,A}((2+h)^{-A})`$ for fixed $`A>0`$. The two towers together have degree at most $`O_\phi(4^k)`$ over $`\mathbb Q`$. This gives an algebraic logarithm model of polynomial degree for the actual weights, with no assertion of a polynomial-time algorithm for enumerating the fibers.

## 5. Rational averages and the Selmer comparison

For $`t\to\infty`$ let $`\nu_t`$ give weight $`e^{-H(P)/(2t)}/\theta_t`$ to $`P\in E(\mathbb Q)`$, with
```math
\theta_t=\sum_{P}e^{-H(P)/(2t)}
                         \sim \frac{2\pi t d_E}{\sqrt{R_E}} .
```
The measures on the real group converge weakly to $`\mu`$. Indeed a nontorsion point has a double generating a dense subgroup of the identity circle, and the torsion hits both components. Every nontrivial real character is therefore nontrivial on rational points. Translation by a fixed rational point changes the Gaussian by $`o(1)`$ in total variation, by ordinary lattice summation, proving the vanishing of the nonconstant Fourier coefficients. The same argument on any fixed coset of $`2E(\mathbb Q)`$ gives uniform probability on the corresponding real component.

The unbounded test (1) is uniformly integrable to every fixed finite positive power. For $`Y`$ sufficiently large,
```math
\nu_t\big(\{P\ne O:\operatorname{dist}(P,O)<e^{-Y}\}\big)
                                                     \ll_E 1/Y .   \tag{10}
```
Use real coordinate distance on the identity circle. Each such point has $`H(P)\ge 2Y-O_E(1)`$, since $`x(P)\asymp_E\operatorname{dist}(P,O)^{-2}`$ there and the naive logarithmic height differs from $`H`$ by a bounded amount. The same bound up to $`O_E(1)`$ holds for every nonzero difference of two such points. Consequently their free projections are distinct and separated by $`\gg_E\sqrt Y`$ in the height norm. In a ball of height $`U`$ the count is zero for $`U\ll_E Y`$ with sufficiently small constant, and otherwise $`O_E(U/Y)`$ by packing in dimension two. Integrating this bound against the Gaussian proves (10). The finitely assigned value at $`O`$ causes no tail. By (8), the contribution of the annulus $`2^j\le-\log\operatorname{dist}(P,O)<2^{j+1}`$ for $`|W|^k`$ is $`O_{\phi,k}((1+j)^{2k}2^{-j})`$.

The same bounds hold for $`Q-P`$ under $`\nu_t\times\nu_t`$. Its point mass at $`R`$ is $`O_E(e^{-H(R)/(4t)}/t)`$, by completing the square and bounding a shifted Gaussian uniformly on the lattice. The difference converges weakly to Haar. Thus its $`W`$-mean tends to (3) with no truncation. It follows that
```math
\boxed{\displaystyle
 \lim_{t\to\infty}
  \frac{1}{2c_\phi c(2\pi t)^2}
     \sum_{P,Q\in E(\mathbb Q)}
         e^{-(H(P)+H(Q))/(2t)}W(Q-P)
             =\frac{C_E d_E^2}{\Omega_E c R_E}.}                   \tag{11}
```
Here $`c=\prod c_p(E)=16`$ and $`d_E=4`$. One may restrict both heights to $`t(\log t)^2`$ at a cost $`o(1)`$ by the second-moment bound and Gaussian tails. The heights of the differences are then at most $`4t(\log t)^2`$, so the finite algebraic replacement in §4 applies uniformly.

At level $`m`$, let $`\kappa_m`$ be the rational Kummer map to $`S_m=\operatorname{Sel}_m(E)`$. Average the inner pair sum in (11) over $`\xi\in S_m`$, restricting to $`\kappa_m(Q-P)=\xi`$, and include the same rational lift multiplicity $`d_m=|E(\mathbb Q)[m]|`$ as in §4 of [`incidence-character-pencil-divisor-heat.md`](incidence-character-pencil-divisor-heat.md). Multiplying this average by $`m^2`$ divides the original sum by exactly $`|\mathcal X[m]|`$, since each pair chooses a unique class and $`|S_m|=m^2d_m|\mathcal X[m]|`$. The resulting limit is the right side of (11) divided by $`|\mathcal X[m]|`$. This exact counting works also for varying $`m`$. The positivity and the algebraic description of the fibers do not identify that limit with one. The ordinary height comparison (7) controls the full divisor and gives no such evaluation of the signed real subset.

The companion check supplies the rational certificate (4), tests the AGM conventions by complementary Legendre parameters, and compares the Mellin integral with numerical integration over the two inverse branches. The latter checks are numerical only.

The companion calculation is in [`incidence-character-pencil-modular-fibers-check.py`](../checks/incidence-character-pencil-modular-fibers-check.py).
