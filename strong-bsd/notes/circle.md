# Two sums on the affine cone of a rank-two elliptic curve

We compute two limits. The arithmetic identity between them remains open. The test itself uses quadratic phases at rational frequencies. The same ordered pairs of coprime moduli that supply a real normalization turn the product of the short sums into a sum at one common modulus. In the case of conductor 389, both limits below use a fixed family of elementary weights and no zero hypothesis.

## 1. The two tests

Use a global minimal equation with coefficients $`a_1,a_2,a_3,a_4,a_6`$. The quadratic map $`Q=(Q_1,Q_2)`$ on four coordinates is
```math
Q_1=X_0X_3-X_1^2,\qquad
 Q_2=X_2^2+a_1X_1X_2+a_3X_0X_2-X_1X_3-a_2X_0X_3
                 -a_4X_0X_1-a_6X_0^2.
```
Its projective zero locus is $`E`$ in the coordinates $`[1:x:y:x^2]`$, with $`[0:0:0:1]`$ at infinity. Let $`W(X)=w(|X|)\chi(X/|X|)`$ be smooth, supported off zero, with $`w`$ compactly supported in a sufficiently small interval of positive radii. Require
```math
\int_0^\infty w(v)\,dv=0,\qquad \int_0^\infty w(v)\,\frac{dv}{v}=1.
```
Two distinct radial dilates of one nonnegative bump give such a function by linear combination. Take $`\chi=1`$ near the real zero locus on the sphere and supported where $`dQ`$ has rank two. Choose radii so small that $`|Q_i|<1`$ on the support. Write
```math
\Theta_B(\alpha)=\sum_{X\in\mathbb Z^4}W(X/B)e^{2\pi i\alpha\cdot Q(X)}.
```
For integers $`q\ge2`$, put
```math
\begin{split}
 U(q)&=q^{-2}\sum_{a\bmod q}\Theta_{\sqrt q}(a/q),\\
 A(q)&=\sum_{a\bmod q}^{*}
         \int_{\|\beta\|_\infty\le q^{-4+1/3}}
               \Theta_{q^2}(a/q+\beta)\,d\beta .
\end{split}                                                        \tag{1}
```
The frequencies are pairs. The star means $`\gcd(a_1,a_2,q)=1`$, using these indices for frequency coordinates only. Centered boxes are read on the torus. The first sum equals the **full** torus integral at that scale since a multiple of $`q`$ in the range of either quadratic form must vanish. The second uses the rational arcs of exact denominator $`q`$ at a larger scale.

Let $`\Phi_n`$ be the $`n`$-fold convolution of the probability density
```math
f(u)=\frac{\lambda e^{-\lambda(u-a)}}{1-e^{-32\lambda}}
                  \mathbf 1_{[a,a+32]}(u),
             \qquad \lambda=7/10,\quad a=1/32.
```
The only derivative weight needed for conductor 389 is
$`\Psi_j=\Phi_j+2\Phi_j'`$. For other curves a fixed polynomial in derivatives can be used as in §4. Take $`n`$ sufficiently large and form the finite sums
```math
\begin{split}
 \mathcal A_n&=-\sum_{q\ge2}\Psi_{2n}(\log q)\,A(q),\\
 \mathcal C_n&=2\sum_{\substack{m,l\ge2,\ m\ {\rm odd}\\(m,l)=1}}
       \frac{\Phi_n(\log m)\Phi_n(\log l)}{ml}\,U(m)U(l).
 \end{split}                                                       \tag{2}
```
For $`q=ml`$ in the second sum, the exact identity
```math
U(m)U(l)=q^{-2}\sum_{a\bmod q}
      \Theta_{\sqrt m}(la/q)\Theta_{\sqrt l}(ma/q)                 \tag{3}
```
follows by the Chinese remainder theorem. Furthermore
$`\Phi_{2n}=\Phi_n*\Phi_n`$, so the long test uses the additive convolution of the two logarithmic scales.

Suppose the analytic and rational ranks are two. Use $`C_E=L''(E,1)/2`$, the full period $`\Omega_E`$, $`c=\prod_p c_p(E)`$, $`d=\# E(\mathbb Q)_{\rm tors}`$, and $`R`$ the regulator for $`H(P)=\lim_j 4^{-j}h_x(2^jP)`$. Then
```math
\boxed{\displaystyle
 \lim_n\mathcal A_n=\frac{2\Omega_E c}{C_E},\qquad
 \lim_n\mathcal C_n=\frac{2d^2}{R}.}                               \tag{4}
```
Consequently $`C_Ed^2/(\Omega_E cR)`$ is the ratio of the two limits, with $`\mathcal C_n`$ in the numerator. If Sha is finite, the missing equation is
```math
\mathcal C_n-\#\mathrm{Ш}(E)\,\mathcal A_n=o(1).                   \tag{5}
```
One can also pose the weaker question of whether some positive integer multiple of $`\mathcal C_n`$ differs by $`o(1)`$ from an integer multiple of $`\mathcal A_n`$. That is equivalent to rationality of this normalized coefficient.

## 2. The short sums

Write $`F(t)=\int_{\mathbb T^2}\Theta_{e^{t/2}}`$. Each rational point supplies two opposite primitive vectors of common log norm $`h(P)`$, where
$`h(P)=2H(P)+O_E(1)`$ by the degree-four embedding. Equivalently $`x^2`$ gives the fourth coordinate and the Weierstrass equation bounds the other coordinates in terms of $`1,x,x^2`$ at all places. Put
```math
K(v)=\sum_{j\ge1}w(je^{-v}),\qquad
 F(t)=2\sum_{P\in E(\mathbb Q)} K(t/2-h(P)).
```
The function $`K`$ vanishes sufficiently far to the left. It and its derivatives decay faster than any exponential to the right by Poisson summation on the even extension of $`w`$, using $`\int w=0`$. Its bilateral Laplace integral with weight $`e^{-sv}`$ is
$`\zeta(s)\int_0^\infty w(x)x^{s-1}dx`$, initially for $`\Re s>1`$ and then by continuation at zero. In particular
```math
\int_\mathbb R K(v)\,dv=-1/2 .             \tag{6}
```
The two signs of a primitive lift are essential here. Both $`F(t)`$ and $`F'(t)`$ are $`O_E(1+t)`$ for $`t\ge0`$.

For $`x\ge0`$ we have
```math
\#\{P:2h(P)\le x\}=\frac{\pi d}{4\sqrt R}\,x+O_E((1+x)^{1/3}).   \tag{7}
```
For clarity, the plane lattice estimate follows by bracketing a disk of radius $`r\ge2`$ between the convolutions of disks of radii $`r\pm r^{-1/3}`$ with a probability bump of radius $`r^{-1/3}`$. The area error is $`O(r^{2/3})`$. The nonzero frequencies cost
$`O_E(r^{1/2}\sum_{\xi\ne0}|\xi|^{-3/2}(1+r^{-1/3}|\xi|)^{-3}) =O_E(r^{2/3})`$
on the dual lattice, by the disk transform and the usual bound $`J_1(u)=O(u^{-1/2})`$ for $`u\ge1`$. The bounded change in the squared radius for $`h`$ preserves this error.

Let $`M(s)=\int f(u)e^{su}du`$. One has $`\|\Phi_n\|_\infty+\|\Phi_n'\|_1=O(n^{-1/2})`$. Indeed $`|M(i t)|`$ is at most $`e^{-b t^2}`$ near zero for some $`b>0`$ by positive variance, strictly below one on compact sets avoiding zero and $`O(1/|t|)`$ at infinity. Fourier inversion bounds the supremum. For the variation one can use log concavity under convolution and unimodality. Alternatively, with $`\mu=\int u f(u)du`$, Plancherel applied to $`t(e^{-it\mu} M(it))^n`$ and its first derivative gives
```math
\|\Phi_n'\|_2=O(n^{-3/4}),\qquad
 \|(u-n\mu)\Phi_n'\|_2=O(n^{-1/4}).
```
Here the derivative of the centered characteristic function is $`O(|t|)`$ near zero and bounded elsewhere. Weighted Cauchy–Schwarz gives the stated variation.

Apply (7) by integration by parts to
$`\sum_P \Phi_n(2v+2h(P))`$. For $`v`$ in the support of $`K`$ the error is $`O_E(n^{-1/6})`$, since relevant $`2h(P)`$ are $`O(n)`$. The main term is $`\pi d/(4\sqrt R)`$ times $`\int_{2v}^\infty\Phi_n`$. Hence (6) gives
```math
I_n:=\int_\mathbb R\Phi_n(t)F(t)\,dt
   =4\int_\mathbb R K(v)\sum_P\Phi_n(2v+2h(P))\,dv
   =-\frac{\pi d}{2\sqrt R}+O_E(n^{-1/6}).                         \tag{8}
```
The integral from $`2v`$ equals one for $`2v\le an`$, and the remaining tail of $`K`$ is negligible.

To pass to (2), let $`g_n(x)=x^{-1}\Phi_n(\log x)F(\log x)`$ for $`x>0`$. Its integral is $`I_n`$ and its variation is $`O_E(n e^{-an})`$. For odd $`j\le e^{an/2}`$, summing on multiples of $`j`$ therefore gives $`I_n/j+O_E(ne^{-an})`$. On odd multiples the main term is $`I_n/(2j)`$ with the same error. For larger $`j`$, either sum in absolute values is $`O_E(n^2/j)`$ by the support and the pointwise bounds. Möbius inversion gives
```math
\mathcal C_n=I_n^2\sum_{j\ {\rm odd}}\frac{\mu(j)}{j^2}
                +O_E(n^4 e^{-an/2})
             =\frac8{\pi^2}I_n^2+O_E(n^4e^{-an/2}).
```
This proves the second limit of (4).

## 3. Complete sums on the long arcs

Put
```math
B_q=q^{-4}\sum_{a\bmod q}^{*}\sum_{X\bmod q}e^{2\pi i a\cdot Q(X)/q},
       \qquad D(s)=\sum_{q\ge1}B_q q^{-s},\quad B_1=1 .
```
For every $`L>0`$,
```math
A(q)=2\Omega_E B_q+O_L(q^{-L}).           \tag{9}
```
In fact, split the lattice into classes modulo $`q`$ and apply Poisson summation. With $`B=q^2`$ and $`\gamma=B^2\beta`$, the zero frequency contributes
$`B_q\int_{\|\gamma\|_\infty\le q^{1/3}}\int W(X)e^{2\pi i\gamma\cdot Q(X)}\,dX\,d\gamma`$.
For a nonzero dual index $`h`$ integrate by parts in $`X`$. Each such frequency before summing classes contributes the usual scaling $`(B/q)^4`$ times
$`O_j(((1+\|\gamma\|)q/(B|h|))^j)`$.
On the indicated box this saves arbitrarily many powers of $`q`$ after summing the $`O(q^2)`$ frequencies $`a`$, the $`q^4`$ classes and integrating in $`\beta`$. The zero frequency integral extends to all $`\gamma`$ to the same accuracy because $`Q`$ is a submersion on the support and hence pushes $`W(X)dX`$ to a smooth compactly supported density.

By Fourier inversion the resulting integral is the value of this density at zero. On $`X=(v,vx,vy,vx^2)`$, evaluating the determinant in $`X_3,X_2`$ gives the fiber measure
```math
\left|\frac{dv}{v}\right|
           \left|\frac{dx}{2y+a_1x+a_3}\right|.
```
The omitted points of the projective curve have measure zero. Each sign of $`v`$ gives radial integral one. This proves (9) for the full real period, including every real component.

The coefficients $`B_q`$ are multiplicative by the Chinese remainder theorem. Write $`S_k=p^{-2k}\#\{X\bmod p^k: Q(X)=0\}`$, $`S_0=1`$, and $`C_k`$ for the same expression restricted to primitive vectors, $`k\ge1`$. Then
```math
B_{p^k}=S_k-S_{k-1},\quad S_1=C_1+p^{-2},\quad
 S_k=C_k+S_{k-2}\quad(k\ge2).
```
The first identity is frequency orthogonality. The last follows by putting $`X=pY`$. Thus, with $`z=p^{-s}`$,
```math
D_p(s)=\frac{G_p(z)}{1-z^2},\qquad
 G_p(z)=(1-z)\Big(1+p^{-2}z+\sum_{k\ge1}C_k z^k\Big).             \tag{10}
```
At a good prime the primitive density is
$`(1-p^{-1})\# E(\mathbb F_p)/p`$ for every $`k`$, by smooth lifting. In particular, writing $`a_p=p+1-\#E(\mathbb F_p)`$ at such primes,
```math
G_p(z)=1-(1-p^{-1})a_p p^{-1}z-p^{-2}z^2 .
```

At any prime $`C_k`$ is eventually constant. Indeed on the compact primitive locus in $`\mathbb Z_p^4`$, the zero fiber is smooth over $`\mathbb Q_p`$. Use the implicit function theorem in finitely many compact open charts about this fiber, keeping two coordinates and $`Q`$ as the other two coordinates. Shrink and subdivide into disjoint compact open sets with constant Jacobian absolute value and product boxes in these coordinates. Outside these charts no vector can satisfy the congruences for arbitrarily large $`k`$. Consequently $`p^{2k}`$ times the Haar volume of the primitive inverse image of $`p^k\mathbb Z_p^2`$, which is $`C_k`$, eventually equals the fiber measure in these charts. In the displayed fiber measure above, primitivity fixes $`|v|_p`$ at each base point, giving multiplicative volume $`1-p^{-1}`$ for $`|dv/v|_p`$. The measure on $`E(\mathbb Q_p)`$ of a minimal differential is $`c_p L_p(E,1)^{-1}`$, by the formal kernel of measure $`p^{-1}`$, the nonsingular reduction group and the component quotient. This gives the polynomial identity at one
```math
G_p(1)=(1-p^{-1})c_p L_p(E,1)^{-1}.
```
In particular the whole argument applies at two. For conductor 389 the only bad prime is of type $`I_1`$.

We obtain
```math
D(s)=\frac{\zeta(2s)H(s)}{\zeta(1+2s)L(E,1+s)},\qquad
 H(s)=\prod_p\frac{G_p(p^{-s})}{(1-p^{-1-2s})L_p(E,1+s)^{-1}},
 \qquad H(0)=c.                                                   \tag{11}
```
The Dirichlet series converges absolutely for $`\Re s>1/2`$. The product for $`H`$ converges normally for $`\Re s>-1/6`$. At good primes the numerator minus the denominator is
$`a_p p^{-2}z-p^{-2}z^2-a_p p^{-2}z^3+p^{-2}z^4`$.
The assertion follows from $`|a_p|\le2\sqrt p`$, and the denominators are nonzero in the strip. At the origin the central double zero, $`\zeta(0)=-1/2`$ and the simple pole of $`\zeta(1+2s)`$ give
```math
D(s)=-\frac{c}{C_Es}+O_E(1).                 \tag{12}
```

## 4. A bounded contour

The transform of the density is
```math
M(s)=\frac{\lambda e^{as}}{\lambda-s}
                 \frac{1-e^{-32(\lambda-s)}}{1-e^{-32\lambda}}.
```
Take the closed rectangle
```math
-1/16\le \Re s\le 9/16,\qquad |\Im s|\le 13/16 .
```
On its left edge $`|M(s)|\le e^{-a/16}<1`$, by positivity. For $`-1/16\le\Re s\le9/16`$ and $`|\Im s|\ge13/16`$,
```math
|M(s)|\le\frac{(7/10)e^{9/512}(1+e^{-22/5})}
                 {(1-e^{-112/5})|\Im s|}<0.9.
```
The following fixed polynomial prescription handles each rank-two curve separately. Start with $`P(s)=1-2s`$. Multiply it by factors $`1-s/\rho`$ for every remaining noncentral pole of $`(1-2s)D(s)`$ in the rectangle, with multiplicities. It suffices to take the zeros of the two denominator functions there, omitting the center. This is a finite prescription with real coefficients by conjugation. In this general version use $`\Psi_j=P(-\partial_u)\Phi_j`$. This polynomial can require spectral information about the curve. For 389 it is just the initial factor by §5.

Bilateral inversion and absolute convergence give
```math
\sum_{q\ge1}\Psi_j(\log q) B_q
      =\frac1{2\pi i}\int_{\Re s=9/16} P(s)D(s)M(s)^j\,ds .
```
All sufficiently large convolution powers are differentiable as often as needed and supported away from zero. On the original line the tails above and below the rectangle are exponentially small by the preceding bound, the $`1/|\Im s|`$ decay and absolute convergence. Shift **only the bounded segment** to the left edge. The three added sides are exponentially small because all poles there have been canceled. The residue at zero is $`-c/C_E`$ since $`M(0)=P(0)=1`$. To use (9), the derivative norms of any fixed orders of $`\Phi_j`$ are bounded uniformly for large $`j`$ by convolution with the remaining probability densities, and $`\log q\ge aj`$ on the support. Thus the error in (9) is exponentially small after summation as well. This proves the first assertion of (4), with exponential error.

## 5. The curve of conductor 389

Take $`E:y^2+y=x^3+x^2-2x`$. The elementary descent in [`descent-radii.md`](descent-radii.md) gives rank two, no rational torsion, conductor 389 and $`c=1`$. The bad prime is split multiplicative since $`-c_6=856`$ is a square modulo 389, so the functional sign is positive. The central value vanishes by the analytic rank-zero theorem together with the independent points. This use of the rank-zero theorem only excludes a nonzero central value.

First, $`\zeta(1+2s)`$ has no zero on the rectangle. For $`w=1+2s`$ with $`7/8\le\Re w\le1`$ and $`|\Im w|\le13/8`$, Euler–Maclaurin gives
```math
\left|\zeta(w)-\frac1{w-1}-\frac12\right|
 \le \frac{|w|}{12}+\frac{|w(w+1)|}{12(1+\Re w)} .
```
Away from the pole this is less than $`1/2`$, whereas
$`|(w+1)/(2(w-1))|>1/2`$. For $`\Re w>1`$ use absolute convergence of the Euler product.

Here is a check on the **entire disk** $`|s|\le1`$ containing the rectangle. Put $`\alpha=2\pi/\sqrt{389}`$, $`g(y)=\sum_{k\ge1}a_k e^{-\alpha k y}`$, where $`a_k`$ are the Fourier coefficients of $`E`$. The completed function has the expression
```math
\alpha^{-(1+s)}\Gamma(1+s)L(E,1+s)
   =2\int_1^\infty g(y)\big(\cosh(s\log y)-1\big)\,dy .
```
This follows from the usual split Mellin integral and central vanishing, with analytic continuation at a gamma pole if needed. After dividing by $`s^2`$ the result differs from
$`A=\int_1^\infty g(y)\log^2y\,dy`$
by at most
```math
J=\int_1^\infty |g(y)|\big(y+y^{-1}-2-\log^2y\big)\,dy
```
throughout the disk, by the series of $`\cosh`$. The integer check in [`circle-389.py`](../checks/circle-389.py) gives
```math
A>2.20,\qquad J<1.95 .
```
Thus the center has order exactly two and there is no other zero of the completed function on that disk. This proves that $`P(s)=1-2s`$ suffices for the two tests. The arithmetic comparison (5) is still unresolved.

For details of the integer bounds, direct counts and Hecke recursion give
$`(a_1,\ldots,a_{12})=(1,-2,-2,2,-3,4,-5,0,1,6,-4,-4)`$.
Use $`|a_k|\le 2k`$, by the divisor bound $`d(k)\le 2\sqrt k`$. For $`x=e^{-\alpha y}\le0.73`$ the omitted tail is at most $`360x^{13}`$. The script uses the positive and negative parts of the list with an additional coefficient $`-360`$ at index thirteen. Their difference bounds $`g`$ below and their sum bounds $`|g|`$ above. Horner multiplication rounded down at integer scale $`10^{21}`$ loses less than thirteen units. On $`[1,64]`$ divide into cells of width $`1/128`$. Bound the exponential on the grid by iterating the lower linear and upper quadratic Taylor bounds for $`e^{-\alpha/128}`$, using $`0.3185<\alpha<0.3186`$. Bound each increment $`\log(1+1/j)`$ by $`1/(j+1)`$ and $`1/j`$. Both real kernels increase and the two polynomials with nonnegative coefficients decrease in $`y`$, so opposite endpoints give one-sided bounds. The script checks $`A_{[1,64]}>2.21,\ J_{[1,64]}<1.94`$. On the tail each integral is bounded in absolute value by
$`\int_{64}^\infty 3y e^{-\alpha y}dy<10^{-5}`$.
