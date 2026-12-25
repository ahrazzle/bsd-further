# Exact positive square tests and their normalization

Keep the assumptions and notation of [the order coefficient calculation](circle-density.md) and the long angular functional $`\mathcal A_n`$ of [the angular calculation](circle-real.md). Write
```math
A=2\Omega_E c/C_E,\qquad I=-\pi d/(2\sqrt R).
```
There is a bounded nonnegative family of tests, evaluated at the same scales in the two sums, which selects the rational points exactly and gives a nonzero long limit. Even fixing every rational test value, positivity and a uniform bound of one permit arbitrary nonnegative multiples of that analytic limit.

## 1. The exact tests

Use $`h`$ of §2 of the order coefficient calculation and let
```math
h_a=h-\widehat h,\qquad
       J_Y^a(\theta)=\frac2Y\sum_{m\ge1}c_m(\theta)h_a(m/Y).
```
Thus $`\widehat h_a=-h_a,\ h_a(0)=-1,\ \widehat h_a(0)=1`$. Here $`\theta`$ is a tuple of finite projective directions. For a rational direction $`v`$ in primitive integral coordinates, (3) of that calculation gives
```math
J^a_{\sqrt{\Delta(v)}}(v)=\mathbf1_{\Delta(v)\ {\rm square}}
                                                \qquad(\Delta(v)>0).
                                                                    \tag{1}
```
The two sides of the reflection have equal length and opposite weights.

The bound $`|J^a_Y|\ll_h1`$ holds uniformly for all $`Y>0`$ and all directions. To see this put $`d_m=|c_m(\theta)|`$, a multiplicative sequence. At each prime
$`\sum_{k\ge0}d_{p^k}/p^k\le(1-p^{-1})^{-1}`$ by the index formula. Thus $`\sum_{m\le x}d_m/m\ll\log(2x)`$. Also
```math
\sum_{p^k\le x} k\log p\,d_{p^k}\ll x .
```
For $`k=1,2`$ use $`d_p\le1,\ d_{p^2}\le p`$ and the Chebyshev bound. The other terms cost $`O(x^{5/6}\log^2(2x))`$ by $`d_{p^k}\le p^{k/2}`$. Expanding $`\log m`$ according to exact prime powers gives $`\sum_{m\le x}d_m\log m\ll x\sum_{l\le x}d_l/l\ll x\log(2x)`$. Separate $`m\le\sqrt x`$ using the first bound to deduce $`\sum_{m\le x}d_m\ll x`$. Schwartz decay proves the claim.

For a real direction $`\xi`$ write $`\Delta_\infty(\xi)=\Delta(\xi_0)`$ using either Euclidean unit representative $`\xi_0`$. Define
```math
T_t(\xi,\theta)=
 \begin{cases}
   \big(J^a_{e^{t/2}\sqrt{\Delta_\infty(\xi)}}(\theta)\big)^2,
                                         &\Delta_\infty(\xi)>0,\\
   0,&\Delta_\infty(\xi)\le0 .
 \end{cases}                                                        \tag{2}
```
At $`t=4\log\|v\|`$, a primitive rational direction $`v`$ with $`\Delta(v)>0`$ has $`T_t(v)=\mathbf1_{\Delta(v)\ {\rm square}}`$ exactly, because the quartic has degree four. Branch points have been excluded, as they are finite in number. Fix a constant $`L>1`$ bounding every $`T_t`$.

For any fixed real polynomial $`P`$ with $`P(0)=0,\ P(1)=1`$, set
```math
\begin{split}
 B_n(P)&=4\sum_{\substack{v\in\mathbb P^1(\mathbb Q)\\\Delta(v)>0}}
        \Phi_n(4\log\|v\|)\,P(T_{4\log\|v\|}(v)),\\
 Z_n(P)&=\int_\mathbb R\Phi_n(t) P(T_t)\,dt .
 \end{split}
```
The individual rational values are independent of this polynomial. From the point lattice estimate of [the first calculation](circle.md), with $`h_P=\log\|v_P\|`$ for the primitive abscissa vector, we have
```math
B_n(P)=-I+O_E(n^{-1/6}).                        \tag{3}
```
Indeed each nonbranch square slope corresponds to two points, $`h_P`$ differs by $`O_E(1)`$ from the full canonical height, and
$`\#\{P:h_P\le x\}=\pi d x/\sqrt R+O_E((1+x)^{1/3})`$. Integrate against the indicated convolution power, using its variation $`O(n^{-1/2})`$.

## 2. Higher angular moments

Here is the extension of (9) of the order coefficient calculation needed for these tests. For any fixed $`k\ge1`$, and $`c_1 n\le\log Y_i\le c_2n`$ with fixed $`0<c_1<c_2`$, the long angular sum at the finite places alone satisfies
```math
\mathcal A_n\left(\prod_{i=1}^k J^a_{Y_i}\right)
       =A\Pr\left(S_{2n}>\sum_i\log Y_i\right)+O_k(n^{-1/2}),     \tag{4}
```
where $`S_{2n}`$ is a sum of $`2n`$ independent variables of the original density $`f`$. Here and below constants may also depend on the curve, weights and fixed scale bounds.

We record the changes in the proof for completeness. For $`z=p^{-s}`$ replace the two-variable local series (8) of that calculation by
```math
\frac{\prod_i(1-z X_i)}{(1-p^{-1-2s})L_p(E,1+s)^{-1}}
          \int\prod_i Z_{p,\theta}(X_i)\,dG_p(z)(\theta).
```
The constant and single-degree coefficients are unchanged. For each fixed $`k`$, total degree two uses the previous bounds on $`c_{p,2}`$ and $`c_{p,1}^2`$. Degree at least three is $`O_k(p^{-3/2+4\delta})`$ in the absolute coefficient norm at $`X_i=p^{-1+\delta}`$, $`\delta=1/32,\ \Re s\ge-\delta`$. Indeed $`|c_{p,j}|\le p^{j/2}`$ and the number of monomials of degree $`j`$ is $`O_k((j+1)^{k-1})`$. Use $`\|G_p(z)\|\ll p^\delta`$ and then the linear factors as before. At the center, $`Z_{p,\theta}(1/p)=(1-1/p)^{-1}`$ on the elliptic support, so all $`k`$ linear factors cancel there. Thus the same weighted summability and center value $`c`$ hold for the $`k`$-variable correction.

In the inversion on $`\Re s=1/n,\ |\Im s|\le13/16`$, the needed estimate for every index $`j\ge1`$ is
```math
\frac2Y\sum_{l\ge1}l^{-s}h_a(lj/Y)
  =Y^{-s}j^{s-1}\,2\int_0^\infty h_a(x)x^{-s}dx+
              O(j^{-1}(j/Y)^{1/32}).
```
Although $`h_a(0)\ne0`$, this follows by treating $`(0,j/Y)`$ separately when $`j<Y`$ and using the variation on $`[j/Y,\infty)`$. For example $`x^{-s}h_a(x)`$ and its derivative on $`(0,1)`$ are $`O(x^{-1/4})`$ and $`O(x^{-5/4})`$ for $`n\ge4`$, which suffices. For $`j\ge Y`$ bound the terms separately. On $`\Re s\ge0`$ the original sum is $`O(1/j)`$ for every scale $`Y>0`$. The integral factor equals one at zero. Multiplying these estimates and using the weighted norm just proved gives (4) by the same bounded contour and survival integral.

For scales depending measurably on the real direction the main Poisson term is integrated against $`\kappa_\infty=x_*|\omega|_\infty/\Omega_E`$. This follows directly from the real angular identity, with the per-denominator error bounded uniformly by $`O_k(q^{-2})`$ since the tests are bounded. The contour operation on the finite factors can be performed for each real direction separately. Even for arbitrarily small positive $`Y_i`$, the main Poisson term after the $`n`$-average is $`O_k(\log(2n))`$, by the uniform $`O(1/j)`$ bound on the segment $`1/n`$ and absolute integration of the scalar pole there. These facts also follow by truncating each $`J^a`$, then using the bound in §1 for absolute sums.

## 3. The relative mass and its freedom

For any $`P,Q`$ as in §1 the limits are
```math
\boxed{\displaystyle
    2\,\mathcal A_n\big(Z_n(P)Z_n(Q)\big)
       = A P'(0)Q'(0)+O_{P,Q}(n^{-1/2}).}                          \tag{5}
```
Indeed take $`t,u`$ independently of density $`\Phi_n`$. For a monomial $`T_t^j T_u^l`$ with $`j,l\ge1`$, apply (4) with $`2(j+l)`$ factors. The log threshold is
```math
jt+lu+(j+l)\log\Delta_\infty(\xi).
```
The branch points have $`\kappa_\infty`$-measure zero. Also
$`\kappa_\infty(0<\Delta_\infty\le b)\ll_E\sqrt b`$ for $`0<b\le1`$, by simple zeros on projective directions and the real elliptic differential. Thus one may omit $`\Delta_\infty<e^{-n/64}`$ at exponentially small cost by §2. Elsewhere all the log scales lie between fixed positive multiples of $`n`$, using $`t,u\ge n/32`$. The logarithm of $`\Delta_\infty`$ is integrable, so its contribution to the survival probability is $`O_{j,l}(n^{-1/2})`$ by the density bound for $`S_{2n}`$.

When $`j=l=1`$, $`t+u`$ has the same continuous law as the independent $`S_{2n}`$, giving probability $`1/2`$. For $`j+l>2`$ the threshold without the logarithmic shift has larger mean by a fixed positive multiple of $`n`$. Its survival probability is exponentially small by the bounded-variable exponential moment estimate. Expanding the polynomials gives (5).

One can realize any value $`a\ge0`$ for the derivative at zero while keeping $`0\le P\le1`$ throughout $`[0,L]`$. For a sufficiently large positive integer $`m`$ let
```math
D_m(x)=1-(1-x)^2(1-x/L)^{2m}.
```
The subtracted term belongs to $`[0,1]`$ on $`[0,1]`$. On $`[1,L]`$ it is bounded by $`(L-1)^2(1-1/L)^{2m}\le1`$. The endpoint conditions are $`D_m(0)=0,\ D_m(1)=1`$, and $`D_m'(0)=2+2m/L`$. Choose $`m`$ also with $`D_m'(0)\ge a`$, and use
```math
P_a=\alpha D_m+(1-\alpha)D_m^2,\qquad
                           \alpha=a/D_m'(0).
```
In particular $`P_1`$ gives bounded nonnegative tests at the identical lengths with
```math
\frac8{\pi^2} B_n(P_1)^2\longrightarrow\frac{2d^2}{R},
 \qquad        2\,\mathcal A_n(Z_n(P_1)^2)\longrightarrow A .
```
On the other hand $`P_a`$ for arbitrary $`a`$ gives exactly the same rational sum at every $`n`$ and long limit $`a^2 A`$ with the same prefactor two. This also implies divergence of the total variation of $`\mathcal A_n`$ since each $`Z_n(P_a)^2`$ has supremum norm at most one.

Thus the common positive tests are available even at the critical lengths. The projection onto the first powers in (5) leaves the long normalization free. An arithmetic comparison proving $`8I^2/\pi^2=\#\mathrm{Ш}(E)A`$ still has to select a normalization for independent reasons.
