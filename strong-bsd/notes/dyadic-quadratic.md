# A quadratic identity for the level-four operator

**Research draft, 20 December 2026.** The proposed operator identity uses mean square norms at level four times the conductor. The [finite calculation](dyadic-effective.md) converts the normalization before applying the bounds. The note has no Lean verification or external review.

Take $`N=389`$, the space and operators $`V,\ P_r`$ of [`dyadic-transfer.md`](dyadic-transfer.md) and [`dyadic-square.md`](dyadic-square.md), and use normalized mean square norms. We work at level $`4N`$ without the extra character. We prove an operator estimate using explicit matrices at this level,
```math
\|P_1 V^{n-1}\|=\|P_2 V^{n-1}\|\ll n^{-1/2}\qquad(n\ge1).
                                                                    \tag{1}
```
The right side of (8) below gives a polynomial bound at every $`n`$. It follows that
```math
H(R_a)=\lambda\log D+C_E+o(a^{-1/2}),\qquad
       \lambda=80/39,\quad D=2^{a-1},                               \tag{2}
```
where $`C_E`$ is the explicit constant of [`dyadic-square.md`](dyadic-square.md) (10). These estimates concern the two Fourier projections and the heights. They do not require a decay estimate for the operator norm of $`V^n`$ itself.

## 1. The involution

For a real positive-determinant matrix $`M`$ with bottom row $`c,d`$ write
```math
(G|M)(z)=\exp(-3i\arg(cz+d)/2)G(Mz),
```
using the principal argument. In all products below where both matrices have positive lower-left entry and so does their product, slash multiplication has no sign ambiguity. The two arguments add to a number between 0 and $`2\pi`$ whose exponential is in the upper semicircle, hence their sum is the principal argument. Translations and positive dilations contribute no phase.

Put
```math
\beta=\begin{pmatrix}4&-1\\4N&1-N\end{pmatrix},\qquad
                 W G=e^{-\pi i/4}G|\beta .
```
The matrix $`\beta`$ normalizes $`\Gamma=\Gamma_0(4N)`$. Indeed conjugation preserves integrality and the lower-left divisibility by $`4N`$, by direct multiplication using $`N\equiv1\bmod4`$, and $`\beta^2/4\in\Gamma`$. We have
```math
\theta(\beta z)=e^{-\pi i/4}
                   \left(\frac{4Nz+1-N}{2}\right)^{1/2}\theta(z).
                                                                    \tag{3}
```
To check this put $`w=4z-1,\ C=Nw+1`$. Then $`\beta z=w/C=1/N-1/(NC)`$. Group the theta sum by residue modulo $`N`$ and use Poisson summation as in [`dyadic-transfer.md`](dyadic-transfer.md) §5.1. This yields
```math
\sqrt{\frac{C}{2iN}}\sum_{l\in\mathbb Z}
       e(l^2 C/(4N))\sum_{x\bmod N}e((x^2+lx)/N).
```
The usual quadratic Gauss sum at the prime $`N\equiv1\bmod4`$ gives the inner sum $`\sqrt N e(-l^2(3N+1)/(4N))`$. The product of the two phases is $`e(l^2(z-1))=e(l^2 z)`$, proving (3).

The function $`y^{3/4}\theta(z)^3`$ has the same transformation law as $`G`$, since $`v_\theta^3=\overline{v_\theta}`$. Under $`W`$ it is sent to its negative by (3). Divide $`G`$ by this function away from its null set to get a $`\Gamma`$-invariant measurable function. Thus $`W`$ preserves the law and squares to the identity. It is an isometry by change of variables, so is self-adjoint.

## 2. The four matrices

Put $`L_c=\left(\begin{smallmatrix}1&0\\c&1\end{smallmatrix}\right)`$, $`T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)`$, $`M_j=L_N T^j`$. Using representatives $`1,2,3,4`$ for $`V`$, we get
```math
A=VW=e^{-\pi i/4} A_0,\qquad
                A_0 G=2^{-3/2}\sum_{j=0}^3 G|M_j
```
since $`\beta\left(\begin{smallmatrix}1&j\\0&4\end{smallmatrix}\right)/4=M_{j-1}`$. We claim
```math
A^2=(I+A)/2 .                                  \tag{4}
```
Here is the full multiplication check. The four rows of products come from
```math
M_j M_k=
 \begin{pmatrix}
  1+jN & k(1+jN)+j\\
  N(2+jN)&1+jN+kN(2+jN)
 \end{pmatrix}.
```
For $`j=0`$ these are $`L_{2N}T^k`$. The function $`G|L_{2N}`$ acquires the factor $`i`$ under translation by $`-1`$, since $`L_{2N}T^{-1}L_{2N}^{-1}\in\Gamma`$ has lower row $`4N^2,1-2N`$ and conjugate theta multiplier $`i`$. The sum over $`k`$ vanishes. Also $`G|L_N`$ has period four, by $`L_N T^{-4} L_N^{-1}`$ with lower row $`4N^2,1-4N`$ and multiplier one.

For $`j=2`$ all products belong to $`\Gamma`$. At $`k=0`$ the multiplier is $`i`$, since $`d=1+2N\equiv3\bmod8`$ and
```math
\left(\frac{2N(N+1)}d\right)=\left(\frac{-2}d\right)=1
```
by $`4N(N+1)=d^2-1`$. The lower-right entry at general $`k`$ differs by a multiple of the lower-left entry, divisible by four, so the multiplier is unchanged. The sum gives $`4i G`$.

For $`j=1,3`$, write $`M_j M_k=\gamma_j M_{j+k}`$. Then $`\gamma_j\in\Gamma`$ has bottom row
```math
N(1+jN)^2,\quad d'=1-jN-j^2N^2 .
```
The first entry is positive and divisible by four. Its symbol at $`d'`$ is one by $`d'\equiv1\bmod N`$ and reciprocity. Thus the multipliers are $`i,1`$, respectively, as $`d'\equiv3,1\bmod4`$. The period four already checked gives the sum $`(1+i)\sum_k G|M_k`$ from these two rows. Hence
```math
A_0^2=\tfrac i2 I+\tfrac{1+i}{2\sqrt2}A_0 .
```
Multiplication by the indicated phase proves (4).

## 3. A commuting self-adjoint parameter

By (4) the two eigenspaces of $`A`$ of eigenvalues $`1,-1/2`$ span the space. They are orthogonal. Indeed $`A`$ is a contraction by (2) of [`dyadic-transfer.md`](dyadic-transfer.md) and the isometry of $`W`$, so $`Ax=x`$ implies $`A^*Ax=x`$ and $`A^*x=x`$. Write $`P`$ for the orthogonal projection onto the first eigenspace and $`Q=I-P`$. Thus
```math
A=\tfrac32P-\tfrac12 I,\qquad V=AW,\qquad
                 Z=PW+WP-W=PWP-QWQ .
```
The operator $`Z`$ is self-adjoint of norm at most one by its two diagonal blocks. It commutes with $`P`$ and with $`W`$, hence with $`V`$. Since $`A^{-1}=3P-2I`$, we get
```math
V+\tfrac12 V^{-1}=\tfrac32 Z,\qquad
                 V^2-\tfrac32 ZV+\tfrac12 I=0.                    \tag{5}
```
Use the polynomials
```math
u_0=0,\qquad u_1=1,\qquad
      u_{n+2}(x)=\tfrac32 x u_{n+1}(x)-\tfrac12u_n(x).
```
Then $`V^n=u_n(Z)V-\tfrac12u_{n-1}(Z)`$ for $`n\ge1`$. Projecting on the left gives
```math
\begin{split}
   QV^n P&=-\tfrac12 u_n(Z)QWP,\\
   QV^n Q&=\tfrac13(u_{n+1}(Z)-u_{n-1}(Z))Q ,
 \end{split}                                                       \tag{6}
```
since $`QWQ=-ZQ`$. In particular $`QWPWQ=(I-Z^2)Q`$, so
```math
Q V^n (V^*)^n Q=p_n(Z)Q,\qquad
     p_n(x)=\frac{1-x^2}{4}u_n(x)^2
                     +\frac{(u_{n+1}(x)-u_{n-1}(x))^2}{9}.         \tag{7}
```
For any $`G`$, (2) of [`dyadic-square.md`](dyadic-square.md) shows that
```math
\|P_rG\|_{\rm av}^2
       =\tfrac12(\|G\|_{\rm av}^2-\|A W G\|_{\rm av}^2)
       =\tfrac38\|QW G\|_{\rm av}^2=\tfrac32\|QV G\|_{\rm av}^2
```
for $`r=1,2`$. Thus by the elementary spectral theorem for a bounded self-adjoint operator,
```math
\boxed{\displaystyle
         \|P_r V^{n-1}\|^2\le\frac32\max_{|x|\le1}p_n(x)
                                  \qquad(r=1,2).}                 \tag{8}
```
The output norm for the projection is the normalized norm on the cover, as in the square-frequency argument.

## 4. Uniform polynomial estimates

It suffices to take $`x\ge0`$ by parity. Let $`r,s`$ be the two roots of $`t^2-3xt/2+1/2=0`$, with $`r\ge s`$ when real. Then $`u_n=\sum_{j=0}^{n-1}r^{n-1-j}s^j`$, including repeated roots. For $`0\le x\le27/28`$ the moduli are at most $`7/8`$, giving $`|u_n|\le n(7/8)^{n-1}`$. For $`27/28\le x\le1`$ the roots are positive, $`r\ge7/8,\ s\le4/7,\ r-s\ge17/56`$. Since $`1-x=(1-r)(2r-1)/(3r)\le(1-r)/3`$, the formula $`u_n=(r^n-s^n)/(r-s)`$ gives
```math
\begin{split}
  \sqrt{1-x^2}|u_n|&\le\tfrac{56}{17}\sqrt{2/3}
                               \sqrt{1-r}\,r^n,\\
  |u_{n+1}-u_{n-1}|&\le\tfrac{56}{17}
                 \left(2(1-r)r^{n-1}+(4/7)^{n-1}\right).
 \end{split}
```
These bounds are $`O(n^{-1/2})`$ and $`O(n^{-1})`$, respectively, by maximizing $`(1-r)r^k`$. Equations (7)–(8) prove (1).

The same estimates give an asymptotic for the bound itself,
```math
\lim_{n\to\infty} n\max_{|x|\le1} p_n(x)
                            =\frac1{3\exp(1)} .                    \tag{9}
```
Indeed the second term is $`O(n^{-2})`$. For the first, outside any neighborhood of $`r=1`$ the decay is exponential up to polynomial factors. Near one write it as
```math
(1-r)\,r^{2n}\,
      \frac{(1+x)(2r-1)}{12r(r-s)^2}\,(1-(s/r)^n)^2 .
```
The fraction tends to $`2/3`$, and the last factor tends uniformly to one there. The maximum of $`n(1-r)r^{2n}`$ is at $`r=2n/(2n+1)`$ and tends to $`1/(2\exp(1))`$, proving (9). This describes the universal upper estimate. There is no assertion that the spectrum of $`Z`$ attains all these parameters.

There is also a simple all-$`n`$ bound. On a two-dimensional Euclidean space take $`P=\operatorname{diag}(1,0)`$, $`Q=I-P`$ and
```math
W_x=\begin{pmatrix}x&\sqrt{1-x^2}\\ \sqrt{1-x^2}&-x\end{pmatrix},
          \qquad V_x=\operatorname{diag}(1,-1/2) W_x.
```
Here $`Z=xI`$, so (7) gives $`p_n(x)=\operatorname{tr}(Q V_x^n (V_x^*)^n Q)`$. This is decreasing in $`n`$ by contraction. For all $`m`$,
```math
\|V_x^{m-1}\|_{\rm HS}^2-\|V_x^m\|_{\rm HS}^2=3p_m(x),
```
by applying $`\|y\|^2-\|V_x y\|^2=3\|Q V_x y\|^2`$ to the columns of $`V_x^{m-1}`$. Thus $`\sum_{n\ge1}p_n(x)\le2/3`$ and $`np_n(x)\le2/3`$. In particular (8) gives $`\|P_r V^{n-1}\|\le1/\sqrt n`$.

For any fixed $`G`$, we have the stronger estimate
```math
\|P_r V^{n-1}G\|_{\rm av}=o_G(n^{-1/2}).
```
In fact $`Q V^n`$ commutes with $`Z`$, and multiplying on the left by $`(p_n(Z)+\varepsilon I)^{-1/2}`$ gives a contraction by (7). Letting $`\varepsilon\downarrow0`$ gives $`\|Q V^n G\|_{\rm av}^2\le\langle p_n(Z)G,G\rangle`$. The summability and monotonicity above give $`np_n(x)\to0`$ for every $`x`$, so dominated convergence applies to the spectral measure of $`G`$.

## 5. Height and determinant consequences

Use the series $`\mathcal T(V^{a-1} F)=\sum_{s\ge0}\mathcal J_s(P_1V^{a-1+s}F)`$ of [`dyadic-square.md`](dyadic-square.md) §2. With (1) and $`\|\mathcal J_s\|\ll4^{-s}`$ dominated convergence with the fixed vector $`F`$ gives $`o(a^{-1/2})`$. The diagonal remainder is $`O(a^{-1})`$, giving (2). At the exceptional order eight, §3 of that note instead applies $`P_2`$ after a fixed level change. This gives $`A_D(wD/8)=o(a^{-1/2})`$ uniformly for odd $`w`$. At any other fixed order exceeding eight, equation (5) there already gives a bound $`O_b(D^{-1/2})`$.

It follows in particular that the residuals in the mixed-height formula (8) of [`dyadic-square.md`](dyadic-square.md) satisfy
```math
\delta_{n,s,k}=o_{s,k}(n^{-1/2}).
```
In its convolution argument split at $`i=n/2`$, using the geometric decay for the latter part. In the notation $`b=4g`$ of the determinant calculation there, (7) still applies for $`b=o((a^2D)^{1/5})`$. The subsequent replacements can be made in the following ranges.

* For $`b=O(a^3)`$, one may replace $`M_2`$ by $`M(D)`$, since the relative deviations of the two classes are now $`o(a^{-3/2})`$ and their sum is zero.
* For $`b=O(a^{3/2})`$, one may further replace $`4M(D)/\mathcal A_E`$ by $`\lambda\log D+C_E`$, by (2).

These are asymptotics for CM orbit determinants before dividing by the odd index.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
