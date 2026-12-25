# A rational average recovering the leading coefficient

Let $`E/\mathbb Q`$ be an elliptic curve and $`b\ge0`$ the order of vanishing of its finite Euler product at one. Put $`C_E=L^{(b)}(E,1)/b!`$ and $`c=\prod_p c_p(E)`$. Use the minimal formal subgroups $`E_j(\mathbb Q_p)`$, the kernels of reduction to the origin through depth $`j`$. Write
```math
A_d=\prod_{p^j\Vert d} E(\mathbb Q_p)/E_j(\mathbb Q_p),
 \qquad N_d=|A_d|,\qquad N_1=1 .
```
In particular $`N_{p^j}=p^j c_p(E)/L_p(E,1)`$, including at bad primes. These are the local groups in [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md) §2.

We give a finite sum of rational numbers converging exponentially to $`C_E/(4c)`$. The input is the list of local orders and $`b`$. The averaging works in any analytic rank. It uses no zero hypothesis.

## 1. The sum

Take integers $`n\ge1,\ r\ge0`$. For a tuple $`\mathbf j=(j_1,\ldots,j_n)`$ in $`\{1,\ldots,n^2\}^n`$ set
```math
U_{\mathbf j}=\prod_{i=1}^n(1+j_i/n^2).
```
Let $`d_r(m)`$ count ordered factorizations into $`r`$ positive integers, with $`d_0(m)=\mathbf1_{m=1}`$. Use $`v_+=\max(v,0)`$ and define
```math
\begin{split}
 K_{n,r}(x)&=\frac1{n^{2n}}\sum_{\mathbf j}
             \sum_{m\ge1}\frac{d_r(m)}m
                   (1-mx/U_{\mathbf j})_+^n,\qquad x>0,\\
 D_{n,r}(d)&=\tfrac12 K_{n,r}(d/2)-K_{n,r}(d).
 \end{split}                                                       \tag{1}
```
Each inner sum is finite. Only $`d<2^{n+1}`$ matter and the kernels are $`O_r((1+n)^r)`$ for $`x\ge1/2`$ by the harmonic sum bound applied to each factor. One can group the tuples by their products.

For some $`\epsilon_E>0`$,
```math
\boxed{\displaystyle
  \sum_{d\ge1}\frac d{N_d}D_{n,b}(d)
                =\frac{C_E}{4c}+O_E(e^{-\epsilon_E n}).}           \tag{2}
```
The outer difference removes a pole at one. The $`b`$ harmonic sums supply the $`b`$ powers of the reciprocal variable at zero. The use of many rational scales keeps the estimate local near zero. No rate of convergence for an Euler product on the central line enters.

## 2. Analytic input

Write $`\beta_p=p/N_p-1`$. For $`\Re s>1`$ one has
```math
\sum_{d\ge1}\frac d{N_d}d^{-s}=\zeta(s)\mathcal F(s),
           \qquad \mathcal F(s)=\prod_p(1+\beta_p p^{-s}).
```
We use the proof of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md) §4 in general order. In particular $`\mathcal F`$ is holomorphic for $`\Re s>0`$, with polynomial growth in $`1+|s|+1/\Re s`$ in $`0<\Re s\le2`$, and it is holomorphic on a disk about zero with
```math
\mathcal F(s)=\frac{C_E}{c}s^b+O_E(|s|^{b+1}).         \tag{3}
```

Here are the details of the change of rank. Outside a finite set $`S`$ containing the bad and small primes, $`\beta_p=(a_p-1)/(p+1-a_p)`$. For $`\gamma_p=(a_p-1)/(p-a_p)`$ one has $`\beta_p-\gamma_p=O(p^{-3/2})`$. As in [`incidence-character-pencil-divisor-law.md`](incidence-character-pencil-divisor-law.md) §2 the series with product $`G(s)=\prod_{p\notin S}(1+\gamma_p p^{-s})`$ has partial sums of its Dirichlet coefficients bounded by a power of $`1+\log x`$. This follows by convolving $`a_m/m`$ with the coefficients left after removing $`L^S(E,1+s)`$. For the former a bound $`O_E((1+\log x)^2)`$ suffices. Indeed the modular form satisfies $`|f(u+i/x)|\ll_E x`$ by weight two and cuspidality. Integrate against $`\sum_{1\le m\le x}e^{2\pi m/x}e^{-2\pi i m u}`$ over one period. This kernel has $`L^1`$ norm $`O(1+\log x)`$ by partial summation of geometric progressions. We get $`\sum_{m\le x}a_m\ll_E x(1+\log x)`$ and the required bound by another partial summation. Removal of the finitely many factors in $`S`$ only convolves with a fixed Dirichlet polynomial. The coefficients left after removing the $`L`$-function have absolute sums through $`x`$ bounded by $`\prod_{p\le x}(1+O_E(1/p))`$ by the good-prime expansion. Enlarging $`S`$ to ensure $`|\gamma_p|<1/4`$, the quotient of the two products outside $`S`$ continues by normal convergence slightly left of zero. This gives the right-half-plane growth by partial summation.

For the disk about zero use the symmetric-square cancellation of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md) §4. For clarity, with $`u=p^{-s}`$, $`P_p(u)=1-(a_p/p)u+p^{-1}u^2`$ and $`L_{2,p}`$ the normalized symmetric-square factor, one has
```math
(1+\beta_p u)P_p(u)
       \frac{L_{2,p}(1+2s)}{L_{2,p}(1+s)}
                 =1+O(p^{-3/2+6\eta})
                    \qquad (|\Re s|\le\eta,\ 0<\eta<1/12).
```
Indeed the terms of size $`1/p`$ in the first product are
$`(a_p^2/p^2-1/p)(u-u^2)`$, and the ratio cancels them. Quadratic remainders in the ratio cost $`O(p^{-2+4\eta})`$. Each corrected factor is exactly one at zero. Thus for the good part only $`L^S(E,1+s)`$ and the quotient $`L_2^S(1+s)/L_2^S(1+2s)`$ remain outside a normally convergent product of value one. The Rankin–Selberg pole gives a finite nonzero $`L_2^S(1)`$. The omitted factors of $`\mathcal F`$ have value $`L_p(E,1)/c_p(E)`$ at zero. This proves (3) for any $`b`$.

Consequently the function
```math
A(s)=(2^{s-1}-1)\zeta(s)\mathcal F(s)\zeta(1+s)^b
```
is holomorphic on the right half-plane and near zero, with the same type of polynomial bound. At one the pole is removable. Since $`\zeta(0)=-1/2`$ and $`s\zeta(1+s)\to1`$,
```math
A(0)=\frac{C_E}{4c}.                         \tag{4}
```

## 3. A contour near zero

Put
```math
J_n(s)=\frac1{n^2}\sum_{j=1}^{n^2}(1+j/n^2)^s,\qquad
    B_n(s)=\frac{n!}{s(s+1)\cdots(s+n)} .
```
For $`\Re s>0`$ these are the one-step moment and the Mellin transform of $`(1-x)_+^n`$, respectively. On the vertical line of real part two, Mellin inversion, averaging the products of scales and absolute convergence give the sum in (2) as
```math
\frac{1}{2\pi i}\int_{(2)}
                      A(s)J_n(s)^n B_n(s)\,ds .                    \tag{5}
```
We can take $`n`$ larger than any of the fixed exponents in the growth estimates. Move the line to $`\Re s=1/n`$ by the fixed-$`n`$ decay of $`B_n`$. Choose $`0<\eta<1/4`$ so the closed square $`|\Re s|,|\Im s|\le2\eta`$ lies in the disk of holomorphy of $`A`$. For large $`n`$, replace the segment with $`|\Im s|\le\eta`$ by the other three sides of the rectangle extending left to real part $`-\eta`$. The pole crossed is the simple pole of $`B_n`$ at zero with residue one. The contribution is (4), since $`J_n(0)=1`$.

We bound the remaining pieces.

1. On the three new sides, $`|J_n(s)|\le1-\delta`$ for some $`\delta>0`$. In fact the limiting integral $`J(s)=\int_1^2 u^s\,du`$ has modulus strictly below one on the compact parts with nonpositive real part. At purely imaginary nonzero $`s`$ this follows from strictness in the triangle inequality. The positive extensions have length $`1/n`$, and Riemann sums converge uniformly there. On these sides $`|B_n(s)|\ll_\eta n^{2\eta}`$ by bounding the product of $`j/(j-\eta)`$.
2. On $`s=1/n+iv,\ \eta\le |v|\le n`$, the Riemann sum error is $`O((1+|v|)/n^2)`$ by differentiation on $`[1,2]`$. The identity $`J(s)=(2^{1+s}-1)/(1+s)`$ and compactness give another uniform gap from one. Here $`|B_n(s)|\le1/|s|`$, and all other factors cost at most a power of $`n`$.
3. On the rest of that vertical line, $`|J_n(s)|^n\le2`$ and $`|B_n(s)|\le n! |v|^{-n-1}`$. For some fixed $`a`$ the integral is bounded by a constant times
```math
n^a n!\int_n^\infty v^{a-n-1}\,dv
                       = O_a(n^{2a+1}e^{-n})
```
by Stirling's formula.

These bounds prove (2). In particular the part of the shifted contour away from zero only uses growth on the open right half-plane.

## 4. Checks and scope

The companion [`rational-torsor-scale.py`](../checks/rational-torsor-scale.py) compares direct and grouped scale averages, the coefficient convolution and the cancellation of the pole at one in an elementary model. It includes an exact test where the source series is $`\zeta(s)(1-2^{-s})^r`$. In this model the limit for (2) is $`(\log2)^r/4`$. A separate use of the same weights with actual rational points and finite torsor groups appears in [`rational-torsor-mean.md`](rational-torsor-mean.md).

For an elliptic curve, (2) is a recovery of the analytic side from local orders. It gives no comparison with the regulator and the order of the Tate–Shafarevich group by itself.
