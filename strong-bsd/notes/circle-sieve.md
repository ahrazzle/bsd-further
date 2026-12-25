# A weighted slope sieve and the two collective transitions

Use the two sums of [`circle.md`](circle.md) and the angular version of [`circle-real.md`](circle-real.md). The real long test in this note is always one on the real slope space. Write
```math
A=2\Omega_E c/C_E,\qquad C=2d^2/R .
```
We work in rank two, with the same hypotheses and fixed convolution filter as in those calculations. Two different prime tests which agree on every rational point produce different transitions on the long sum. A weighted average of their products detects the abscissas of rational points at heights just below the scale of the two short sums. The proof gives absolute errors over the whole height range. It also gives a mixed sum with limit $`AC`$. The equality $`C=\#\mathrm{Ш}(E)A`$ is still open.

## 1. A centered local test with one surviving coefficient

Use odd good primes $`p`$, $`a_p=p+1-\#E(\mathbb F_p)`$, and write
```math
G_p(z)=1-(1-p^{-1})a_p z/p-p^{-2}z^2 .
```
This is the scalar numerator in the first companion. Write $`G_p(z;F)`$ for the numerator with a local slope test $`F`$ as in the angular companion. Let $`N_p`$ consist of the slope classes modulo $`p`$ having no point above them. Its mass under projective Haar probability $`\eta_p`$ is
```math
m_p=\frac{p+1+a_p-b_p}{2(p+1)},\qquad
 b_p=\#\{\text{branch directions modulo }p\}.
```
This follows by counting fibers, and $`m_p=1/2+O(p^{-1/2})`$. Use $`\mathcal P`$ for the odd good primes with $`m_p>0`$. The complement is finite. For $`p\in\mathcal P`$ set
```math
F_p=1-\mathbf1_{N_p}/m_p,\qquad S_p=1-2\mathbf1_{N_p}.
```
Thus $`F_p`$ has projective Haar mean zero. Both tests are one on every abscissa of a rational point. We have the exact formulas
```math
\begin{aligned}
 G_p(z;\mathbf1_{N_p})&=m_p(1-z)(1+p^{-2}z),\\
 G_p(z;F_p)&=zG_p(1),\\
 S_p&=1-2m_p+2m_pF_p .
 \end{aligned}                                                     \tag{1}
```
Indeed on these nonsplit directions the determinant of the pencil is a nonsquare unit by (3) of the angular companion. On the shell of depth $`k\ge1`$ the normalized complete quadratic sum for each primitive pair has value $`p^{-2k}(-1)^k`$. Diagonalize with unit pivots and use the ordinary quadratic Gauss sum, whose fourth root-of-unity factor raised to the fourth power is one. Equivalently in the binary chart the remaining binary form is anisotropic modulo $`p`$, so its valuation on a nonzero pair is twice the common valuation. Thus $`B_{p,k}(\mathbf1_{N_p})=(1-p^{-2})(-1)^k m_p`$. The degree-zero mass is $`m_p`$. Multiplying the generating series by $`1-z^2`$ gives (1). In particular $`F_p`$ selects precisely odd positive depths and gives the same positive coefficient $`G_p(1)`$ at each.

## 2. Many primes up to a linear cutoff

Let $`f`$ be the fixed probability density in §1 of the first companion with transform $`M`$, mean $`\mu`$ and variance $`\sigma^2>0`$. For primes in a subset $`S\subset\mathcal P\cap[1,K n]`$, $`K`$ fixed, take any $`0\le\lambda_p\le1`$ and test the long sum by
```math
T_\lambda=\prod_{p\in S}(1-\lambda_p+\lambda_p F_p).
```
Define
```math
R_p(u)=e^uG_p(1)/G_p(e^u),\quad
 r_p=(\log R_p)'(0)=\frac{1+p^{-2}}{G_p(1)},\quad
 t_p=(\log R_p)''(0).
```
Thus $`r_p=1+O(p^{-1/2})`$, $`t_p=O(p^{-1/2})`$. Put
```math
\begin{split}
 L_n&=2\mu n-\sum_{p\in S}\lambda_p r_p\log p,\\
 V_n&=2\sigma^2n+\sum_{p\in S}
        \big(\lambda_p t_p+\lambda_p(1-\lambda_p)r_p^2\big)(\log p)^2 .
 \end{split}
```
The variance parameter satisfies $`n\ll V_n\ll n\log n`$ for sufficiently large $`n`$. With $`\Phi_{\rm G}`$ the standard normal distribution function,
```math
\boxed{\displaystyle
   \frac{\mathcal A_{n,S}(T_\lambda)}{A}
       =\Phi_{\rm G}\left(\frac{L_n}{\sqrt{V_n}}\right)
                               +O_{E,K}\left(\frac{\log n}{\sqrt n}\right).} \tag{2}
```
This holds without a hypothesis about zeros outside the bounded contour in the first companion.

**Proof.** The norms of the individual tests are bounded independently of the prime. The product costs at most $`\exp(O_K(n/\log n))`$, so the exponentially small error in real Poisson summation remains exponentially small. By (1) the multiplier of the original scalar Dirichlet series $`D(s)`$ is
```math
\prod_{p\in S}\big(1-\lambda_p+\lambda_p R_p(-s\log p)\big).
                                                                    \tag{3}
```
For $`|z|\le1`$ the scalar denominator $`G_p(z)`$ is bounded away from zero uniformly for good odd $`p`$, since $`2(1-p^{-1})/\sqrt p+p^{-2}<1`$. Thus the multiplier for $`\Re s\ge0`$ costs $`\exp(O(\sum_{p\le Kn}p^{-1/2}))=\exp(O_K(\sqrt n))`$. As in §5 of the angular companion move the bounded segment of inversion to $`\Re s=1/n`$. The horizontal segments and original tails remain exponentially small.

Write $`s=1/n+i v`$. For $`|v|\le13/16`$, $`|M(s)|^{2n}\ll e^{-c n v^2}`$ by the tilted characteristic function bound. Outside $`|v|\le c_0/\log n`$, with $`c_0>0`$ a sufficiently small constant, this absorbs the preceding multiplier bound. Inside this interval,
```math
\log\left(M(s)^{2n}\prod_{p\in S}
                      (1-\lambda_p+\lambda_p R_p(-s\log p))\right)
        =L_n s+V_ns^2/2+O_K(V_n\log n\,|s|^3).                    \tag{4}
```
Here the branches have value zero at the origin. To see the uniform error, the third logarithmic derivative of $`1-\lambda+\lambda R_p(u)`$ on a fixed small disk about zero is $`O(\lambda(1-\lambda)+p^{-1/2})`$. For $`R_p=e^u`$ the bound follows by differentiating. The difference is $`O(p^{-1/2})`$ with the first three derivatives by the explicit rational expression for $`R_p`$. The finitely many small primes are covered by shrinking the disk. Now
$`\sum_{p\le Kn}p^{-1/2}(\log p)^2=O_K(\sqrt n\log n)`$
by the prime number bound and partial summation. This also proves the claimed bounds on $`V_n`$.

Choose $`c_0`$ so small that the real part in (4) is bounded above by $`O_K(1)-c V_n v^2`$. The bounded part of $`P(s)D(s)=-c_E/(C_Es)+O_E(1)`$, where here $`c_E=\prod_p c_p(E)`$, costs $`O_E(V_n^{-1/2})`$. On replacing the exponent in the pole integral by its quadratic truncation, the error is bounded by a constant times
```math
\int_{\mathbb R} V_n\log n\,|1/n+iv|^2e^{-c V_n v^2}\,dv
                              \ll_K \frac{\log n}{\sqrt n}.
```
Extending the Gaussian integral to the whole line costs exponentially little in $`n/(\log n)^2`$. Inverting $`\exp(L_ns+V_ns^2/2)/s`$ gives the probability that a normal variable with those parameters is positive. This proves (2) with the minus sign in the definition of $`\mathcal A`$.

**Two different transitions.** In the following statements use all primes in $`\mathcal P`$ up to $`X\asymp n`$ and put $`\vartheta(X)=\sum_{p\in\mathcal P,\ p\le X}\log p`$.

* For $`\prod F_p`$ use $`\lambda_p=1`$. The exact center is $`\sum r_p\log p=2\mu n`$, in the sense of the transition in (2), and the width is asymptotic to $`\sigma\sqrt{2n}`$. The center differs from $`\vartheta(X)=2\mu n`$ by $`O(\sqrt n)`$ in the prime sum. For a limit at any specified multiple of the width one should keep $`r_p`$.
* For the indicator that every prime admits a point above its slope use $`\lambda_p=m_p`$. The center is $`\vartheta(X)=4\mu n+O(\sqrt n)`$. In fact $`L_n=2\mu n-\vartheta(X)/2+O(\sqrt n)`$, and $`V_n\sim \tfrac14 X\log X`$. The $`O(\sqrt n)`$ shift is negligible on this larger scale.

These estimates use $`\sum_{p\le X}p^{-1/2}\log p=O(\sqrt X)`$ and $`\sum_{p\le X}\log^2p\sim X\log X`$. Taking the first $`X`$ at which the corresponding increasing weighted sum reaches $`2\mu n`$ gives limiting mass $`A/2`$ in either case, since a single jump is $`O(\log n)`$. In particular when $`X/n`$ is fixed strictly between $`2\mu`$ and $`4\mu`$, the centered test gives limit zero and the simultaneous split-or-branch test gives limit $`A`$. Every rational point passes both tests with value one.

## 3. A sieve for the full height range of the short sums

For a rational slope $`v=[a:b]`$ in primitive integer coordinates, write $`H_v=\max(|a|,|b|)`$. Use the integral binary quartic
```math
\Delta(a,b)=b^2(a_1a+a_3 b)^2+
                 4b(a^3+a_2a^2b+a_4ab^2+a_6b^3).
```
Its nonnegative square values give exactly the slopes of rational points, including the branch at infinity. For $`d\ge1`$ put
```math
S_d(v)=\prod_{\substack{p\in\mathcal P\\v_p(d)\ {\rm odd}}}
                  S_p(v),\qquad
       \mathcal J_Y(v)=\frac1Y\sum_{d\le Y} S_d(v)
```
for an integer $`Y`$. These are weighted combinations of the centered tests by (1). If $`\Delta`$ is a square, all the terms are one. Suppose instead that $`\Delta>0`$ is nonsquare. Uniformly for $`\log H_v,\log Y=O(n)`$ one has
```math
\max_{Z\le Y}\left|\sum_{d\le Z}S_d(v)\right|
          \ll_E \sqrt{\Delta}\,
                     \exp\!\left(O\left(\frac{n\log\log n}{\log n}\right)\right).
                                                                    \tag{5}
```
Indeed for odd primes away from $`2N_E\Delta`$ and the fixed excluded set the sign is exactly $`(\Delta/p)`$. On integers coprime to $`2N_E\Delta`$ and the excluded primes it agrees with the corresponding nonprincipal quadratic Dirichlet character, of modulus $`O_E(\Delta)`$. Extend this character by zero off those integers. Separate from $`d`$ the part supported on the excluded primes and the prime factors of $`2N_E\Delta`$. On that part $`S_d=1`$, as a prime dividing $`\Delta`$ is a branch direction if it is used. The character sums on the remaining variable satisfy the Pólya–Vinogradov bound $`O_E(\sqrt\Delta\log(2\Delta))`$, or its primitive version followed by inclusion-exclusion at missing Euler factors. There are $`O(n/\log n)`$ primes allowed in the separated part, since their product is $`\exp(O(n))`$. Their exponent sum is $`O(n)`$, so the number of possible parts is at most $`\binom{O(n)+k}{k}`$ for $`k=O(n/\log n)`$. This proves (5).

Consequently, among all slopes with $`H_v\le H`$ and $`\Delta\ge0`$, the total absolute error of $`\mathcal J_Y`$ as a square detector is at most
```math
O_E\left(\frac{H^4}{Y}
                 \exp\!\left(O\left(\frac{n\log\log n}{\log n}\right)\right)
                    \right).                                      \tag{6}
```
This bound sums an absolute error at each slope. It uses no hypothesis about quadratic character zeros.

For precise comparable scales take
```math
\eta=(\log n)^{-1/3},\quad Y=\lfloor e^{(\mu-\eta)n}\rfloor,\quad
    \mathcal I_n=[(\mu-\eta)n,(\mu+\eta)n],\quad
    B_m=\sqrt m\,e^{-2\eta n}.
```
Restrict both $`\log m,\log l`$ in the short sum to $`\mathcal I_n`$. Replace $`\sqrt m,\sqrt l`$ in the two theta sums by $`B_m,B_l`$, still using the original moduli. These smaller radii preserve the exact vanishing test. This shift is $`o(n)`$ in logarithmic height. The short limit remains $`C`$. In fact in (8) of the first companion the test becomes $`\Phi_n(2v+2h(P)+4\eta n)`$ in its integration variable $`v`$. Its variation remains $`O(n^{-1/2})`$. The density main term is unchanged since the support of $`\Phi_n`$ lies above $`n/32`$, the shift is $`o(n)`$, and the ray kernel has rapidly decreasing tail. The same error $`O(n^{-1/6})`$ follows from the lattice estimate there. Removing the two tails outside $`\mathcal I_n`$ costs $`O(n^C e^{-c_0\eta^2 n})`$ for a fixed exponent, by the exponential moment bound for sums of bounded independent variables. To pass this estimate to the harmonic sums use the variation estimate of the companion, which allows jumps at the two endpoints. Equivalently the same Chernoff bound holds for the density up to a constant by convolving the first $`n-1`$ variables with the bounded final density.

Here is the real weight on each slope. Use $`b>0`$ for finite slopes. For each distinct real ordinate $`y`$ over $`a/b`$, including irrational ordinates, set
```math
h_4(a,b,y)=\log\|(b^2,ab,b^2y,a^2)\|.
```
At infinity use the single value $`h_4=0`$. With $`K`$ the ray kernel in §2 of the first companion, define
```math
W_m(v)=2\sum_y K(\log B_m-h_4(a,b,y)).
```
This is bounded uniformly and supported on real soluble slopes. At a square value, $`b^2y=(-b(a_1a+a_3b)\pm\sqrt\Delta)/2`$ is integral, and $`\gcd(a^2,b^2)=1`$ ensures primitivity. Therefore the exact modified short sum at $`m`$ is $`\sum_v W_m(v)\mathbf1_{\Delta(v)\ {\rm square}}`$. We only sum over the real soluble slopes in the support from now on.

Since $`K`$ vanishes sufficiently far to the left,
```math
4\log H_v\le 2\log B_m+O_E(1)\le(\mu-3\eta)n+O_E(1).             \tag{7}
```
It follows from (6) that replacing the indicator by $`\mathcal J_Y`$ costs $`O(e^{-c_1\eta n})`$ in the individual short sum. The total weighted absolute mass of the true points on each such $`m`$ is $`O_E(n)`$, by the point lattice. This also bounds the mass after replacing the indicator by $`\mathcal J_Y`$, by (6).

Write $`\mathcal H_n(V_{m,l})`$ for
```math
2\sum_{\substack{m\ {\rm odd},\ (m,l)=1\\
                    \log m,\log l\in\mathcal I_n}}
       \frac{\Phi_n(\log m)\Phi_n(\log l)}{ml}\,V_{m,l}.
```
The total weight is bounded, by a Riemann sum or the estimates for $`\Phi_n`$ in the companion. We have proved
```math
\mathcal H_n\left(\sum_{v,w}W_m(v)W_l(w)
                              \mathcal J_Y(v)\mathcal J_Y(w)\right)
                             = C+O_E(n^{-1/6}).                    \tag{8}
```
Here two independent sieve variables have been used. Their product never exceeds $`Y^2`$, whose logarithm is at most $`(2\mu-2\eta)n`$.

For comparison, on the long side test the same slope by $`S_dS_e`$ for any $`d,e\le Y`$. Only primes dividing $`de`$ occur. This test has norm one and is identically one on the local elliptic support. Its long sum is $`A+O(e^{-c_2\eta^2 n})`$, uniformly. Indeed in the proof of (8) of the angular companion choose the leftward shift $`\delta=c_3\eta`$ with small fixed $`c_3>0`$. The cost $`O(|S|)=O(n/\log n)`$ in that exponent is $`o(\eta^2n)`$. The norm of the scalar pole on the moved segment costs at most $`O(1/\eta)`$. In this comparison the two short factors use different slopes and the long test uses one common slope. Neither the independence of the two prime tests nor the pointwise detection of squares proves equality of the two total masses.

## 4. A mixed evaluation using the actual long frequencies

One cannot just multiply the uniform long error above by the number of slope pairs. The following correction keeps the partial sums of the sieve available even after coupling the two tests to the long frequencies.

For any integer $`L\ge1`$, write $`R(L)=\prod_{p\mid L,\ p\in\mathcal P}p`$, and $`F_L=\prod_{p\mid R(L)}F_p`$. Define finitely many rational coefficients $`b_L(r)`$ by the Dirichlet polynomial
```math
\sum_r b_L(r)r^{-s}
   =\prod_{p^h\parallel L}
     \begin{cases}
      z^{h-1}G_p(z)/G_p(1),&p\in\mathcal P,\\
      z^h,&p\notin\mathcal P,\end{cases}
                    \qquad z=p^{-s}\text{ in each factor}.          \tag{9}
```
Use the long arcs with conditional angular averaging in §4 of the angular companion and the test $`F_L`$, denoting their sum at $`q`$ by $`A(q;F_L)`$. Define
```math
\mathcal B_n(L)=-\sum_{q\ge2}\sum_r b_L(r)
                  \Psi_{2n}(\log(qr))\,A(q;F_L).
```
On the complete coefficients this correction implements an exact shift. Indeed (1) and (9) give
```math
\left(\sum_r b_L(r) r^{-s}\right)
                 D(s)\prod_{p\mid R(L)}
                    \frac{p^{-s}G_p(1)}{G_p(p^{-s})}
                         =L^{-s}D(s) .                            \tag{10}
```
This holds term by term upon multiplication of absolutely convergent Dirichlet series. The real factor is $`2\Omega_E`$ as in the angular note.

Let $`B_q`$ be the unweighted complete coefficient, including $`B_1=1`$, and set
```math
Z_n(t)=-2\Omega_E\sum_{q\ge1} B_q\Psi_{2n}(\log q+t).
```
For $`1\le L\le Y^2`$ the long-arc estimate gives
```math
\mathcal B_n(L)=Z_n(\log L)
                +O_E\big(\exp(O(n/\log n))\,R(L)^{-2}\big).        \tag{11}
```
In fact $`\sum|b_L(r)|`$ and $`\|F_L\|_\infty`$ are bounded by constants to the power $`\omega(L)`$. If $`R(L)\nmid q`$, a centered test at a missing prime is averaged with projective Haar measure, giving exactly zero on both the arcs and the complete coefficient. Sum the $`O(q^{-2})`$ error of real Poisson summation over multiples of $`R(L)`$. The omitted $`q=1`$ term of the shifted convolution only needs to be charged when $`R(L)=1`$. This proves (11).

For $`0\le t\le2\log Y`$, the bounded contour proof gives
```math
|Z_n(t)-A|+|Z_n'(t)|+|Z_n''(t)|\ll_E e^{-c_4\eta^2 n}.          \tag{12}
```
Indeed the extra factor is $`e^{-st}`$, with additional powers of $`-s`$ on differentiation. The pole disappears for either derivative. On the left line $`\Re s=-c_3\eta`$, the factor costs at most $`\exp(2c_3\eta(\mu-\eta)n)`$, absorbed as in §3. The horizontal integrals and tails retain exponential decay. No assertion of absolute truncation of the signed complete coefficients near their mean scale is needed.

Use the mixed kernel
```math
\mathcal K_n(v,w)=\frac1{Y^2}
                     \sum_{d,e\le Y} S_d(v)S_e(w)\mathcal B_n(de).
```
Then
```math
\boxed{\displaystyle
   \mathcal H_n\left(\sum_{v,w} W_m(v)W_l(w)\mathcal K_n(v,w)\right)
                     =AC+O_E(n^{-1/6}).}                           \tag{13}
```

First, (11) costs exponentially little in the aggregate. For each fixed $`\delta>0`$,
```math
\sum_{d,e\le Y}R(de)^{-2}\ll_{\delta,E}Y^{2\delta},
```
since the series with an additional weight $`(de)^{-\delta}`$ converges by its Euler factors $`1+p^{-2}((1-p^{-\delta})^{-2}-1)`$ outside the fixed excluded set. The total number of slope pairs per $`m,l`$ is $`O_E(\exp((\mu-3\eta)n))`$ by (7) and the weights are bounded. Division by $`Y^2`$ therefore suffices, for example with $`\delta=1/4`$.

Second, for each $`v`$ let $`T(v)`$ be the maximum of the absolute partial sums in (5), using $`T(v)=Y`$ for a square. The same argument as (6) gives
$`\sum_v |W_m(v)|T(v)/Y=O_E(n)`$ uniformly. Twice applying partial summation gives
```math
\left|\sum_{d,e\le Y} S_d(v)S_e(w)
                         (Z_n(\log(de))-A)\right|
 \ll_E T(v)T(w)(1+\log Y)^2 e^{-c_4\eta^2 n}.
```
Indeed the first derivatives in the two real summation variables contribute $`1/d,1/e`$, and the mixed derivative contributes $`1/(de)`$, by (12). Thus this error is still exponentially small in $`\eta^2 n`$ after normalization and summing all slopes. What remains is $`A`$ times (8), proving (13).

The finite check [`circle-sieve.py`](../checks/circle-sieve.py) uses the conductor-389 model. It verifies the nonsplit coefficients directly for depths through three at 3 and 5, and through two at 7 and 11. It checks (10) for thirteen odd shifts on odd coefficients through 1000 prime to 389, and the local sign decomposition for the real primitive finite slopes of height at most six and all $`d\le500`$. The prime 3, where $`m_3=0`$, is deliberately handled as an excluded prime.

The two constants still enter (13) separately. Identity (10) moves one frequency by a factor determined by the two sieve variables. It does not identify the complete coefficient at the remaining frequency with a short count. An independent evaluation of (13) giving $`C^2/\#\mathrm{Ш}(E)`$, for example, would supply the missing comparison.
