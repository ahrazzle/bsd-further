# Exponential growth of the total variation of the angular sums

Use the notation and hypotheses of [the angular calculation](circle-real.md), with the exact polynomial prescription that starts with $`1-2s`$ and cancels all noncentral denominator zeros in the indicated rectangle with multiplicities. No supplementary factor vanishing at $`1/2`$ is used. Let $`\mathcal A_n`$ be the long signed angular functional on real and finite slopes. All finite primes can be taken simultaneously using conditional averages on the digits supplied by a primitive frequency and projective Haar probability on all unused coordinates.

Write $`M`$ for the moment generating function of the convolution density in [the first calculation](circle.md), and put
```math
M_*=M(1/2),\qquad u_*=2(\log M)'(1/2),\qquad
                       V_*=(\log M)''(1/2)>0 .
```
Then
```math
\boxed{\displaystyle
  M_*^{2n}n^{-3/4}\ll_E\|\mathcal A_n\|_{\rm TV}
                         \ll_E M_*^{2n}n^{-1/4}.}                 \tag{1}
```
Here the norm is the total mass of the variation measure. There are even two events disjoint from the abscissas of **all** rational points, one of each sign, whose absolute angular masses are asymptotic to the same explicit positive constant times $`M_*^{2n}n^{-3/4}`$. The unweighted mass of $`\mathcal A_n`$ stays bounded.

## 1. The joint second moment

Let $`\eta=\bigotimes_p\eta_p`$ and $`b_q`$ be the full finite density of [the order coefficient calculation](circle-density.md). By the real Poisson estimate the measure differs by exponentially little in total variation from
```math
\kappa_\infty\otimes W_n\eta,\qquad
    W_n=-2\Omega_E\sum_{q\ge1}\Psi_{2n}(\log q)b_q .
```
The $`q=1`$ weight is zero. This approximation holds simultaneously on the whole product by the same per-frequency error and conditional averaging.

Use
```math
D_0(s)=\frac{\zeta(2s)}{\zeta(1+2s)L(E,1+s)},\qquad
 L_p^*(s)=(1-p^{-1-2s})L_p(E,1+s)^{-1},\qquad
                 B(s)=P(s)D_0(s).
```
At $`s=1/2`$ take the removable value of $`B`$, which is nonzero by the polynomial prescription. Write $`G_p(z;\theta)`$ for the density of the original local angular numerator. Then
```math
\begin{split}
  \sum_{q,r\ge1} q^{-s}r^{-t}\int b_q b_r\,d\eta
    &= D_0(s)D_0(t)\zeta(s+t)H_2(s,t),\\
 H_2(s,t)&=\prod_p
   \frac{(1-p^{-s-t})\int G_p(p^{-s};\theta)
                     G_p(p^{-t};\theta)\,d\eta_p}
                  {L_p^*(s)L_p^*(t)} .                            \tag{2}
 \end{split}
```
The first identity holds in absolute convergence on $`\Re s,\Re t>1/2`$. Indeed at good primes the terms of total degree one use the means $`O(p^{-1/2})`$, and higher degrees use $`\|b_{p,j}\|_2\ll_E\sqrt{j+1}`$ by §3 of the order coefficient calculation. The same bound at the fixed exceptional primes suffices there.

The product for $`H_2`$ is normally convergent and bounded on $`\Re s,\Re t\ge1/2-1/32`$. To check this at good odd primes set $`z=p^{-s},\ w=p^{-t}`$, and write $`r_p`$ for the number of branch classes. The numerator integral by (5) of that calculation is
```math
G_p^{\rm sc}(z)G_p^{\rm sc}(w)
 +(1-p^{-2})^2
 \left[\left(1-\frac{r_p}{p+1}-\frac{a_p^2}{(p+1)^2}\right)zw
       +\frac{r_p(p-1)}{p+1}\frac{(zw)^2}{1-zw}\right].
```
The factor $`1-zw`$ removes the degree-two cross term up to summable errors. Using the explicit scalar numerator and Hasse gives $`1+O(p^{-2+4/32})`$ for the ratio. The exceptional factors use $`L^2`$ convergence at $`|z|,|w|<1`$. We have $`H_2(1/2,1/2)>0`$. Indeed at the real argument $`z=p^{-1/2}`$, $`G_p(z;\theta)=(1-z^2)((1-p^{-2})Z_{p,\theta}(z)+p^{-2})>0`$ almost everywhere by the index formula.

We claim the exact asymptotic
```math
\boxed{\displaystyle
 \int W_n^2\,d\eta
     \sim (2\Omega_E)^2 B(1/2)^2 H_2(1/2,1/2)\,
                      \frac{M_*^{4n}}{\sqrt{8\pi V_*n}}.}         \tag{3}
```
In bilateral inversion of the two weights use the common line $`\Re s=\Re t=1/2+1/n`$. By (2) the integrand apart from $`(2\Omega_E)^2`$ and the inverse factors is
```math
M(s)^{2n}M(t)^{2n}\zeta(s+t)B(s)B(t)H_2(s,t).
```
Away from a small fixed neighborhood of the saddle $`s=t=1/2`$ the integral is exponentially small relative to $`M_*^{4n}`$. Indeed the tilted characteristic function has modulus strictly below one off zero, uniformly outside that neighborhood on bounded imaginary intervals, and decays as the reciprocal of the imaginary part. The Euler factors on the chosen lines cost at most fixed powers of $`n`$ by absolute convergence and Hasse, and the polynomial factors are fixed.

Near the saddle replace $`\zeta(s+t)`$ by $`1/(s+t-1)`$ and the other holomorphic multiplier $`B(s)B(t)H_2(s,t)`$ by its value at the saddle. The error is $`O(M_*^{4n}n^{-1}\log(2n))`$. Indeed for $`v=\Im s,\ w=\Im t`$ the two powers together cost $`O(M_*^{4n}e^{-c n(v^2+w^2)})`$. The bounded zeta remainder costs a Gaussian area $`O(1/n)`$. The error for the other multiplier has additional factor
```math
O\left(\frac{n^{-1}+|v|+|w|}
                                      {n^{-1}+|v+w|}\right).
```
Integrating first in $`v-w`$, then in $`v+w`$, gives the stated logarithmic loss.

Extend the principal integral back to the two whole lines and use
$`1/(s+t-1)=\int_0^\infty e^{-(s+t-1)x}dx`$. Its value is
```math
\int_0^\infty e^x\Phi_{2n}(x)^2\,dx
     =M_*^{4n}\int_\mathbb R \Phi_{*,2n}(x)^2\,dx ,
```
where the latter convolution power uses the probability density $`e^{x/2}f(x)/M_*`$. Plancherel and the Taylor expansion of its characteristic function at zero give $`1/\sqrt{8\pi V_*n}`$ asymptotically for the last integral. This proves (3) and the upper bound of (1) by Cauchy–Schwarz.

## 2. A block of independent binary tests

At each sufficiently large good odd prime let $`N_p`$ be the union of projective classes modulo $`p`$ without a point above them, and put
```math
m_p=\eta_p(N_p)=1/2+O(p^{-1/2}),\quad
 F_p=1-\mathbf1_{N_p}/m_p,\quad
 d_p^2=\int F_p^2\,d\eta_p=(1-m_p)/m_p,\qquad X_p=F_p/d_p .
```
The variables $`X_p`$ are independent, centered, have variance one and are uniformly bounded. Take the block
```math
{\cal P}_n=\{p: u_* n\le\log p\le u_* n+\sqrt n\}.
```
These primes are all good and odd for large $`n`$. Conditional expectation of $`W_n`$ on the binary coordinates of this block has the orthonormal expansion
```math
\mathbb E_\eta[W_n\mid (X_p)_{p\in{\cal P}_n}]
   =\sum_{J\subset{\cal P}_n} a_J\prod_{p\in J} X_p,\qquad
 a_J=\int W_n\prod_{p\in J}X_p\,d\eta .
```
By (1) of [the sieve calculation](circle-sieve.md) the multiplier of the scalar series $`D(s)=\sum_q q^{-s}\int b_q\,d\eta`$ at a prime in $`J`$ is
```math
p^{-s}\frac{G_p^{\rm sc}(1)}
                              {d_p G_p^{\rm sc}(p^{-s})}.
```
The fraction is $`1+O(p^{-1/2})`$ on $`\Re s\ge1/2`$. The empty coefficient stays bounded.

Set $`\sigma=9/16`$. For $`|J|=j\ge2`$, absolute inversion on this line gives
```math
|a_J|\ll_E C^j M(\sigma)^{2n}\prod_{p\in J}p^{-\sigma}
```
with a fixed $`C`$. Integration of the tilted characteristic function against the fixed polynomial costs a bounded factor. Orthogonality then bounds the squared norm of all these terms by
```math
\ll_E M(\sigma)^{4n}
       \left(\sum_{p\in{\cal P}_n}p^{-2\sigma}\right)^2
        \ll_E M(\sigma)^{4n} e^{-u_* n/4}.
```
Here $`\sum_{p\ge e^{u_* n}}p^{-2\sigma}\ll e^{-u_* n/8}`$ even with the sum over all integers. This squared norm is exponentially smaller than $`M_*^{4n}`$. Indeed the explicit $`M`$ gives $`u_*=2(1/32+5-32/(e^{6.4}-1))>9`$ and
$`M(9/16)/M_*<(16/11)e^{1/512}`$, whence $`2\log(M(9/16)/M_*)<u_*/8`$.

For the terms with $`J=\{p\}`$ write $`a_{\{p\}}=a_{p,n}`$ and $`x_p=(\log p-u_* n)/\sqrt n`$. Uniformly in this block,
```math
a_{p,n}=\frac{C_* M_*^{2n}}{\sqrt{4\pi V_* n}\sqrt p}
              \left(e^{-x_p^2/(4V_*)}+O_E(n^{-1/2})\right),
 \qquad C_*=-2\Omega_E(PD)(1/2)\ne0 .                             \tag{4}
```
To check the constant, the extra scalar product in $`D/D_0`$ has positive real local factors at the saddle, by the same local positivity used in §1. For (4) move the bounded segment of inversion from $`9/16`$ to $`1/2`$. The horizontal segments and old tails save exponentially by §4 of the first calculation. On the new segment put $`s=1/2+i t`$ and use
```math
\log(M(1/2+i t)/M_*)= i u_*t/2-V_*t^2/2+O(|t|^3)
```
near zero. The multiplier other than $`p^{-s}`$ and the power of $`M`$ equals $`C_*+O(|t|+p^{-1/2})`$. After scaling $`t`$ by $`1/\sqrt n`$, the Taylor error integrates to $`O(n^{-1/2})`$ inside the parentheses of (4), by Gaussian decay. The limiting integral is the indicated Gaussian transform.

Hence with $`L_n=\sum_{p\in{\cal P}_n}a_{p,n}X_p`$ and $`b_n=\|L_n\|_2`$,
```math
b_n\sim \frac{|C_*|M_*^{2n}}{n^{3/4}}
        \left(\frac{1}{4\pi V_* u_*}
                 \int_0^1 e^{-x^2/(2V_*)}\,dx\right)^{1/2}.
                                                                    \tag{5}
```
Indeed partial summation of the prime harmonic sum with its $`O(1/\log y)`$ Mertens error at $`y`$ gives
```math
\sum_{p\in{\cal P}_n}\frac{e^{-x_p^2/(2V_*)}}p
       =\frac1{u_*\sqrt n}\int_0^1 e^{-x^2/(2V_*)}dx+O(1/n).
```
The maximum of $`|a_{p,n}|/b_n`$ tends to zero. The bounded independent variables therefore give convergence of $`L_n/b_n`$ to the standard normal in distribution by the Lindeberg theorem. The second moments are one, so positive and negative parts converge in first moment as well.

## 3. Two events missed by all rational points

Let $`E_n^\pm`$ be the events $`\{\pm L_n>0\}`$ with the event $`\bigcap_{p\in{\cal P}_n}N_p^c`$ removed. Every abscissa of a rational point avoids both $`E_n^\pm`$ by good reduction. Under $`\eta`$ the removed event has probability at most $`(2/3)^{\#{\cal P}_n}`$ for large $`n`$. Removing it changes the integrals of $`L_n`$ by $`o(b_n)`$ by Cauchy–Schwarz. We have proved
```math
\boxed{\displaystyle
        \mathcal A_n(\mathbf1_{E_n^\pm})
                          =\left(\pm\frac1{\sqrt{2\pi}}+o(1)\right)b_n .} \tag{6}
```
Indeed the empty component is $`O(1)`$, the terms of degree at least two have norm $`o(b_n)`$, and the real Poisson error is exponentially small. This proves (1).

The signs here concern the angular functional at growing prime levels. In particular even a test in $`[0,1]`$ that vanishes at every rational point can have an arbitrarily large signed angular integral. Any comparison through positivity at unrestricted finite levels would need extra restrictions on the tested functions or a different measure.
