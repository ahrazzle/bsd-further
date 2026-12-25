# The Jordan divisor of the rational height ball

Fix an elliptic curve $`E/\mathbb Q`$ of positive rational rank $`r`$, in a global minimal equation. Write $`H`$ for the full logarithmic canonical abscissa height, $`B(P)>0`$ for the square root of the reduced denominator of $`x(P)`$, and $`B(O)=1`$. Form the integer
```math
B_h=\operatorname{lcm}_{H(P)\le h} B(P).
```
For $`z>0`$ let $`D`$ be a random divisor of $`B_h`$ with law
```math
\Pr(D=d)=\frac{J_z(B_h/d)}{B_h^z},\qquad
              J_z(m)=m^z\prod_{p\mid m}(1-p^{-z}).                 \tag{1}
```
The local probabilities are precisely those of the positive heat test in [`incidence-character-pencil-heat.md`](incidence-character-pencil-heat.md).

We prove a recovery formula for the analytic leading coefficient using only primes up to a power of $`h`$, with no Riemann hypothesis. We also compute the covariance when the range of primes grows faster. Let
```math
b=\operatorname{ord}_{s=1}L(E,s),\quad
 C_E=L^{(b)}(E,1)/b!,\quad c=\prod_p c_p(E),\quad
                  \Omega_E=\int_{E(\mathbb R)}|\omega| .
```
Take $`S`$ to consist of the bad primes and all primes at most 121. At $`p\notin S`$ set
```math
\begin{aligned}
 n_p&=\# E(\mathbb F_p)=p+1-a_p,&
 \gamma_p&=\frac{a_p-1}{p-a_p},&
 a_{p,0}&=\frac{1-a_p/p}{(1-1/p)(n_p/p)} .
 \end{aligned}
```
Let $`\gamma(n)`$ be multiplicative, supported on squarefree integers prime to $`S`$, with $`\gamma(p)=\gamma_p`$ there. The normalizing constant is
```math
K_0=\frac1{\Omega_E}\prod_{p\in S}\frac{L_p(E,1)}{c_p(E)}
                           \prod_{p\notin S}a_{p,0} .               \tag{2}
```
The last product converges absolutely, with relative error $`O_E(X^{-1/2})`$ if stopped at $`X`$. The first two factors and the $`a_{p,0}`$ are positive.

For a real smooth compactly supported $`\psi`$ in $`(-1,1)`$ put
```math
W_\psi=T^b\sum_{n\mid D}\gamma(n)
                                   \psi\big((\log n)/T\big) .
```
Choose $`\psi(x)=(-x)^b/b!`$ near zero. Then, with $`t\to\infty`$,
```math
\boxed{\displaystyle
  z=1/t,\qquad h=t,\qquad T=\delta\log t,\quad 0<\delta<r/2
       \quad\Longrightarrow\quad
  K_0W_\psi\ \longrightarrow\ \frac{C_E}{\Omega_E c}
                               \quad\text{in }L^2 .}                \tag{3}
```
The variance is $`O_{E,\psi}((\log t)/t)`$ and the error in the mean is $`O_{E,\psi,\delta,N}((\log t)^{-N})`$ for every fixed $`N`$. The same conclusion holds at $`z=0`$ with $`D=B_t`$ deterministically. For the rank-two target one can use any fixed $`0<\delta<1`$. The cutoff is smooth in $`\log n`$. A sharp prime product or a sharp integer cutoff at this scale is outside the assertion.

## 1. Support and probabilities

There is $`\kappa_E>0`$ such that
```math
p^j\le\kappa_E h^{r/2}
                 \quad\Longrightarrow\quad p^j\mid B_h              \tag{4}
```
for all prime powers. Indeed, choose a free complement to the torsion in $`E(\mathbb Q)`$. Its sublattice of points in the formal subgroup $`E_j(\mathbb Q_p)`$ has index at most
$`[E(\mathbb Q_p):E_j(\mathbb Q_p)]=p^j V_p\ll_E p^j`$, using the notation of the heat note. By Minkowski's theorem in the norm $`\sqrt H`$, there is a nonzero member of height at most $`C'_E(p^j)^{2/r}`$. This implies (4), since the formal depth of a nonzero point is $`v_p(B(P))`$. Conversely $`\log B_h\ll_E (1+h)^{1+r/2}`$ by lattice counting and the bounded difference between canonical and naive logarithmic heights.

The identity $`\sum_{d\mid m}J_z(d)=m^z`$ follows at prime powers by telescoping. Thus (1) is a probability and
```math
\Pr(n\mid D)=n^{-z}\qquad(n\mid B_h).                \tag{5}
```
Equivalently $`v_p(D)=\min(J_p-1,v_p(B_h))`$ with the independent laws $`\Pr(J_p>j)=p^{-jz}`$ of the heat note. We use the limiting convention $`D=B_h`$ when $`z=0`$.

At a good prime $`p\notin S`$ the law of formal depth $`\ell`$ under the probability $`F_{p,z}\mu_p`$ of that note, before censoring, is
```math
\Pr(\ell=0)=\frac{n_p-1}{n_pM_p(z)},\qquad
 \Pr(\ell=j)=\frac{(p-1)p^{-jz}}{n_pM_p(z)}\quad(j\ge1).
```
Relative to $`J_p-1`$, its density at depth $`j`$ is
```math
\frac{(1+\gamma_p)^{\mathbf1_{j\ge1}}}
                    {1+\gamma_p p^{-z}},\qquad
                 1+\gamma_p=\frac{p-1}{n_p-1}.                     \tag{6}
```
This formula also applies after censoring both depths at a common positive integer. The coefficients used in (3) are therefore obtained by expanding the numerator of the finite product of these densities. The test $`\psi`$ selects integer divisors by size and supplies the derivatives.

## 2. Uniform mean and covariance

Put $`G(s)=\sum_{n\ge1}\gamma(n)n^{-s}`$, initially for $`\Re s>1/2`$. We use the following inputs from §4 of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md).

* The partial sums of $`\gamma(n)`$ are $`O_E((1+\log x)^C)`$ for a fixed $`C`$, by modularity and convolution. Thus $`G`$ is holomorphic for $`\Re s>0`$ and in $`0<\sigma=\Re s\le 3`$ satisfies $`|G(s)|\ll_E(1+|s|)(1+\sigma^{-1})^{C+1}`$ by partial summation.
* It extends holomorphically to a neighborhood of zero, with
```math
G(s)=g_b s^b+O_E(|s|^{b+1}),\qquad
                      K_0g_b=\frac{C_E}{\Omega_E c}.               \tag{7}
```
Indeed (12)–(13) there give the continuation after dividing by $`A_\infty(s)\prod_{p\in S}A_p(s)\prod_{p\notin S}a_{p,0}`$, whose value at zero is (2). For clarity, the normal convergence of the last product in (13) extends a little to the left of zero. In (11) each error has fixed bounded degree, and in (12) the extra local factors are products of at most three linear numerators in $`p^{-1-2s}`$ and three inverse linear factors in $`p^{-1-s}`$ with unit-modulus inverse roots. After cancellation of the terms of size $`p^{-1}`$, the remaining terms are $`O_E(p^{-3/2+10\epsilon})`$ on $`|\Re s|\le\epsilon`$ for $`0<\epsilon<1/40`$, by expanding the inverse factors geometrically. The other functions are regular near zero by the local residue formulas, modularity and the Rankin–Selberg theorem used there.

Suppose
```math
T\to\infty,\qquad e^T\le\kappa_E h^{r/2},
               \qquad 0\le\lambda=zT\le M
```
for fixed $`M`$. For two real tests $`\psi,\chi`$ as above, now with any values near zero, define
```math
U_\psi(x)=(\lambda-\partial_x)^b\psi(x).
```
Uniformly on this range,
```math
\begin{aligned}
    \mathbb E W_\psi
       &=g_b U_\psi(0)+O(1/T),\\
    \operatorname{Cov}(W_\psi,W_\chi)
       &=g_b^2\lambda\int_0^\infty
                     U_\psi(x)U_\chi(x)e^{-\lambda x}\,dx
                                                 +O(\lambda/T).
 \end{aligned}                                                       \tag{8}
```
The constants may depend on $`E,M`$ and the tests. If $`\psi(x)=(-x)^b/b!`$ near zero, for every fixed $`N`$
```math
\mathbb E W_\psi=\frac{G^{(b)}(z)}{b!}+O_N(T^{-N}).        \tag{9}
```
Equations (7)–(9) imply (3). More precisely, for that choice with $`\lambda\downarrow0`$ through positive values,
```math
\frac{\operatorname{Var}(W_\psi)}{\lambda}
                    \ \longrightarrow\ g_b^2
                             \int_0^\infty |\psi^{(b)}(x)|^2\,dx .
```
For a fixed positive $`\lambda`$, the variance in (8) has a nonzero limit whenever $`U_\psi(0)\ne0`$.

### Proof of (8)–(9)

Set $`\varphi(x)=e^x\psi(x)`$, with Fourier convention $`\widehat\varphi(v)=\int\varphi(x)e^{-ivx}\,dx`$. Then
```math
\psi(x)=\int_{\mathbb R} e^{-(1-iv)x}\widehat\varphi(v)
                                                   \frac{dv}{2\pi}.
```
By (4)–(5) and the squarefree support, the first moment divided by $`T^b`$ is the smoothed sum with coefficients $`\gamma(n)n^{-z}`$. The mixed second moment divided by $`T^{2b}`$ has coefficients
$`\gamma(n)\gamma(m)\operatorname{lcm}(n,m)^{-z}`$, since all primes that can occur in those terms divide $`B_h`$. In the absolutely convergent region the corresponding double series, with variables $`s,w`$ for $`n,m`$, equals
```math
\begin{aligned}
 G(s+z)G(w+z)\,\mathcal P(s,w;z),\\
 \mathcal P(s,w;z)
   =\prod_{p\notin S}
     \left(1+
       \frac{\gamma_p^2 p^{-s-w-z}(1-p^{-z})}
        {(1+\gamma_p p^{-s-z})(1+\gamma_p p^{-w-z})}\right).
 \end{aligned}                                                       \tag{10}
```
This follows by inspecting the four divisibility possibilities at a prime. In particular the mixed covariance uses $`\mathcal P-1`$ in place of $`\mathcal P`$.

For $`\Re s,\Re w\ge1/T`$ the local denominators in (10) are bounded away from zero since $`|\gamma_p|<1/4`$ by Hasse and the choice of $`S`$. The sum of absolute local increments is
```math
\ll_E z\sum_p\frac{\log p}{p^{1+2/T}}
                            \ll_E zT=\lambda ,
```
using Chebyshev's estimate. Thus $`\mathcal P=1+O_M(\lambda)`$ uniformly there. First apply the inversion formula with real part of $`s,w`$ equal to one, using $`e^{Tx}\psi(x)`$ and $`e^{Tx}\chi(x)`$ for those lines. Move both lines to $`1/T`$. The shift for each fixed $`T`$ is justified by the displayed bound, polynomial growth of $`G`$ and rapid vertical decay of the test transforms on each closed strip. Consequently the expectation is
```math
\mathbb E W_\psi=
                \int_{\mathbb R} T^b G(z+s)
                         \widehat\varphi(v)\frac{dv}{2\pi},
                       \qquad s=(1-iv)/T .                         \tag{11}
```
The covariance is the analogous double integral of $`T^{2b}G(z+s)G(z+w)(\mathcal P-1)`$ against the two test transforms, with $`w=(1-iv')/T`$. These formulas avoid any assertion of unconditional convergence of the original double Dirichlet series on the shifted lines.

In (11) the contribution of $`|v|>\epsilon T`$ is $`O_N(T^{-N})`$ for any fixed $`\epsilon>0,N>0`$, by the polynomial bound and rapid decay. In the covariance the corresponding tail in either variable is $`O_N(\lambda T^{-N})`$. Choose $`\epsilon`$ small enough for both Taylor expansions below. Substituting (7) into (11) proves its leading estimate since
```math
\int_{\mathbb R}(\lambda+1-iv)^b e^{-(1-iv)x}
                           \widehat\varphi(v)\frac{dv}{2\pi}
                  =U_\psi(x).
```
For (9), expand $`G(z+s)`$ instead in powers of $`s`$ at $`z`$ to degree $`b+N`$. The $`j`$-th moment of $`1-iv`$ against the test is $`(-1)^j\psi^{(j)}(0)`$. Only $`j=b`$ contributes, with value one. Integrating the Taylor remainder and restoring the negligible tails gives (9).

To evaluate (10), write $`q=s+w+z`$. In $`\Re s,\Re w\ge1/T`$ with $`|s|,|w|`$ small we have
```math
\begin{aligned}
  \log \mathcal P(s,w;z)
    &=\sum_{p\notin S}\frac{a_p^2}{p^2}p^{-q}(1-p^{-z})+O_E(z)\\
    &=\log\frac{\zeta^S(1+q)L_2^S(1+q)}
                   {\zeta^S(1+q+z)L_2^S(1+q+z)}+O_E(z).
 \end{aligned}                                                       \tag{12}
```
Here $`L_2^S`$ is the normalized symmetric-square function of the energy note, and the logarithms use their convergent series. In the first equality, replacing the local denominators by one, expanding the logarithm and replacing $`\gamma_p^2`$ by $`a_p^2/p^2`$ costs $`O_E(zp^{-3/2}\log p)`$ at each prime. In the second equality the first traces add to $`a_p^2/p`$ and terms of higher degree cost $`O_E(zp^{-2}\log p)`$. The function $`q\zeta^S(1+q)L_2^S(1+q)`$ is holomorphic and nonvanishing near zero by Rankin–Selberg. Since $`|z/q|\le1`$, (12) gives
```math
\mathcal P(s,w;z)-1
              =\frac{z}{s+w+z}+O_E(z)
              =\lambda\int_0^\infty e^{-(2+\lambda-iv-iv')x}\,dx
                      +O_E(\lambda/T).
```
Apply (7) in the double integral. The main term factors under the integral in $`x`$, giving exactly (8). Each Taylor error has a bound $`O_{E,M}(T^{-1}(1+|v|)^{b+1})`$ after multiplying by $`T^b`$, and the covariance factor is $`O_M(\lambda)`$. The rapid test decay therefore bounds the total remainder by $`O(\lambda/T)`$, as required.

## 3. Scope and checks

At $`z=1/t,\ h=t`$, the variance calculation goes beyond the deterministic support observation in (4). It controls precisely the effect of the missing primes of the random divisor, including their shared use in the two sums. It does not by itself compare the analytic coefficient with the regulator. The law of the summands is unchanged if $`B_h`$ is replaced by any integer divisible by all the primes used by the test. In particular no index of a Selmer subgroup or order of a Tate–Shafarevich group has entered (8).

The companion check uses the curve $`y^2=x(x-10)(x-17)`$, the points $`(1,12),(8,12)`$, and exact additions on a finite box of their integer combinations. It verifies the small-prime divisibility in that box directly. Independent rational calculations check (1), (5), (6), the mixed moment identity and the local product (10). These tests concern finite identities. The asymptotic statement uses the analytic inputs specified in §2.

The companion calculation is in [`incidence-character-pencil-divisor-law-check.py`](../checks/incidence-character-pencil-divisor-law-check.py).
