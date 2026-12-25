# Removing the zero hypothesis by inverting one congruence count

Let $`F`$ be the homogeneous cubic of a global minimal Weierstrass model of $`E/\mathbb Q`$. Use the notation of [`incidence-character-geometric.md`](incidence-character-geometric.md) for the rational rank $`r`$, analytic rank $`b`$, leading coefficient $`C_E`$, full regulator $`R_E`$, rational torsion order $`d_E`$, product $`c`$ of component orders and full period $`\Omega_E`$.

We give a second finite test using only the equation of $`E`$, with rational arithmetic throughout the finite calculation. It uses the line count (2) of that note and its proof in §2. It also uses the *same* congruence with the linear condition removed. In this version we invert a Dirichlet series on its initial domain of absolute convergence and then continue the resulting function. We do not shift an inverse elliptic $`L`$-function across its zeros. **No zero-location hypothesis or rank equality is required.**

## 1. Finite prescription and result

Use $`J_q(m)`$ of (1) of the geometric note and $`U_q=J_q(0)`$. Let $`\mathcal P`$ be the primes dividing the discriminant of the given model. Define rational numbers $`b_q`$ to be zero on integers divisible by any of these primes. On the remaining integers use
```math
b_q=\mathbf1_{\{q\text{ a cube}\}}
                         -\sum_{\substack{d\mid q\\d>1}}U_d b_{q/d}. \tag{1}
```
In particular $`b_1=1`$. For $`p\in\mathcal P`$ let $`N_k(p)`$ count triples modulo $`p^k`$ satisfying $`F=0\bmod p^k`$, with at least one unit coordinate, modulo simultaneous multiplication by units. Put
```math
V_k=\prod_{p\in\mathcal P}\frac{N_k(p)}{p^k}.
```
For $`k\ge6`$ define
```math
\begin{split}
   w_k(q)&=2^{-2k}\max\{h\in\mathbb Z_{\ge0}:q h^k\le 2^{2k^2}\},\\
   B_k&=\frac1{V_k}\sum_{1\le q\le2^k}
                     b_q\,w_k(q)(1-q/2^k)^{12}.
 \end{split}                                                       \tag{2}
```
The integer in the first line is found by ordinary binary search. The notation $`B_k`$ here refers to a scalar.

Take the rationals $`u_k,v_k`$ in the geometric note, with $`a_k=u_k v_k`$ and $`x_k=1-a_k/k`$. Use its primitive-plane sums $`S_n`$ at $`6\le n\le k^2`$ and set
```math
A_k=(1-x_k)\sum_{n=6}^{k^2}x_k^n S_n,\qquad
       \mathcal C_k=6\left(\sum_{i=1}^k i^{-2}\right)A_k B_k.      \tag{3}
```
The finite prescription uses no rank, regulator or test for global solubility. Only the finite primes dividing the discriminant require individual treatment. The length of the prescribed sum grows quickly. It is designed to give a limit with an arithmetic summand, without a claim of practical speed.

**Claim under the standard analytic inputs in §2.** With $`r,b`$ arbitrary,
```math
\boxed{\displaystyle
         \mathcal C_k=
             \frac{C_E d_E^2}{cR_E}\,k^{r-b}(1+O_E(k^{-1/2})).
       }                                                           \tag{4}
```
Thus assuming finiteness of Sha, the full rank and leading-term assertion is equivalent to
```math
\lim_{k\to\infty}\mathcal C_k
                            =\Omega_E\,\#\mathrm{Ш}(E/\mathbb Q).
```
This reduction leaves the determination of that limit by the group of locally trivial torsors open.

## 2. The origin after inversion

For $`\Re s>2`$, by the good-prime calculation (5)–(6) of [`incidence-character-lines.md`](incidence-character-lines.md),
```math
\sum_{\substack{q\ge1\\(q,\prod_{p\in\mathcal P}p)=1}}
                           U_q q^{-s}
                =\frac{\zeta^{(\mathcal P)}(3s)}
                       {L^{(\mathcal P)}(E,1+s)} .
```
Superscripts delete those Euler factors. At a good prime, for example, $`U_p=-a_p(E)/p`$, and the full factor with $`z=p^{-s}`$ is $`(1-a_p(E)z/p+z^2/p)/(1-z^3)`$. The indicator of cubes on the same integers has series $`\zeta^{(\mathcal P)}(3s)`$. Thus (1) gives
```math
\sum_{q\ge1} b_q q^{-s}
                                    = L^{(\mathcal P)}(E,1+s).
```
Equivalently $`b_q=a_q(E)/q`$ on integers prime to the indicated primes. This proves $`|b_q|\le2`$ by Hasse and the divisor bound $`\tau(q)\le2\sqrt q`$. We use modularity, the functional equation and the standard fixed-curve bounds on vertical strips. On the new line below a bound $`O_E((2+|\Im s|)^4)`$ suffices, following from absolute convergence to the right, the functional equation to the left and convexity between, with a fixed finite Euler polynomial for the deleted primes.

The tube identity (4) in the lines note gives, for all sufficiently large $`k`$,
```math
V_k=c\prod_{p\in\mathcal P}(1-a_p(E)/p).          \tag{5}
```
Small $`k`$ cause no zero denominator because the smooth identity section lifts at every depth. In (2) one may replace $`w_k(q)`$ by $`q^{-1/k}`$ with total error $`O_E(2^{-k})`$, using the bound on $`b_q`$. The Mellin transform of $`(1-x)_+^{12}`$ is $`12!/\prod_{i=0}^{12}(s+i)`$. In the resulting integral
```math
\frac1{2\pi i V_k}
      \int_{\Re s=2}\frac{12!\,2^{ks}}{\prod_{i=0}^{12}(s+i)}
                        L^{(\mathcal P)}(E,1+1/k+s)\,ds
```
move to $`\Re s=-1/4`$. Only the kernel pole at zero contributes. The error there is $`O_E(2^{-k/4})`$. Taylor expansion at the center and (5) give
```math
B_k=\frac{L^{(\mathcal P)}(E,1+1/k)}{V_k}+O_E(2^{-k/4})
                    =\frac{C_E}{c\,k^b}(1+O_E(1/k)).               \tag{6}
```

## 3. The line average

Let $`a=(2\pi/\sqrt3)\log2`$. Then $`a_k=a+O(1/k)`$ by the elementary sums above. For $`n\ge6`$ we have
```math
S_n=\frac{d_E^2}{6\zeta(2)R_E}
                     \frac{(an)^r}{r!}+O_E(n^{r-1/2})
```
by (7) and the lattice calculation of the geometric note. The exponential tail past $`k^2`$ and the first six missing indices affect the average of $`n^r`$ by $`O_r(k^r e^{-c_0 k}+1/k)`$ for some $`c_0>0`$. Indeed $`x_k\le e^{-a_k/k}`$ and $`a_k`$ is bounded below by a positive constant. For $`0<x<1`$, as $`x\to1`$,
```math
(1-x)\sum_{n\ge0}x^n n^r
            =\frac{r!}{(1-x)^r}(1+O_r(1-x)),
```
where $`n^0=1`$. This follows by applying $`(x\partial_x)^r`$ to the geometric series. The weighted error from $`n^{r-1/2}`$ is $`O_E(k^{r-1/2})`$ by integration in intervals of length $`k`$, including $`r=0`$ by summing $`n^{-1/2}`$ on the initial interval. It follows that
```math
A_k=\frac{d_E^2}{6\zeta(2)R_E}
                                     k^r(1+O_E(k^{-1/2})).
```
The averaging supplies the factorial and absorbs the constant $`a`$ without any use of $`r`$ in the weights. Combining this with (6) proves (4).

## 4. What is checked

The companion [`incidence-character-reciprocal.py`](../checks/incidence-character-reciprocal.py) compares the inversion from the full-space cubic counts with the Hecke recurrence, checks the bad factors by directly counting in the projective charts for $`y^2=x(x-10)(x-17)`$, and checks the rational root bounds in (2). The zeros of the elliptic function do not enter these finite checks. The calculation establishes no estimate for the number of nontrivial locally soluble torsors.
