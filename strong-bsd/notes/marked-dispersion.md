# A range of unconditional cancellation for the shifted Green terms

This note addresses estimate (9) of [`marked-shifts.md`](marked-shifts.md). Keep the definitions of that note, including the two split multiplier lists $`a,b`$, the auxiliary product $`b_0`$, the odd character $`\chi\bmod3`$ and the local model $`c(j)`$ in (6)–(7). The primes $`\ell`$ below are inert in $`\mathbb Q(\sqrt{-3})`$.

**Proposition.** Fix $`n>0,\ \delta>0`$ and a saving $`A>0`$. There is a constant $`C=C(n,\delta,A)`$ such that
```math
\left|\sum_{\substack{\ell\in I\\\ell\ {\rm inert\ prime}}}
           \log\ell \sum_{j\in I'}
                    \big(C_\ell(j)-c(j)\big)\right|
                   \ll_{n,\delta,A} HJ(\log H)^{-A}                \tag{1}
```
whenever
```math
(\log H)^C\le J\le H^{1/5-\delta},
               \quad I\subset[H,2H],\quad I'\subset[J,2J]
```
with $`I,I'`$ intervals. Here
$`C_\ell(j)=a(j)b(\ell j-n)+b(j)a(\ell j-n)`$.
The estimate is uniform in the subintervals. We use only the fixed-order divisor moment estimates, Siegel–Walfisz for moduli of logarithmic size, elementary Poisson summation and the classical Weil bound for Kloosterman sums. In particular the extra distribution hypotheses in [`marked-shifts.md`](marked-shifts.md) §5 are not needed in this range.

The large-divisor argument below works against arbitrary bounded weights on the longer variable. The frequency-zero term cancels by periodicity of the character in the divisor. For a nonzero frequency, one of the two divisors occurs in a complete inverse phase after the other variables are fixed. The saving from completion covers $`J^5\ll H^{1-\epsilon}`$. The diagonal explains the lower cutoff in this proof.

## 1. Reduction and small divisors

It is enough to treat one of the finitely many terms
```math
\beta_j\, r((\ell j-n)/D),
        \qquad r(m)=\sum_{d\mid m}\chi(d)
```
where $`\beta_j=a(j)`$ or $`b(j)`$, and $`D`$ is the corresponding dilate of the other list, prime to three. As before $`r(m)=0`$ off the positive integers. We allow the interval restriction on $`j`$ in $`\beta_j`$ and have $`|\beta_j|\ll\tau(j)`$. All constants below may depend on $`n,D`$ and the fixed split primes.

Put $`X=HJ`$, $`L_0=\log H`$. Take $`B`$ sufficiently large in terms of $`A`$. Terms with $`3^k\mid\ell j-n`$ for some $`3^k>L_0^B`$ are negligible to the required logarithmic saving. Indeed, at $`m=\ell j`$ the absolute weights including the divisor function are $`O(L_0\tau(m)^2\tau(m-n))`$. Apply Cauchy–Schwarz to the exceptional progression and use the fixed divisor moments. We use throughout
```math
\sum_{m\le Z}\tau(m)^a\ll_a Z(\log(2Z))^{O_a(1)}
```
for fixed positive integers $`a`$, for example by domination by a fixed higher divisor function and its convolution bound.

For the remaining $`k=v_3(\ell j-n)`$ put $`v=(\ell j-n)/(D3^k)`$. It suffices to take integers $`v\equiv1\bmod3`$ since the other unit class gives $`r(v)=0`$. Choose a smooth function $`V`$ on the positive reals, equal to one below $`1/2`$ and zero above $`2`$, with $`V(u)+V(1/u)=1`$. Pairing divisors gives exactly
```math
r(v)=2\sum_{d\mid v}\chi(d)V(d/\sqrt v).
```
This handles the middle square without an error.

Fix a large exponent $`B_1>B`$ to be specified. For $`d\le L_0^{B_1}`$ the smooth factor is one for large $`H`$. The conditions are
```math
\ell j\equiv n\bmod Dd,\qquad
      \ell j\equiv n+D3^k\bmod 3^{k+1},\qquad
      \ell\equiv -1\bmod3 .
```
Terms with $`3\mid d`$ vanish. For fixed $`j,k,d`$, Siegel–Walfisz gives the conditional unit probability of these congruences times the total inert prime weight on $`I`$, with error smaller than $`H`$ times any fixed negative power of $`L_0`$, uniformly for the indicated logarithmic moduli. This statement follows by summing over the compatible unit classes, and the losses from all such sums are logarithmic. The conditional probability is the product of the indicated 3-adic probability and the $`\rho_{j,l}(v_l(Dd))`$ at $`l\ne3`$ of [`marked-shifts.md`](marked-shifts.md) §3.

Completing these densities in $`k,d`$ gives precisely $`R_{j,D}`$ of (6) of that note. For high $`k`$, the mass of $`ju\equiv n\bmod 3^k`$ for $`k>v_3(n)`$ is $`O_n(3^{-k})`$ under the conditional unit law. For the $`d`$-tail we use
```math
\left|\sum_{\substack{d>Y\\3\nmid d}}\chi(d)
                     \prod_{l\ne3}\rho_{j,l}(v_l(Dd))\right|
                         \ll_{D,n} Y^{-1/2}\tau(j).                 \tag{2}
```
Indeed in the Dirichlet series of the summands remove $`L(1+s,\chi)`$. The remaining factor has coefficient absolute sum at $`s=-1/2`$ bounded by $`O_{D,n}(\tau(j))`$. Away from $`3Djn`$ the local factor is $`1+\chi(l)l^{-s}/(l(l-1))`$, and at $`l\mid j,\ l\nmid 3Dn`$ it is $`1-\chi(l)l^{-1-s}`$. The fixed exceptional primes are bounded by the formula for $`\rho`$ in §3 of that note. Now convolve with $`\chi(d)/d`$, whose tails are $`O(1/Y)`$ by periodicity. This proves (2). Thus the completed small-divisor main term has the required precision by taking $`B,B_1`$ sufficiently large and using the divisor moments.

## 2. A variance after fixing the 3-part

It remains to bound the large divisors, split into blocks $`R<d\le2R`$, $`R\ge L_0^{B_1}`$, with $`R\ll\sqrt X`$. Put
```math
M=D3^{k+1},\qquad \ell=b+Mt,\qquad T=H/M .
```
Use each fixed unit class $`b\bmod M`$ with $`b\equiv-1\bmod3`$, and restrict $`j`$ to those satisfying
```math
c_j=(bj-n)/(D3^k)\in\mathbb Z,\qquad
                     c_j\equiv1\bmod3 .
```
Thus $`v=3jt+c_j`$. For any contributing divisor set
$`\nu=(d,3j)`$. It divides $`c_j`$, is prime to three, and divides $`n`$. Separate the finitely many choices of $`\nu`$, retaining $`\nu\mid j,\ \nu\mid c_j`$. Write
```math
d=\nu r,\quad A_j=3j/\nu,\quad B_j=c_j/\nu .
```
Then the conditions on $`r`$ are
```math
(r,A_j)=1,\qquad r\mid A_j t+B_j .
```
The range for $`r`$ is $`R/\nu<r\le2R/\nu`$. We absorb fixed $`\nu`$-factors in estimates. We have $`A_j\asymp_n J,\ |B_j|\ll_n J,\ (A_j,B_j)\ll_n1`$. For distinct $`j_1,j_2`$,
```math
\Delta=A_{j_1}B_{j_2}-A_{j_2}B_{j_1}
                  =\frac{3n(j_2-j_1)}{D3^k\nu^2}\ne0.               \tag{3}
```
In particular $`\Delta`$ is an integer dividing $`3n(j_2-j_1)`$.

Bound the original $`t`$-weight, including its prime restriction, by $`L_0+O(1)`$. Cauchy–Schwarz allows us to take this weight outside a second moment and enlarge the second moment to all integers $`t`$ with a smooth nonnegative majorant $`W(t/T)`$ supported in $`[1/2,3]`$ and at least one on the interval in question. The cost outside the square root is $`O(\sqrt T L_0)`$. The second moment is
```math
\mathcal V=\sum_t W(t/T)
  \left|\sum_j\beta_j
      \sum_{\substack{r\asymp R\\ (r,A_j)=1\\ r\mid A_j t+B_j}}
                 \chi(r)V\left(\frac{\nu r}{\sqrt{3jt+c_j}}\right)
                                                   \right|^2 .       \tag{4}
```
Here $`r\asymp R`$ abbreviates the precise block just specified. The cutoff may be chosen fixed since $`M`$ is logarithmic and $`H`$ large. All smooth weights have bounded derivatives in $`t/T`$ and $`r/R`$, including mixed derivatives of any fixed order. This follows directly from $`3jt+c_j\asymp JT`$ on the support and the support of the derivatives of $`V`$.

We will prove for every $`\epsilon>0`$
```math
\mathcal V\ll_\epsilon
       HJ L_0^{C_0}
       +\frac{T J^2}{R}L_0^{C_0}
       +H^\epsilon R^{3/2}J^{5/2},                                \tag{5}
```
where $`C_0`$ is an absolute divisor-moment exponent, allowed to depend on the fixed data, independent of $`B_1`$ and the lower cutoff exponent $`C`$. In particular, there is no extra logarithmic power depending on $`B_1`$ in the first two terms.

The contribution $`j_1=j_2`$ is at most the first term of (5). Indeed bound each divisor sum by $`\tau((b+Mt)j-n)`$ and $`|\beta_j|`$ by $`O(\tau(j))`$. Group by $`m=(b+Mt)j\ll X`$, giving at most a constant times $`\sum_{m\ll X}\tau(m)^3\tau(m-n)^2`$, bounded by the stated divisor moments. All products here have $`m>n`$ for large $`H`$.

## 3. Frequency zero

Fix $`j_1\ne j_2`$, abbreviating the corresponding linear coefficients by $`A_i,B_i`$. Write the two divisors in (4) as $`gr,gs`$ with $`(r,s)=1`$. Then $`(g,A_1 A_2)=1`$, $`(r,A_1)=1,\ (s,A_2)=1`$, and the two progression conditions on $`t`$ are compatible exactly when $`g\mid\Delta`$. For such $`g`$ they specify one residue modulo $`grs`$. In particular $`g\ll R`$.

By Poisson summation on that progression the zero term carries factor $`T/(grs)`$ times the integral of the smooth product in $`t/T`$. For fixed $`t/T`$ the two divisor weights separate. Put $`S=R/g`$, and remove $`(r,s)=1`$ by Möbius inversion with common divisor $`a\ll S`$. For a smooth weight $`w`$ with bounded scaled derivatives on the block one has
```math
\sum_{\substack{r\asymp S\\a\mid r,\ (r,A_i)=1}}
                  \frac{\chi(r)}{r}w(r/S)
                               \ll \frac{\tau(A_i)}{S}.
```
In fact remove $`(r,A_i)=1`$ by inclusion-exclusion and use the bounded partial sums of $`\chi`$ on multiples of each prescribed integer, followed by partial summation. The same estimate holds with the sharp ends of the block. Summing the two bounds over $`a\ll S`$ and restoring $`T/g`$ gives
```math
\ll \frac{T}{R}\tau(A_1)\tau(A_2)
```
per $`g\mid\Delta`$. This is valid also if $`S`$ is bounded. Now use
$`\tau(A_i)\le2\tau(j_i)`$ and
$`\tau(|\Delta|)\le\tau(3n)\tau(|j_1-j_2|)`$.
Cauchy–Schwarz and the fixed divisor moments give the second term of (5) upon summing the pair weights.

## 4. The nonzero frequencies

In the same notation let $`t_0\bmod grs`$ be the compatible residue. The Poisson phase at frequency $`v\ne0`$ has the form
```math
\mathrm e\left(\frac{v t_0}{grs}\right)
        =\mathrm e\left(\frac{-v B_1}{A_1grs}\right)
              \mathrm e\left(\frac{v C_s\bar r}{s A_1}\right),
                         \qquad r\bar r\equiv1\bmod s A_1 .         \tag{6}
```
Here $`C_s`$ is independent of $`r`$ and satisfies
```math
g C_s\equiv B_1\bmod A_1,\qquad
              A_2 C_s\equiv-\Delta/g\bmod s A_1 .
```
For a verification set $`A_1 t_0+B_1=gr k`$. Then $`rk`$ satisfies exactly these two congruences by the second divisibility condition. Conversely the system has a unique solution modulo $`sA_1`$. For this, take $`r=1`$, for which the two conditions on $`t_0`$ specify one class modulo $`gs`$. Substitution of $`t_0=(g C_s-B_1)/A_1`$ gives precisely the system. For arbitrary $`r`$, $`(r,sA_1)=1`$, which proves (6). In particular the argument does not assume that the two slopes $`A_1,A_2`$ are coprime. We have
```math
(C_s,sA_1)\le (B_1,A_1)(s,\Delta/g)
                                      \ll_n (s,\Delta/g).           \tag{7}
```

Fix $`g,s`$ for the moment. Poisson summation gives the factor $`T/(grs)`$ times the Fourier transform of the smooth product at $`vT/(grs)`$. By repeated integration by parts we can restrict
```math
0<|v|\le V_0=H^{\epsilon'}R^2/(gT)
```
for arbitrarily small fixed $`\epsilon'>0`$, with total error smaller than any prescribed negative power of $`H`$. The uniform smoothness noted after (4) justifies truncation also when the displayed range is empty. As a function of $`r`$ on the block $`r\asymp S`$ the remaining weight, including the first exponential in (6), has supremum and total variation $`O_n(Tg/R^2)`$. Indeed the Fourier transform and its scaled first derivatives are bounded uniformly by integration by parts. The scaled derivative of the first phase in (6) is $`O_n(H^{\epsilon'}/T)`$ on this frequency range. The endpoints can be left sharp.

To sum in $`r`$ put $`q=sA_1`$. Since $`3\mid A_1`$, the character $`\chi(r)`$ is a linear combination of a bounded number of additive characters modulo $`q`$. Completion and the Weil bound therefore give, on any subinterval of the block,
```math
\left|\sum_{\substack{r\ {\rm in\ that\ interval}\\ (r,q)=1}}
                         \chi(r)\mathrm e(v C_s\bar r/q)\right|
         \ll_n \log(2q)\,\tau(q)\sqrt q\, (v C_s,q)^{1/2}.          \tag{8}
```
The length is $`O(q)`$, so the usual completion bound applies even if it slightly exceeds $`q`$. This uses the ordinary Kloosterman bound with the common divisor of both indices and the modulus bounded above by $`(v C_s,q)`$.

For the average of these gcd factors, (7) gives
```math
\begin{aligned}
   \sum_{s\asymp S}\sum_{0<|v|\le V_0}
            (v C_s,sA_1)^{1/2}
      &\ll_n \sum_{s\asymp S}(s,\Delta/g)^{1/2}
                    \sum_{0<|v|\le V_0}(v,s A_1)^{1/2}\\
      &\ll_{n,\epsilon'} H^{\epsilon'} S V_0 .
 \end{aligned}
```
In the first line only admissible $`s`$'s need be used on the left. The bound on the right follows twice from
$`\sum_{1\le u\le Y}(u,m)^{1/2}\le Y\tau(m)`$
and the ordinary small-power divisor bound on integers of polynomial size in $`H`$. If $`V_0<1`$ the sum is empty.

Apply partial summation in (8), using $`q\ll S J`$, and then the average just proved. Up to an arbitrarily small power of $`H`$, the cost for this pair and this $`g`$ is
```math
\frac{Tg}{R^2}\,(S J)^{1/2}\, S\,\frac{R^2}{gT}
                         =\frac{R^{3/2}J^{1/2}}{g^{3/2}} .
```
Sum over $`g`$ by convergence of $`\sum g^{-3/2}`$, and over the $`j_1,j_2`$ with their divisor-bounded weights. Choosing all intermediate small powers sufficiently small proves the last term of (5).

## 5. Restoring the intervals

The third term of (5), divided by $`HJ^2`$, is
```math
\ll H^\epsilon R^{3/2}J^{1/2}/H
                       \ll H^{-1/4+\epsilon}J^{5/4}.
```
It is a negative power of $`H`$ under the upper bound in (1). After taking square roots and including the outer Cauchy factor, the first two terms save $`J^{-1/2}`$ and $`R^{-1/2}`$ respectively up to powers of $`L_0`$, relative to $`HJ`$. There are only logarithmically many blocks, $`O(\log L_0)`$ choices of $`k`$, $`O_D(L_0^B)`$ choices of the base class $`b`$ at a given $`k`$, and boundedly many choices of $`\nu`$. After fixing $`B`$, first choose $`B_1`$ and then $`C`$ sufficiently large to absorb all these losses. This proves (1).

By the partial summations of [`marked-shifts.md`](marked-shifts.md) §4 the corresponding dyadic rectangles therefore satisfy that section's test unconditionally. This does not cover $`J`$ below the required logarithmic power or $`H^{1/5-\delta}<J\le H^{1+\eta}`$. The estimate is for the averaged correlation and does not give a leading-term comparison with the regulator.
