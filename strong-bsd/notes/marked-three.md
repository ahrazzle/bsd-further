# Three smooth factors and the inert-prime sum

Keep the notation from [`marked-shifts.md`](marked-shifts.md). Fix the Fourier index $`n>0`$. This argument proves its centered estimate (9) for the specific coefficients in that note, using the variance transport of [`marked-variance.md`](marked-variance.md). Thus the cutoff in the Green expansion can be replaced by the series of actual degree-zero pairings, summed in ordinary increasing prime order.

The inputs here beyond the preceding notes are the standard finite-field properties of the rank-three Kloosterman sheaf and the trace and weight theorems specified in §4. In particular we do not assume the prime-distribution hypotheses of [`marked-shifts.md`](marked-shifts.md) §5. The short-factor argument uses the elementary estimate (5) of [`marked-dispersion.md`](marked-dispersion.md) through the long-length comparison in [`marked-variance.md`](marked-variance.md).

**Claim.** For fixed $`A>0`$, $`1\le J\le H^{5/4}`$, $`I\subset[H,2H]`$ and $`I'\subset[J,2J]`$ any intervals, one has
```math
\sum_{\substack{\ell\in I\\\ell\ {\rm inert\ prime}}}
        \log\ell\sum_{j\in I'}(C_\ell(j)-c(j))
                        \ll_{n,A} HJ(\log H)^{-A}.                  \tag{1}
```
Here $`C_\ell(j)=a(j)b(\ell j-n)+b(j)a(\ell j-n)`$, with the four split auxiliary primes and $`c(j)`$ of (6)–(7) of [`marked-shifts.md`](marked-shifts.md). The implicit constants can depend on the fixed auxiliary level. All statements below are for sufficiently large $`H`$.

## 1. Reduction to a residual divisor sum

Put $`X=HJ,\ L=\log X`$. We have $`H\ge X^{4/9}`$. For each fixed dilate $`D`$ in the two shifted lists, prime to three, use the functions $`R,P,T=R-P`$ of (1) of [`marked-variance.md`](marked-variance.md), with small divisor range $`d\le Y=L^{B_1}`$ and $`3^k\le L^B`$. As in §1 of [`marked-dispersion.md`](marked-dispersion.md), Siegel–Walfisz for moduli of logarithmic size and the elementary density tail give the main term (7) of [`marked-shifts.md`](marked-shifts.md) from $`P`$. That part of the argument works for all the $`J`$ here. In particular the tail (2) of [`marked-dispersion.md`](marked-dispersion.md) costs $`O(Y^{-1/2}\tau(j))`$ per $`j`$ before the remaining fixed divisor weights. It is enough to show
```math
\sum_{\substack{\ell\in I\\\ell\equiv-1\bmod3\\\ell\ {\rm prime}}}
                 \log\ell\sum_{j\in I'} r(j/c)\,T(\ell j)
                                    \ll X L^{-A}                    \tag{2}
```
for each fixed dilate $`c`$ in the unshifted list. The convention for $`r`$ is zero off the positive integers, and $`r(m)=\sum_{d\mid m}\chi(d)`$ there, $`\chi=(\frac{-3}{\cdot})`$.

Replace the prime weight in (2) by $`\Lambda(l)`$ on the same residue class of integers, with the prime powers of exponent at least two costing $`O_\epsilon(H^{1/2}J X^\epsilon)`$ by the divisor bound. Open $`j=cuv`$ with weight $`\chi(u)`$. Use the Heath–Brown identity with ten factors of truncated Möbius type. Specifically, let $`Z=(2H)^{1/10}`$, $`\mu_Z(t)=\mu(t)\mathbf1_{t\le Z}`$. On $`l\le 2H`$,
```math
\Lambda(l)=
          \sum_{i=1}^{10}(-1)^{i-1}\binom{10}i
              \big(\mu_Z^{*i}*\mathbf1^{*(i-1)}*\log\big)(l).
```
Indeed $`\mathbf1*\mu_Z`$ agrees with the convolution identity through $`Z`$. Consequently the tenth convolution power of its difference from the identity vanishes through $`2H`$. Expand and use $`\mathbf1*\Lambda=\log`$.

This leaves boundedly many factor variables, at most 22. Besides the truncated Möbius factors, the weights are one, $`\log`$, or the periodic character. Sort factors into residue classes modulo three to separate the product restriction on $`l`$ and the character. The integer presented to $`T`$ is the product of all factors times the fixed constant $`c`$.

### Interval and logarithm bookkeeping

Partition each variable into intervals of relative width $`L^{-K}`$, with $`K`$ sufficiently large, and separate the endpoints of the Möbius cutoffs exactly. This costs $`L^{O_K(1)}`$ boxes. A nonempty box that crosses the boundary of $`I`$ or $`I'`$ is supported at an endpoint within relative distance $`O(L^{-K})`$. One can restrict the crossing test to the actual integer products in the box. If the product scale is less than a sufficiently small constant times $`L^K`$, it contains at most one integer in the box and there is no crossing. At the other scales the boundary contains $`O(L^{-K})`$ of the possible integers, including rounding up to the fixed constant factor. Thus the number of pairs $`(l,j)`$ in the boundary regions is $`O(X L^{-K})`$. Group at $`m=lj`$. The weights and representation counts are bounded by $`L^{O(1)}\tau(m)^{O(1)}\tau(m-n)^{O(1)}`$ with absolute exponents, and the same bound holds for the sum of the absolute weights at $`m`$. Cauchy–Schwarz and divisor moments give an arbitrarily large logarithmic saving by increasing $`K`$.

On the retained boxes no product restrictions remain. In the estimates using smooth variables one can replace a long interval indicator by a smooth weight with transition a relative $`L^{-K'}`$ of its variable scale, preserving the residue class. Take $`K'`$ sufficiently large after $`K`$. The derivatives in the scaled variable are $`O_j(L^{jK'})`$ up to fixed logarithmic factors. The variables so replaced have size a positive power of $`X`$, so the boundary error per box is treated by the same counting and moment bound with $`K'`$. The extra logarithmic factors in the weight $`\log`$ are harmless. No smoothing of a Möbius variable is needed.

In the rest of the proof any required fixed logarithmic saving can be increased to cover these losses. The choice of exponents is summarized in §6.

## 2. The factor ranges

Take $`\delta=1/1000`$, and use $`C`$ as the lower cutoff exponent of [`marked-variance.md`](marked-variance.md). For a nonempty retained box use its lower endpoints as the factor lengths. Their product times $`c`$ is comparable to $`X`$. We treat three alternatives in order.

* **A short factor.** Some length $`V`$ lies in $`[L^C,X^{1/3-\delta}]`$. Take this variable as the short factor in (2) of [`marked-variance.md`](marked-variance.md). The product $`m`$ of all other variables, including $`c`$, has coefficients bounded by a fixed divisor power times a fixed power of $`L`$. All restrictions are now separated. This proves the required bound for the box. In that proposition the short variable may itself be a Möbius variable.
* **A long smooth factor.** Some length $`V`$ is at least $`X^{1/3+\delta}`$. Such a variable is smooth after the preceding replacement, since $`Z\ll X^{1/10}`$. Apply §3.
* **Three smooth factors.** Every length is either below $`L^C`$ or between $`X^{1/3-\delta}`$ and $`X^{1/3+\delta}`$. There must be exactly three of the latter, by the total size of the product. All are smooth variables. Fix the product $`m_0`$ of the remaining factors including $`c`$, so $`m_0\ll L^{22C+O(1)}`$. Apply §§4–5.

In the last two alternatives we discard the part with the 3-power in $`m-n`$ larger than $`L^B`$ by the exceptional-progression bound of [`marked-dispersion.md`](marked-dispersion.md) §1, with $`m`$ the product of all variables including $`c`$. This uses only the total divisor-bounded weight at $`m`$. On the rest $`T(m)`$ is exactly
```math
2\!\!\!\sum_{\substack{3^k\le L^B\\
                m\equiv n+D3^k\bmod D3^{k+1}}}
       \sum_{\substack{d>Y\\ Dd\mid m-n}}
             \chi(d)V_0\left(d\sqrt{D3^k/(m-n)}\right),             \tag{3}
```
where $`V_0`$ is the smooth complementary cutoff of [`marked-dispersion.md`](marked-dispersion.md) §1. Indeed $`d\le Y`$ lies in its constant range. In particular $`d\ll\sqrt X`$.

## 3. The long smooth factor

Fix the cofactor $`m_1`$, so $`m=m_1 x,\ x\asymp V,\ m_1 V\asymp X`$. For fixed $`k`$ sort $`x=b+D3^{k+1}t`$ with a compatible residue $`b`$. Thus $`(m-n)/(D3^k)=3m_1 t+c_b`$, $`c_b=(m_1 b-n)/(D3^k)\equiv1\bmod3`$. Sort further by $`\nu=(d,3m_1)`$. As before $`\nu\mid n`$, and writing $`d=\nu r`$ gives
```math
r\mid A_1t+B_1',\qquad
         A_1=3m_1/\nu,\quad B_1'=c_b/\nu,\qquad (r,A_1)=1.
```
We use only $`\nu\mid c_b`$ and have $`(A_1,B_1')\ll_n1`$.

On a block $`R_0<d\le2R_0`$, Poisson summation on $`t`$ in its prescribed class modulo $`r`$ has prefactor of size $`T_1/r`$, $`T_1=V/(D3^{k+1})`$. The frequency-zero term costs
```math
\ll L^{O(1)} T_1 \tau(A_1)/R_0 .
```
Indeed sum $`\chi(r)`$ with $`(r,A_1)=1`$ by inclusion-exclusion and partial summation, using the smooth weight and bounded partial sums of $`\chi`$.

At nonzero frequency $`w`$, write the phase by reciprocity as
```math
\mathrm e(-w B_1'\overline{A_1}/r)=
          \mathrm e(-w B_1'/(A_1 r))\,
          \mathrm e(w B_1'\bar r/A_1).
```
Only $`0<|w|\ll X^\epsilon R_0/T_1`$ is required, to arbitrarily small error by smoothness. As in (8) of [`marked-dispersion.md`](marked-dispersion.md), $`\chi(r)`$ can be included in completion modulo $`A_1`$, since $`3\mid A_1`$. Including the possibility of more than one complete interval, the Weil bound is
```math
\ll_\epsilon X^\epsilon (1+R_0/A_1)\sqrt{A_1}
                                           (w,A_1)^{1/2}
```
for the unweighted reciprocal sum on any subinterval. The remaining smooth weight has total variation bounded by $`T_1/R_0`$ times a fixed logarithmic power, by the argument after (6) of [`marked-dispersion.md`](marked-dispersion.md). Summing the gcd factors over $`w`$ by the divisor bound shows that the nonzero terms together cost
```math
\ll_\epsilon X^\epsilon
                              (\sqrt{m_1}+R_0/\sqrt{m_1}).
```
Here and in subsequent small-power estimates the preliminary $`\epsilon`$'s can be decreased to give the indicated final power. This saves a fixed power relative to $`V`$, since $`\sqrt{m_1}/V\ll X^{-3\delta/2}`$ and $`R_0/(\sqrt{m_1}V)\ll V^{-1/2}`$. The zero-frequency estimate saves an arbitrary logarithmic power by $`R_0\ge L^{B_1}`$, after summing the cofactor weights by divisor moments. The count of blocks, $`k`$'s and residue classes is $`L^{O_B(1)}`$ with exponent independent of $`B_1,C`$. This proves the second alternative.

## 4. A uniform finite-field bound

For prime $`p`$ and $`a\in\mathbf F_p^\times`$ let
```math
K_p(a)=p^{-1}\!\!\sum_{x,y\in\mathbf F_p^\times}
                    \mathrm e_p(x+y+a/(xy)),\qquad
              \mathrm e_p(x)=\exp(2\pi i x/p).
```
We use $`|K_p|\le3`$ and, for $`a,b\ne0`$,
```math
\left|\sum_{m\ne0}K_p(am)\overline{K_p(bm)}\mathrm e_p(cm)\right|
             \le 9\sqrt p \qquad ((c,a-b)\ne(0,0)
                                     \text{ in }\mathbf F_p^2).   \tag{4}
```
When $`c=0,\ a\ne b`$, multiplicative Fourier inversion gives the exact sum $`(-p+p^{-2})/(p-1)`$. Indeed the transform is the cube of the Gauss sum divided by $`p`$, with squared modulus $`p`$ at nontrivial characters and $`p^{-2}`$ at the trivial character.

For the case $`c\ne0`$ we specify the imported theorems. Use the standard Deligne–Katz rank-three Kloosterman sheaf on the multiplicative group with nontrivial additive character, normalized by the Tate twist of weight $`-2`$. Its trace is $`K_p`$, it is pure of weight zero and tame at zero, and all its breaks at infinity are $`1/3`$. This gives the pointwise bound. The tensor of the pullbacks under the two dilations, taking the dual on the second, has rank nine, is pure of weight zero, and has breaks at most $`1/3`$ at infinity. Its trace is the product with complex conjugation by purity. Twist by the Artin–Schreier sheaf of $`\mathrm e_p(cm)`$. It now has just break one at infinity and is tame at zero. Hence $`H_c^2`$ vanishes by duality and the absence of invariants at infinity in the dual, and $`H_c^0`$ vanishes by lissity on the open curve. Grothendieck–Ogg–Shafarevich on the multiplicative group gives dimension nine for $`H_c^1`$. The trace formula and Deligne's weight bound give (4). One can use the direct bound for $`p=2,3`$. Only this fixed-rank input is needed from the theory of trace functions.

For squarefree $`q`$, put $`K_q^*(t)=\prod_{p\mid q}K_p(c_p t)`$ on units with arbitrary fixed local units $`c_p`$ and set it to zero on nonunits. By the Chinese remainder theorem, (4) and Fourier completion on an interval $`I_0`$ of length at most $`q`$, for units $`s_1,s_2`$,
```math
\left|\sum_{m\in I_0}K_q^*(ms_1)\overline{K_q^*(ms_2)}\right|
          \ll_\epsilon q^{1/2+\epsilon}(q,s_1-s_2)^{1/2}.            \tag{5}
```
At primes dividing the difference we use $`9p`$, and the loss $`9^{\omega(q)}\log(2q)`$ is absorbed by the small power. Here $`\omega(q)`$ counts distinct prime divisors.

For $`1\le M,T'<q\ll X`$, and divisor-bounded coefficients, this gives
```math
\left|\sum_{m\le M,t\le T'}\alpha_m\beta_t K_q^*(mt)\right|
         \ll_\epsilon X^\epsilon M T'
                   \big((T')^{-1/2}+q^{1/4}M^{-1/2}\big).           \tag{6}
```
Apply Cauchy–Schwarz in $`m`$, expanding the second moment in $`t`$ after discarding nonunits. The diagonal costs $`O_\epsilon(X^\epsilon M T')`$. Off the diagonal use (5) with
$`\sum_{1\le h\le T'} (q,h)^{1/2}\le T'\tau(q)`$.
This argument permits arbitrary interval or congruence restrictions folded into the separate coefficients.

## 5. The three smooth factors

Write $`m=m_0 x_1x_2x_3`$, $`x_i\asymp A_i`$ where
```math
X^{1/3-\delta}\le A_i\le X^{1/3+\delta},\qquad
     m_0 A_1 A_2 A_3\asymp X.
```
In (3) restrict to $`(d,3)=1`$ and factor $`d=bq`$ uniquely by putting in $`b`$ all prime powers from primes dividing $`nD`$, and every remaining prime power with exponent at least two. Then $`q`$ is squarefree and coprime to $`3nDb`$. We may discard $`b>L^{B_2}`$ with arbitrary logarithmic saving by choosing $`B_2`$ sufficiently large. Indeed the possible $`b`$'s satisfy $`\sum b^{-3/4}<\infty`$ by the Euler product. The number of $`m\ll X`$, $`m>n`$, with $`b\mid m-n`$ for some such large $`b`$ is $`O(X L^{-B_2/4})`$. Apply Cauchy–Schwarz with the divisor moment bound of §1 to the total absolute coefficients there.

For each fixed $`k,b,m_0`$, sort the three variables into classes $`x_i\equiv u_i\bmod s`$ with $`s=D3^{k+1} b`$, a logarithmic-size modulus. These classes determine the congruence in (3), $`Db\mid m-n`$, and the original periodic conditions. We need only $`q`$ prime to $`m_0`$ since $`(q,n)=1`$. The remaining congruence is
```math
x_1x_2x_3\equiv a=n\overline{m_0}\pmod q,
                   \qquad q>Y/b,\quad q\ll\sqrt X .
```
Hereafter fix compatible $`u_i`$. Write the smooth weight, including the cutoff $`V_0`$ and the possible logarithm, as $`W_q(x_1/A_1,x_2/A_2,x_3/A_3)`$. On a fixed compact box away from zero it has derivatives of each fixed order bounded by powers of $`L`$ depending on that order and the smoothing in §1. This follows also for the coupled cutoff since $`m\asymp X`$. Its zeroth Fourier coefficient as a function of real $`q>0`$ has total variation bounded by a fixed logarithmic power, directly by integration in the three real variables and the bounded variation of $`V_0`$.

### Poisson summation

Up to the outside factor $`2\chi(bq)`$, the sum at the fixed classes equals
```math
\frac{A_1 A_2 A_3}{(qs)^3}
       \sum_{\mathbf h\in\mathbf Z^3}
       \widehat W_q\left(\frac{h_1A_1}{qs},
                         \frac{h_2A_2}{qs},\frac{h_3A_3}{qs}\right)
       \mathrm e_s(\bar q\,\mathbf h\cdot\mathbf u)
       S_q(\mathbf h),                                             \tag{7}
```
where the Fourier transform uses the negative exponential and
```math
S_q(\mathbf h)=
          \sum_{v_1v_2v_3=a\bmod q}
                     \mathrm e_q(\bar s\,\mathbf h\cdot\mathbf v).
```
The expression $`\bar q`$ in (7) is taken modulo $`s`$. Set
```math
\epsilon_0=10^{-7},\qquad
          H_i=X^{\epsilon_0} q s/A_i .
```
By integration by parts we may truncate at $`|h_i|\le H_i`$ with an error smaller than any prescribed power of $`X^{-1}`$. All moduli and lengths are polynomially bounded. The mixed derivatives of the Fourier transform through first order in each variable are bounded by a fixed power of $`L`$, by the compact support. In applying partial summation to rectangular sums we therefore lose at most $`X^{3\epsilon_0}L^{O(1)}`$, from the three scaled side lengths.

At $`\mathbf h=0`$, $`S_q(0)=\varphi(q)^2`$. The required cancellation here is elementary. For $`F=3nDbm_0`$ and $`R\ge1`$,
```math
\sum_{\substack{q>R\\(q,F)=1}}
             \chi(q)\mu^2(q)\frac{\varphi(q)^2}{q^3}
                          \ll \tau(F)R^{-1/4}.                      \tag{8}
```
To see this, factor $`L(1+z,\chi)`$ out of the Dirichlet series of these coefficients before the tail restriction, where $`z`$ denotes the complex variable. The remaining Euler factors at $`p\nmid F`$ are
```math
(1-\chi(p)p^{-1-z})
      (1+\chi(p)(1-1/p)^2p^{-1-z}).
```
At $`p\mid F`$ only the first factor occurs. The resulting coefficients $`g(d)`$ have $`\sum_d|g(d)|d^{1/4}\ll\tau(F)`$, by absolute convergence at $`\Re z=-1/4`$. Convolve with $`\chi(t)/t`$ and use $`\sum_{t>R/d}\chi(t)/t\ll\min(1,d/R)`$ to get (8), also justifying the ordinary limit by the same bound. Partial summation against $`\widehat W_q(0)`$ and $`R=Y/b`$ saves any prescribed logarithmic power by increasing $`B_1`$ after $`B_2`$. In (7) the factor $`s^{-3}`$ covers all residue triples.

### Nonzero frequencies

At a prime dividing $`q`$, if all three frequencies are local units, the local factor of $`S_q`$ is $`pK_p(c_p h_1h_2h_3)`$ for a unit $`c_p`$ depending on $`a,s,q,p`$, by scaling two summation variables. If exactly one, two or three frequencies vanish locally, the factors are respectively $`1,-(p-1),(p-1)^2`$. Thus
```math
|S_q(\mathbf h)|\le 3^{\omega(q)} q\,
                                       (h_1,h_2,h_3,q).             \tag{9}
```
For any nonempty set $`U`$ of indices of nonzero integer frequencies, the sum of the gcd in (9) over these frequencies is at most $`2^{|U|}\tau(q)\prod_{i\in U}H_i`$. Indeed expand by divisors of $`q`$ and use the bound $`2H_i/d`$ for the count of nonzero multiples of $`d`$.

Consequently the costs, before summing $`m_0`$ and allowing fixed logarithmic factors, are bounded as follows.
* For $`|U|=1`$, the estimate is $`X^{2/3+0.01}/m_0`$, using $`\sum_{q\ll\sqrt X}q^{-1}\ll L`$.
* For $`|U|=2`$, it is $`X^{5/6+0.01}/m_0`$, using $`\sum_{q\ll\sqrt X}1\ll\sqrt X`$.
* For $`|U|=3,\ q\le X^{0.49}`$, it is $`X^{0.981}/m_0`$, using $`\sum_{q\le X^{0.49}}q\ll X^{0.98}`$ and $`m_0=X^{o(1)}`$.

It remains to treat $`q>X^{0.49}`$ with all three frequencies nonzero. In particular $`X^{0.15}\le H_i\le X^{0.18}`$. Put $`e=(h_1h_2h_3,q)`$, $`\rho=10^{-4}`$. For $`e>X^\rho`$, some $`(h_i,q)>X^{\rho/3}`$. By divisor summation this reduces the count for that coordinate by a factor $`O(\tau(q)X^{-\rho/3})`$. Bound the gcd in (9) by $`(h_j,q)`$ for another coordinate $`j\ne i`$, which costs at most a further divisor factor on average. Hence the contribution for each such $`q`$ is
```math
\ll q X^{3\epsilon_0-\rho/3+o(1)}
```
after multiplying by the prefactor in (7).

For $`e\le X^\rho`$, fix $`e\mid q`$ and the three residue classes modulo $`e`$, requiring $`e\mid h_1h_2h_3`$. On $`q'=q/e`$ impose coprimality on each coordinate separately. The factor of the complete sum from $`e`$ is constant on these classes and at most $`e^2`$ in absolute value. The complementary factor is
```math
q' K_{q'}^*(h_1h_2h_3).
```
After partial summation and fixing the signs, the additive phase in (7) and the restrictions on individual coordinates separate. In (6) use
```math
m=|h_1 h_2|,\quad t=|h_3|,\quad M=H_1H_2,\quad T'=H_3.
```
The coefficient of $`m`$ is bounded by $`\tau(m)`$. Here $`q'\ge X^{0.4899}`$, and $`M,T'<q'`$. Since $`M\ge X^{0.30}`$ and $`T'\ge X^{0.15}`$,
```math
(T')^{-1/2}+(q')^{1/4}M^{-1/2}\ll X^{-0.025}.
```
Summing the at most $`e^3`$ triples of classes and the divisors $`e`$, the resulting cost per $`q`$ including the prefactor in (7) is
```math
\ll q X^{6\epsilon_0+4\rho-0.025+o(1)} .
```
This uses $`A_1 A_2 A_3 H_1 H_2 H_3/(qs)^3=X^{3\epsilon_0}`$. Both last estimates save a fixed power upon summation over $`q\ll\sqrt X`$, even after the logarithmic-size factors and classes have been restored. All small powers implicit in $`o(1)`$ may be replaced throughout by arbitrarily small fixed positive powers.

## 6. Uniformity and the Green series

Here is an order for choosing the logarithmic exponents. First fix $`A`$, then $`K,K'`$ for the partitions and smoothings. Increase the target saving per retained box to cover their number and the fixed logarithmic factors of the weights. Choose $`B`$ for the exceptional 3-powers, then $`B_2`$ for the exceptional squarefull parts. Choose $`B_1`$ sufficiently large for the main-term truncation, the zero frequencies in §§3 and 5 and the short-factor proposition. Finally choose $`C`$ large enough for that proposition. These choices do not require a later increase of $`B_1`$. In §3 the cofactor is summed with divisor weights by the usual moments. In §5 the absolute coefficient of $`m_0`$ is bounded by a fixed divisor power times a fixed power of $`L`$, independently of $`C`$. Its sum with the factor $`1/m_0`$ costs at most a fixed logarithmic power and a power of $`\log L`$, and $`\tau(m_0)=L^{o(1)}`$ uniformly for $`m_0\ll L^{22C+O(1)}`$. Any fixed power saving in $`X`$ absorbs even the trivial count of the $`m_0`$'s. The finite-field estimates are uniform in all local units and have no dependence on the auxiliary level. This proves (1).

Applying §§3–4 of [`marked-shifts.md`](marked-shifts.md), for every fixed $`n>0`$ the identity from [`marked-green.md`](marked-green.md) becomes
```math
H_n=g_n-\sum_h\lambda_h G_h,\qquad
       \mathcal T(H)=\frac{Z}{192}\frac{L''(E,1)}{2\Omega}.
```
Here $`Z`$ again denotes the product of the four auxiliary point counts in [`marked-green.md`](marked-green.md). The higher prime powers converge absolutely, and the inert primes can be taken in ordinary increasing order. This uses no unproved uniform distribution estimate beyond the named inputs of these notes. The constants may depend on the Fourier index. The functional $`\mathcal T`$ uses only finitely many such indices.

This establishes the interchange with the individual archimedean Green pairings. To identify the result with the desired real regulator one still needs a global arithmetic comparison. In particular the argument here does not show that $`g_n`$ equals a finite intersection pairing on the same integral models, or identify the projection of the resulting family of pairings with $`\det(H(P_i,P_j))`$.
