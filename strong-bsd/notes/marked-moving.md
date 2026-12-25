# The moving positive-definite counts and their prime cutoffs

Keep [`marked-local.md`](marked-local.md). We analyze the ordinary logarithm terms of [`marked-spectrum.md`](marked-spectrum.md) (2) before applying the finite functional $`T_B`$. They need not converge separately with a prime cutoff. We determine a periodic correction to that cutoff and prove convergence in two other prescriptions. The input estimates are those of [`marked-shifts.md`](marked-shifts.md), [`marked-dispersion.md`](marked-dispersion.md), [`marked-variance.md`](marked-variance.md) and [`marked-three.md`](marked-three.md). We include the changes needed for a shift as large as the product of the two variables.

Fix $`p\in\{2,5,17\}`$, $`r=v_p(N)`$, $`M=N/p^r`$. Thus $`3\nmid M,\ p\nmid M,\ \chi(M)=1`$. Write
```math
a(j)=\sum_{d\mid b_0} A_d\, r_K(j/d),\qquad
        b(j)=\sum_{d\mid b_0} B_d\, r_K(j/(Md)),\qquad
        r_K(m)=\sum_{d\mid m}\chi(d).
```
Here $`A_d,B_d`$ are the coefficients of $`\mathcal A,\mathcal B`$, and $`r_K`$ is zero off the positive integers. In this note $`b(j)`$ uses $`M`$ in place of $`N`$. For $`h>B`$ inert, $`h\nmid L`$, the holomorphic products in [`marked-local.md`](marked-local.md) have coefficients
```math
\begin{aligned}
        Z^1_{h,p}(X)&=\sum_{j>0} a(j)b(X-hj),\\
        Z^2_{h,p}(X)&=\sum_{j>0} b(j)a(X-hj).
 \end{aligned}
```
Fix an integer $`n_0>0`$. Put $`X_k=n_0 p^k,\ i(k)=1+(k\bmod2)`$, and define
```math
S_k(Y)=\sum_{\substack{B<h\le Y\\ h\ {\rm inert\ prime}\\
                                                  h\nmid L}}
                           \log h\, Z^{i(k)}_{h,p}(X_k).
```
The sum $`S_k(\infty)`$ is finite. Our first claim is that there are explicitly given continuous functions $`f_0,f_1`$, supported on $`[0,1]`$, with
```math
f_\epsilon(x)=O(\sqrt x),\qquad
              \int_0^\infty f_\epsilon(x)\frac{dx}{x}=0 ,
```
such that for every $`A>0`$, uniformly in $`Y\ge0`$, as $`k\to\infty`$,
```math
S_k(Y)=\tfrac12 X_k f_{k\bmod2}(Y/X_k)
                          +O_A\big(X_k(\log X_k)^{-A}\big).          \tag{1}
```
The constants may depend on the fixed $`n_0,p`$ and the fixed levels. The factor $`1/2`$ is the inert prime density. Sections 1–4 prove (1), and §5 applies it to the sum with the $`p^{-k}`$ factor in [`marked-local.md`](marked-local.md).

## 1. The two density functions

For $`\epsilon\in\{0,1\}`$ put $`N_\epsilon=n_0 p^\epsilon`$. Define
```math
\begin{aligned}
    \Delta_\epsilon(j)&=
        \Pr_{u\in\mathbb Z_3^\times,\ u\equiv-1\bmod3}
          \left\{(N_\epsilon-ju)\,3^{-v_3(N_\epsilon-ju)}
                                                    \equiv1\bmod3\right\}.
 \end{aligned}
```
All probabilities use normalized Haar measure on the indicated domain. For $`\ell\ne3,p`$, put
```math
\rho_{j,\ell}(t)=
      \Pr_{u\in\mathbb Z_\ell^\times}\{v_\ell(n_0-ju)\ge t\},
          \qquad E_{j,\ell}(d)=\sum_{t\ge0}\chi(\ell)^t\rho_{j,\ell}(d+t).
```
The event of an exact local zero in these formulas may be ignored. Use for $`D\mid Mb_0`$
```math
\begin{aligned}
     R^\epsilon_{j,D}
       &=2\Delta_\epsilon(j)\,\mathbf1_{2\mid v_p(j)}
                   \prod_{\ell\ne3,p} E_{j,\ell}(v_\ell(D)),\\
     c_0(j)&=a(j)\sum_{d\mid b_0} B_d R^0_{j,Md},\\
     c_1(j)&=b(j)\sum_{d\mid b_0} A_d R^1_{j,d}.
 \end{aligned}                                                       \tag{2}
```
These are the densities for $`X_k-hj`$ in the range $`j\le X_k^{3/4}`$ for all sufficiently large $`k`$. At $`\ell\ne3,p`$ the local law uses only $`v_\ell(X_k)=v_\ell(n_0)`$. At $`p`$ we have $`v_p(X_k)>v_p(j)`$, so the divisor density is the alternating sum through $`v_p(j)`$, giving the indicator. At 3 all the dilates $`D`$ have unit class one. The 3-free part of $`X_k`$ has the same sign as that of $`N_\epsilon`$ for $`\epsilon=k\bmod2`$. Multiplication of the Haar variable by a unit congruent to one modulo 3 preserves its law. On either unshifted support the 3-free part of $`j`$ is one modulo 3, so $`\Delta_\epsilon(j)`$ depends just on $`v_3(j)`$.

As in [`marked-shifts.md`](marked-shifts.md) §3, each Dirichlet series $`\sum_j c_\epsilon(j)j^{-s}`$ is $`\zeta(s)L(\chi,s)`$ times a Dirichlet series absolutely convergent in $`\Re s>0`$ with at least four zeros counted with multiplicity at $`s=1`$. To verify the changes, at $`p`$ the local series is $`1/(1-p^{-2s})`$ since $`r_K(p^w)=\mathbf1_{2\mid w}`$. At the split primes $`l\mid b_0`$ the two types of factor are still
```math
\frac{1-lz}{(1-z)^2},\qquad
      \frac{1-lz}{(1-z)^2}
            \left(1-\frac l{l-1} z^{v_l(n_0)}(1-z/l)\right),
                          \quad z=l^{-s}.
```
Both have a zero at one. The remaining exceptional local series at primes dividing $`3Mn_0`$ converge absolutely in $`\Re s>0`$. The other primes give exactly the ordinary factors of [`marked-shifts.md`](marked-shifts.md). The series and the products of constants are interpreted there by increasing prime order. In particular $`c_\epsilon(j)`$ is bounded by a fixed divisor power with a fixed implied constant. The same convolution with the hexagonal disk count gives
```math
\sum_{j\le J}c_\epsilon(j)=O(\sqrt J),\qquad
      \sum_{j\ge1}\frac{c_\epsilon(j)}j=
         \sum_{j\ge1}\frac{c_\epsilon(j)\log j}j=0 .                \tag{3}
```

Take
```math
f_\epsilon(x)=
                    \sum_{j\ge1} c_\epsilon(j)\min(x,1/j),
                          \quad x>0,\qquad f_\epsilon(0)=0 .
```
Partial summation in (3) gives the support and square-root bound of (1). Away from $`x=1/j`$, the derivative is $`\sum_{j<1/x} c_\epsilon(j)`$ and is $`O(x^{-1/2})`$. At a breakpoint its right derivative minus left derivative is $`-c_\epsilon(j)`$. The mean in (1) follows by integrating on $`0<x<1`$, where the integral for the individual minimum against $`dx/x`$ is $`(1+\log j)/j`$. For justification with cutoff $`j\le J`$, the integrated error above $`1/J`$ is $`O(J^{-1/2}\log J)`$ by (3). Below $`1/J`$ use the square-root bound and the partial sum estimate for the finite sum.

## 2. Short factors with a moving shift

We give the needed change in the variance proof in detail. In this and the following sections $`X=X_k`$, $`\mathcal L=\log X`$. For fixed $`D\mid M b_0`$ use
```math
\begin{aligned}
       R_X(z)&=r_K((X-z)/D),\\
       P_X(z)&=2\sum_{3^a\le\mathcal L^{B_1'}}
           \mathbf1_{X-z\equiv D3^a\bmod D3^{a+1}}
                           \sum_{d\le\mathcal L^{B_2'},\ Dd\mid X-z}
                                                          \chi(d),\\
       T_X(z)&=R_X(z)-P_X(z).
 \end{aligned}
```
All functions are zero for $`z\ge X`$. Negative integers $`z`$ are allowed. The exponents $`B_1',B_2'`$ play the roles of $`B,B_1`$ of [`marked-variance.md`](marked-variance.md).

For fixed $`A,C_0,\delta>0`$, $`V\in[\mathcal L^C,X^{1/3-\delta}]`$, and arbitrary coefficients bounded by $`\mathcal L^{C_0}`$ times the $`C_0`$-th power of the divisor function, one has
```math
\sum_{1\le m\le 2X/V}\sum_{v\asymp V}
                       \alpha_m\beta_v T_X(mv)
                             \ll X\mathcal L^{-A}.                 \tag{4}
```
Here $`v\asymp V`$ means $`V\le v\le2V`$. The cutoff exponents are chosen successively large in the order $`B_1',B_2',C`$.

Indeed put $`U_0=X/V,\ U_1=X^{10}`$,
```math
W(t)=\int_1^2 e^{-4\pi y t}\,dy,\qquad
      \mathcal V(U;\beta)=
           \sum_{m\in\mathbb Z} W(-m/U)
                    \left|\sum_{v\asymp V}\beta_v T_X(mv)\right|^2 .
```
The positive $`m`$ terms die for $`m\ge U_0`$, and the negative ones have exponential decay. We prove for any prescribed $`A'>0`$
```math
\mathcal V(U_0;\beta)\ll U_0 V^2\mathcal L^{-A'} .   \tag{5}
```
This suffices by Cauchy–Schwarz.

For either $`U`$ we may remove $`m=0`$ and slopes with $`(v,X)>\mathcal L^{C_1}`$ at acceptable cost in (5), or its version with $`U=U_1`$. The zero term is $`O(V^2\mathcal L^{O(1)})`$, since $`\tau(X)=O(\mathcal L)`$. The discarded slopes have relative density $`O_{n_0}(\mathcal L^{-C_1})`$ by their large $`p`$-power divisor. To bound their contribution use the divisor moment estimate of [`marked-variance.md`](marked-variance.md) §2 with $`z=mv\ne0`$, grouping by $`z`$. In $`|m|\le A_0 U`$, $`A_0\ge1`$, the positive integer $`X-z`$ is $`O(A_0UV)`$ whenever it contributes, with at most $`\tau(|z|)`$ representations and divisor-bounded weights. The positive-side weight is bounded since $`m<U_0\le U`$. Dyadic intervals give a convergent bound on the negative side. Cauchy–Schwarz and $`C_1`$ sufficiently large give the claim. Likewise in the expanded variance one can omit the diagonal and pairs with $`(v_1,v_2)>\mathcal L^{C_2}`$, using the pair count of [`marked-variance.md`](marked-variance.md) §3. Take $`C`$ sufficiently large after $`C_1,C_2`$. All these estimates hold for every additional restriction of the slope coefficients to a prefix $`v\le t`$.

### The long length

At $`U=U_1`$ the variance is $`\ll U_1 V^2\mathcal L^{-A'}`$, uniformly for these prefixes. Here are the changes in [`marked-variance.md`](marked-variance.md) §2. We can restrict to $`m<0`$ and
$`U_1\mathcal L^{-C_3}\le -m\le U_1\mathcal L^{C_3}`$.
The short tail follows by the preceding grouping with $`X\ll U_1\mathcal L^{-C_3} V`$ for large $`X`$. Choose $`C_3`$ sufficiently large. The upper tail is exponential. The exceptional 3-powers are bounded as before since $`X-z`$ now has the same size as $`|z|`$. For $`-m=b+D3^{a+1}t`$, the shifted linear expressions are $`3v t+c_v,\ c_v=(X+bv)/(D3^a)`$, with $`c_v\equiv1\bmod3`$. The common divisor $`\nu`$ of the divisor of this expression with $`3v`$ divides $`(v,X)`$, hence is of logarithmic size. The reduced slopes obey
```math
A_v=3v/\nu,\quad B_v=c_v/\nu,\qquad
     (A_v,B_v)\le(v,X),\quad |B_v|/A_v\ll 1+X/V .
```
The determinant of two distinct reduced expressions with the same $`\nu`$ is nonzero and divides $`3X(v_1-v_2)`$. Its divisor count costs at most an extra $`O(\mathcal L)`$ compared with fixed shift. In the reciprocal phase (6) of [`marked-dispersion.md`](marked-dispersion.md) the scaled derivative of the nonoscillatory factor is bounded by a small power of $`X`$ times $`(1+X/V)/T`$, where $`T`$ is the long dyadic length divided by $`D3^{a+1}`$. This tends to zero. All losses from $`\nu`$ and the common divisors in the Weil bound are fixed logarithmic powers. Thus (5) of [`marked-dispersion.md`](marked-dispersion.md) applies with the same three terms up to these powers. Its last term still saves a fixed power since the long variable is $`X^{10}`$ up to logarithmic factors and $`V\le X^{1/3}`$. As in that proof the other terms save by $`d>\mathcal L^{B_2'}`$ and $`V\ge\mathcal L^C`$. This proves the long-length bound.

### The two-slope comparison

Put
```math
\mathfrak B(x)=\int_{-\infty}^x W(-t)\,dt
                    =\frac1{4\pi}\int_1^2 e^{4\pi y x}\,\frac{dy}y .
```
For each retained pair $`v_1=d u,\ v_2=d v,\ (u,v)=1`$, we claim
```math
\begin{aligned}
 &\frac1U\sum_{m\in\mathbb Z} W(-m/U) T_X(mv_1) T_X(mv_2)\\
 &\qquad=C(v_1,v_2)\mathfrak B\left(\frac{X}{U\max(v_1,v_2)}\right)
                                               +O(X^{-\eta}),       \tag{6}
 \end{aligned}
```
at both lengths for some fixed $`\eta>0`$. Here $`C(v_1,v_2)`$ can depend on $`X`$ and the cutoffs, is $`O_\epsilon(X^\epsilon)`$ and is independent of $`U`$. Restore the harmless $`m=0`$ term when evaluating individual pair sums.

For $`R_X R_X`$, replace the theta projector of [`marked-variance.md`](marked-variance.md) §3 by the frequencies $`j\equiv X\bmod d`$, at the same level $`L_d=3D d^2`$. In the notation there,
```math
\begin{aligned}
   F(z)&=y\Theta_d(vz)\overline{\Theta_d(uz)},\qquad
                      k'=X(v-u),\\
   F_{k'}(y)&= y e^{-2\pi X(u+v)y}
          \sum_{m\in\mathbb Z} R_X(mv_1)R_X(mv_2)
                                      e^{4\pi d u v m y}.          \tag{7}
 \end{aligned}
```
Indeed if the integer frequencies are $`a,b`$, their equation is $`v(a-X)=u(b-X)`$, so $`a=X-du m,\ b=X-dv m`$ by the residue conditions. Zero indices are excluded since neither slope divides $`X`$, by the screen on $`(v_i,X)`$ and the lower bound on $`V`$.

The uniform remainder norm of [`marked-variance.md`](marked-variance.md) §4 is unchanged. The projection phases have absolute value one. The bound on the Ramanujan sums in §5 and the incomplete Poincaré norm in §6 there now use
```math
(uv,k')=(uv,X)\le (v_1,X)(v_2,X)\le\mathcal L^{2C_1}.
```
The frequency and all divisors in the proof have polynomial size in $`X`$. For the removed growth $`E`$, retain the full Fourier transform of $`1/(1+t^2)`$ instead of expanding its exponential. The estimate corresponding to (8) of that note is
```math
E_{k'}(y)=\mathfrak m\, e^{-2\pi |k'| y}
               +O_\epsilon\left(
                 \frac{X^\epsilon}{uv}\sqrt y\log(2/y)\right)
             \quad\left(y\asymp\frac1{duvU}\right).
```
Here $`\mathfrak m\ll_\epsilon X^\epsilon/(uv)`$ is the absolutely convergent coefficient of that note with the present $`k'`$ and theta projector. The truncation of the transform costs $`O(c\sqrt y)`$ at a denominator $`c`$ as before, independently of the frequency.

Take $`Y_0=1/(d u v U)`$. In the integral of (7) on $`[Y_0,2Y_0]`$ multiply by $`e^{2\pi X(u+v)y}y/Y_0`$ with measure $`dy/y^2`$. The multiplier is bounded by a constant as $`X/(UV)\le1`$. The remainder therefore costs
```math
O_\epsilon\left(X^\epsilon
                    \left(U^{1/2}V+U^{3/4}V^{1/2}\right)\right)
```
before division by $`U`$, by the same incomplete Poincaré and norm estimates. In the main term $`u+v-|u-v|=2\min(u,v)`$. Its contribution after division by $`U`$ is
```math
4\pi d u v\,\mathfrak m\,
                \mathfrak B\left(\frac{X}{U\max(v_1,v_2)}\right).
```
This gives (6) for $`R_X R_X`$ since both relative errors save powers of $`X`$ by $`V\le X^{1/3-\delta}`$.

For $`P_X P_X`$ combine congruence indicators on $`m`$ as in [`marked-variance.md`](marked-variance.md) §7, retaining the common upper bound $`m<X/\max(v_1,v_2)`$. The weighted progression count is $`U\mathfrak B(X/(U\max(v_1,v_2)))`$ times its density, with error $`O(1)`$ by bounded variation. For a mixed pair take a single congruence $`m\equiv a\bmod q`$ from the $`P_X`$ factor, $`q`$ of logarithmic size, and write $`m=(X-D\,\mathrm N(x))/v_i`$ for the $`R_X`$ factor. Count hexagonal vectors $`x`$ divided by six with
```math
D\,\mathrm N(x)\equiv X-a v_i\bmod qv_i,\qquad
       \frac{X-D\,\mathrm N(x)}{v_i}<\frac{X}{\max(v_1,v_2)} .
```
The uniform norm-fiber bound in §7 there applies to any target, including zero. The weight is $`W((D\,\mathrm N(x)-X)/(Uv_i))`$. The plane integral in the variable $`\mathrm N(x)`$ gives a constant times $`Uv_i\mathfrak B(X/(U\max(v_1,v_2)))`$, by radial integration with the displayed cutoff. The same boundary-square estimate applies to the disk complement as to the disk. Indeed the cutoff radius is $`O(\sqrt{Uv_i})`$, the weight is uniformly bounded there and has a decreasing exponential tail on the squared-radius scale $`Uv_i`$. The total error before division by $`U`$ is $`O_\epsilon(X^\epsilon (V+\sqrt{UV}))`$, including the logarithmic number of classes. This gives (6) also for the small-divisor terms.

### Transport by positive weights

At $`U_1`$ we may replace the $`\mathfrak B`$ factor in (6) by $`\mathfrak B(0)>0`$ with a power-saving error. At $`U_0`$ use
```math
\mathfrak B\left(\frac{V}{\max(v_1,v_2)}\right)
      =\mathfrak B(1/2)+\int_V^{2V}
             \mathbf1_{v_1,v_2\le t}\,\frac{V}{t^2}\mathfrak B'(V/t)\,dt .
```
The weights are positive and have bounded total mass. Thus the sum over the retained pairs with the factor at $`U_0`$ is a bounded combination of such sums at $`U_1`$, with the coefficients additionally restricted to prefixes. The pairwise errors of (6), summed with the coefficient weights, remain a power saving relative to $`V^2`$. Restoring the omitted pairs at both ends costs at most $`O(V^2\mathcal L^{-A'})`$, uniformly in these prefixes. By the long-length estimate this proves (5) and hence (4).

## 3. Uniform prime averaging away from the two ends

It remains to pass from (4) to primes. We detail the dependence on the large shift. For either of the ordered products in §1 we need to average
```math
\log h\, r_K(j/c) R_X(hj)
```
on inert primes $`h>X^{1/4}`$, with $`c,D`$ fixed dilates from the opposite lists. The range is $`hj<X`$, $`h\le Y`$. For every fixed saving we may discard
```math
hj<X\mathcal L^{-F},\qquad
                       X-hj<X\mathcal L^{-F}                       \tag{8}
```
with $`F`$ sufficiently large, by grouping at $`z=hj`$ and Cauchy–Schwarz with the divisor moments at $`z`$ and $`X-z`$. This applies both to the actual weights and the proposed main term of (2), also with real integration in the $`h`$ variable there. Indeed for the continuous term at each $`j`$ the two discarded intervals have combined length at most $`2X\mathcal L^{-F}/j`$. The resulting total loss is $`O(X\mathcal L^{-F+O(1)})`$.

For $`P_X`$ on this prime range the conditional unit probabilities follow from Siegel–Walfisz for moduli of logarithmic size. For fixed $`j`$ the prime interval has upper bound $`X/j\ge X^{1/4}`$, and the error can be bounded by $`O_A((X/j)\mathcal L^{-A})`$ after any fixed logarithmic number of classes. The conditional normalizing density for the inert primes is $`1/2`$. In completing the 3-power sum the valuation of $`X`$ at 3 is fixed. The $`d`$-tail estimate (2) of [`marked-dispersion.md`](marked-dispersion.md) now costs
```math
\ll (\mathcal L^{B_2'})^{-1/2}
                                   \tau(j) p^{v_p(j)/2}
```
up to fixed factors. Indeed at $`p`$ the local sum is truncated at $`v_p(j)`$, so its coefficient absolute sum at $`-1/2`$ after removal of the character series is $`O(p^{v_p(j)/2})`$. All other primes have exactly the earlier bound since the valuations of $`X`$ there are fixed. This extra factor is harmless on summing with the weight $`\tau(j)^{O(1)}/j`$, by the convergence of $`\sum_{a\ge0}(1+a)^C p^{-a/2}`$ for fixed $`C`$. This proves the prescribed main term to arbitrary logarithmic accuracy.

### The residual $`T_X`$

We give the details to verify that the estimates of [`marked-three.md`](marked-three.md) remain uniform for (8). The target is an error $`O_A(X\mathcal L^{-A})`$. Split $`h,j`$ into dyadic intervals with $`h\ge X^{1/4}`$, $`j\le X^{3/4}`$ and $`X\mathcal L^{-F}\ll hj<X`$ on the retained region. Replace the prime weight by $`\Lambda`$ in the residue class. Prime powers of exponent at least two cost $`O_\epsilon(X^{7/8+\epsilon})`$ by summing $`X/h`$ over them. Use the ten-fold Heath–Brown identity of [`marked-three.md`](marked-three.md) §1 at the current prime scale, and open $`j=cuv`$ as there. We give the precise uniformity changes to the three factor ranges.

* The total number of factors is still at most 22. Use the small relative boxes and smoothings of that note. The additional boundaries $`hj`$ in (8) cost $`O(X\mathcal L^{-K+O(1)})`$ in number before divisor weights, for relative box width $`\mathcal L^{-K}`$, by the count of pairs near the two endpoints. Choose $`K`$ sufficiently large after $`F`$. Cauchy–Schwarz with the same divisor moments then covers the boundary weights. At smoothings near the retained edges the lower bounds for $`hj,X-hj`$ hold up to fixed factors. Thus all derivatives of the scaled complementary cutoff are bounded by fixed powers of $`\mathcal L`$.
* For a factor of length $`V`$ between $`\mathcal L^C`$ and $`X^{1/3-\delta}`$, take $`\delta=1/1000`$ as there, and apply (4) since the complementary integer is $`\le 2X/V`$. Restrictions on the factors have been separated. Use a sufficiently large logarithmic saving per box to pay for their count.
* In the other two ranges discard large 3-powers as in [`marked-three.md`](marked-three.md), since the progression $`z\equiv X\bmod 3^a`$ has the same counting bound. Also discard $`(z,X)>\mathcal L^{C_4}`$, with $`C_4`$ sufficiently large, using the exceptional $`p`$-power progression and the fixed divisor moments. For use in sums with a long smooth factor it suffices to exclude the large gcd of the cofactor alone. For three smooth factors no such exclusion is needed. These choices avoid imposing any long extra restriction on the smooth variables. The complement of the small-divisor model is exactly (3) of that note with $`m-n`$ replaced by $`X-z`$, since $`X-z\gg X\mathcal L^{-F}`$.
* For a long smooth factor of length $`V\ge X^{1/3+\delta}`$, let $`m_1`$ be the cofactor. Then $`X\mathcal L^{-F}\ll m_1 V\ll X`$. In §3 of that note the reduced progression takes the form $`r'\mid A_1 t+B'_1`$, where $`A_1=3m_1/\nu`$, $`B'_1=(m_1 b-X)/(D3^a\nu)`$, and $`\nu\mid(m_1,X)`$ is of logarithmic size. The gcd of the reduced coefficients is also bounded by $`(m_1,X)`$. Thus $`A_1`$ is comparable to $`m_1`$ up to logarithmic factors. In the reciprocity step now $`|B'_1|/A_1\ll 1+X/m_1`$. On the truncated frequency range the scaled first derivative of the extra phase is bounded by $`X^\epsilon`$ times a logarithmic power, since the length of the progression parameter is $`V/(D3^{a+1})`$. The proof by partial summation and completion is therefore unchanged up to logarithmic factors and an arbitrarily small power. The two nonzero-frequency ratios are still bounded by $`X^{-3\delta/2}`$ and $`V^{-1/2}`$ up to these factors. The zero frequency uses only ordinary character cancellation, with the logarithmic-size gcd choices paid for before choosing $`B_2'`$.
* Otherwise there are exactly three smooth factors in the same window about $`X^{1/3}`$. The lower bound on their product times the cofactor differs from the previous proof by at most $`\mathcal L^F`$. In the notation of [`marked-three.md`](marked-three.md) §5 put all powers from the fixed primes of $`n_0 pD`$, and all prime powers of exponent at least two, in $`b`$. The estimate for large $`b`$ still follows from $`\sum b^{-3/4}<\infty`$ on this set and the bound $`X/b`$ on positive multiples of $`b`$ among $`X-z`$. For the remaining squarefree $`q`$ the unit class in the triple congruence is $`X\overline{m_0}\bmod q`$. Only coprimality to the fixed primes and to $`m_0`$ is needed. The zero-frequency estimate (8) there uses the fixed prime factors of $`n_0pD`$ in place of those of the shift. The smooth Fourier transform at zero has uniformly bounded variation up to logarithmic powers as a function of $`q`$, by the same integral argument. The nonzero-frequency proof depends only on the unit condition and the sizes of the three factors and $`q`$. All the fixed power savings there absorb the additional logarithmic factors.

Here the absolute powers of the divisor weights from the initial expansion are fixed. Choose the endpoint exponent $`F`$, the box and smoothing exponents, then the desired saving per box. The exceptional gcd and pair cutoffs of §2, the long-length tails and the cofactor gcd screen are fixed before $`B_1'`$. Choose $`B_1'`$ for the exceptional 3-powers, the squarefull cutoff for the three-factor case, $`B_2'`$ for the small-divisor tails and the zero frequencies, and finally $`C`$ for the short-factor estimate. The three-factor cofactor is still $`\mathcal L^{O(C)}`$, with bounded-power divisor coefficients, so the order of choices works as in [`marked-three.md`](marked-three.md) §6. This proves the required residual estimate.

## 4. The small primes and the continuous main term

The remaining $`h\le X^{1/4}`$, $`B<h,\ h\nmid L`$, can be bounded directly by holomorphicity. In the unnormalized area convention
```math
\|Z^i_{h,p}\|_2\ll_\epsilon h^\epsilon .
```
This is (3) of [`marked-shifts.md`](marked-shifts.md) applied with $`M`$ in place of $`N`$. Its proof uses absolute squares and the disjoint split-prime cusp supports, and gives the identical norm for the holomorphic product. For fixed index $`j>0`$ the coefficient functional on cusp forms has norm $`O_j(1)`$ independently of the level. This follows by integrating the square over $`0\le x\le1,\ 1\le y\le2`$, a strip contained up to the sides in a fundamental region. The prime $`p`$ is good for the level of $`Z^i_{h,p}`$. For a form $`F`$ there, at $`k\ge1`$,
```math
F(n_0 p^k)=(T_{p^k}F)(n_0)
                                -p(T_{p^{k-1}}F)(n_0/p).
```
This follows by the coefficient identity in [`marked-local.md`](marked-local.md) §2. The second term is omitted if $`p\nmid n_0`$. The good-prime operator norm gives $`|Z^i_{h,p}(X)|\ll_\epsilon X^{1/2+\epsilon}h^\epsilon`$. Thus this prime range contributes $`O_\epsilon(X^{3/4+\epsilon})`$ even with its logarithmic weights.

For the continuous term found in §3 we may sum $`j`$ over all positive integers if we keep the restriction $`h>X^{1/4}`$, since $`hj<X`$. Restore the two deleted end intervals of (8). Integrating in the real $`h`$-variable with that lower bound and upper bound $`Y`$, for $`Y>X^{1/4}`$, gives
```math
\frac X2
           \left(f_{k\bmod2}(Y/X)-f_{k\bmod2}(X^{-3/4})\right).
```
This follows directly from the minimum formula in §1, and the difference involves only finitely many $`j`$. The second term is $`O(X^{5/8})`$. If $`Y\le X^{1/4}`$, the proposed main term is itself $`O(X^{5/8})`$. This finishes (1).

## 5. Two summation orders and a periodic correction

For fixed $`n_0,p`$ define
```math
S(Y)=\sum_{k\ge0} p^{-k} S_k(Y),\qquad
      S_*=\sum_{k\ge0} p^{-k} S_k(\infty).
```
For each finite $`Y`$ the first sum converges absolutely by the holomorphic coefficient bound of §4. The second converges absolutely as a series in $`k`$ by (1) and $`f_\epsilon(\infty)=0`$, with the sum over $`h`$ taken first at every $`k`$. There is a continuous function of $`Y>0`$
```math
\mathcal P(Y)=
                \frac{n_0}{2}\sum_{k\in\mathbb Z}
                  f_{k\bmod2}\left(\frac{Y}{n_0 p^k}\right)
```
with period $`2\log p`$ in $`\log Y`$, and for every $`A>0`$
```math
S(Y)=S_*+\mathcal P(Y)
                               +O_A((\log Y)^{-A})\qquad(Y\to\infty).
                                                                        \tag{9}
```
Indeed in the difference of the two series the $`k`$'s with $`X_k\le Y`$ give zero. Apply (1) to the two terms of each remaining $`k`$ with saving exponent greater than $`A+1`$. The main terms give the displayed series since the extra negative $`k`$'s vanish for large $`Y`$. The series is locally uniformly convergent by the support and square-root bound. It has zero mean in $`\log Y`$, since integrating over an interval of length $`2\log p`$ unfolds each parity of the series to the integral of $`f_\epsilon(x)\,dx/x`$ on the positive axis. In particular
```math
\lim_{T\to\infty}\frac1{\log T}
                         \int_1^T S(Y)\,\frac{dY}Y=S_* .           \tag{10}
```

There can be a genuine obstruction to ordinary separate convergence. For $`n_0=1`$, the right derivative minus left derivative of $`\mathcal P(Y)`$ at $`Y=1/3`$ is
```math
-\frac{c_0(3)}{2(1-p^{-2})}\ne0 .           \tag{11}
```
To verify this, all one-sided derivatives may be summed locally since on each compact positive $`Y`$-interval the $`k`$-th term for $`k\to+\infty`$ has Lipschitz constant $`O(p^{-k/2})`$, by §1. Breakpoints there require $`j=3p^k`$, hence $`k\ge0`$. The odd $`k`$'s give zero by the local indicator in (2), and $`c_0(3p^{2a})=c_0(3)`$ by the same local factor. Finally $`a(3)=1`$ and $`\Delta_0(3)=1`$. At the split auxiliary primes the constant factors are one or $`-1/(l-1)`$, the latter occurring twice. At $`l\mid M`$ the local probability sum at $`v_l(M)\ge1`$ is
```math
\frac{1}{\varphi(l^{v_l(M)})}\,
                               \frac1{1-\chi(l)/l}>0
```
since $`j=3,\ n_0=1`$. All remaining ordinary factors are nonzero with convergent nonzero product by the fixed-character prime number theorem. This proves $`c_0(3)\ne0`$ and (11). Taking sequences $`Y=Y_0p^{2a}`$ in (9) shows that $`S(Y)`$ then has no ordinary limit.

### Consequence for the spectral series

In (1) of [`marked-local.md`](marked-local.md) take $`n_0=n'`$ and use the indicated scalar, with zero for the exceptional odd valuation case. The $`\log p`$ part of the corresponding coefficient of $`H_h`$, divided by $`2\log p`$, is exactly that scalar times the inner $`p^{-k}`$-sum of the present note. The inert-prime weight in (1) of [`marked-spectrum.md`](marked-spectrum.md) is $`-2\log h`$, so for the prime cutoff $`h\le Y`$ the contribution of this logarithm to the unprojected coefficient of the weighted series is the same scalar times
```math
-4\log p\,
                               \big(S_*+\mathcal P(Y)+o(1)\big).
```
The argument applies to each of the finitely many coefficients of $`T_B`$. Thus the periodic corrections can be subtracted explicitly, or the cutoff can be averaged by (10). The limit of the full series is unchanged by logarithmic averaging because it already converges in prime order. Consequently the complementary combination of first derivatives in [`marked-spectrum.md`](marked-spectrum.md) (2) has a logarithmically averaged limit as well, with the opposite cutoff corrections. Higher prime powers and the finitely many excluded primes retain the grouping in (1) of that note.

The jump calculation (11) applies in particular to the single coefficient $`n=1`$, separately for each $`p`$. It does not assert that a given choice of the rational functional $`T_B`$ retains a nonzero jump. Nor does convergence after averaging give an identification of the derivative series with the real regulator of $`E`$.
