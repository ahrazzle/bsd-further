# A pure second derivative and separation of the rational points

Keep the discriminant $`-59`$, level $`N=19040`$, notation and finite test of [`marked-59.md`](marked-59.md), the local comparisons of [`marked-59-all.md`](marked-59-all.md) and the point operators of [`marked-59-points.md`](marked-59-points.md). We give a second real formula. Its two positive-mode kernels combine to elementary logarithms, while the negative modes move the dilation $`h`$ onto the differentiated factor. This changes the moving-prime involution in the height pairing. Taken together the two formulas separate the rational points from the quadratic twist.

The arithmetic result is conditional on the earlier geometric inputs and their moving-prime extensions specified in §6. The purely analytic comparison in §§1–4 is independent of these local height inputs.

## 1. Definitions and comparison

Write $`d=59`$, $`\theta=A_0/C`$, $`D_1=(\partial_t-\kappa)A_t|_0/C`$ and put
```math
F_t=e^{-\kappa t} A_t/C,\qquad D_2=F''_0 .
```
Thus $`F_0=\theta,\ F'_0=D_1`$. Use $`X_0,Y_0,X,Y,H,H_h,\Theta_h,\mathfrak t,S,F_2,B_d`$ as in [`marked-59.md`](marked-59.md). Here $`F_2`$ in a **coefficient test** denotes the filter $`(1-U_2^2)(1-U_2^2/4)`$ of that note. The family $`F_t`$ above is used only near zero. Define
```math
\begin{aligned}
   X_2&=\mathcal A D_2, &Y_2&=\mathcal B V_N D_2,\\
   H^{\rm pure}&=\operatorname{pr}(X_2Y_0+X_0Y_2),&
   H'_h&=\operatorname{pr}\big((V_h X)Y_0+X_0(V_h Y)\big).
 \end{aligned}                                                       \tag{1}
```
The prime on $`H'_h`$ denotes the changed placement. Superscripts 1 and 2 refer to the two rows in their displayed order. Let $`a(j),b(j)`$ denote the positive coefficients of $`X_0,Y_0`$ and $`x(j),y(j)`$ those of the positive parts of $`X,Y`$. For Dirichlet convolution write $`*`$, so $`x=\lambda*a,\ y=\lambda*b`$. Define the arithmetic function $`\mu_2`$ supported on prime powers by
```math
\mu_2(p^k)=k(1+\chi(p)^k)(\log p)^2 .
```
Use the finite expression at a positive integer $`n`$
```math
\begin{aligned}
        B'(n)=\sum_{j+k=n,\ j,k>0}\Big\{&
             (\mu_2*a-\lambda*x)(j)b(k)
                      +a(j)(\mu_2*b-\lambda*y)(k)\\
                   &+\log^2(j/k)a(j)b(k)\Big\}.                   \tag{2}
 \end{aligned}
```
At $`M=N/32`$ put $`Z^2_{a,h}=X_0\mathcal B V_{M2^a h}\theta`$ and
```math
\begin{aligned}
        R'_h&=S(1-U_d)(Z^2_{4,h}-Z^2_{2,h}),\\
        A_{\rm pure}
           &=\tfrac12\mathfrak t(B')
               +\log 2\sum_{h\in\mathcal I}\lambda_h R'_h
               -4\sum_{l\ {\rm inert},\ l\nmid L}
                      \frac{l(\log l)^2}{l^2-1}
                          \sum_{b\ge1}\mathfrak t(\Theta_{l^{2b}}),\\
        A_{\rm mix}&=-\mathfrak t(g)+B_d+
                     \log2\sum_{h\in\mathcal I}\lambda_h R_h .
 \end{aligned}                                                       \tag{3}
```
All three prime-power sums here are **finite**. A product with a dilated factor contributing through $`B`$ has dilation at most $`B`$. In particular (3) consists of rational linear combinations of products of rational prime logarithms. The mixed $`R_h`$ is defined in [`marked-59-all.md`](marked-59-all.md).

Let $`V_{h,+},V_{h,-}`$ be the two matching-sign vectors in [`marked-59-points.md`](marked-59-points.md) §4, and write
```math
q_{h,\pm}=\langle\mathcal L_h V_{h,\pm},V_{h,\pm}\rangle,
         \qquad \mathscr A=-1554432\ \frac{L''(E,1)}{2\Omega_E}.
```
As before the split polynomial defining $`\mathcal L_h`$ must be the same in all tests. The height pairing is twice the quadratic canonical height on the diagonal.

**Theorem under the stated inputs.** Both ordinary series below converge, and
```math
\boxed{\begin{aligned}
          \mathscr A
             &=\frac{A_{\rm mix}+A_{\rm pure}}{2}
                   -4 A_f^*\lim_{Y\to\infty}
                         \sum_{\substack{h=l^u\in\mathcal I\\h\le Y}}
                                               \log l\,q_{h,+},\\
      4 A_f^*\lim_{Y\to\infty}
                         \sum_{\substack{h=l^u\in\mathcal I\\h\le Y}}
                                               \log l\,q_{h,-}
             &=\frac{A_{\rm pure}-A_{\rm mix}}2 .
 \end{aligned}}                                                       \tag{4}
```
Here $`A_f^*=\prod_{r\mid d b_0}(r+1+a_r(f))`$. The first line uses only rational points on the cyclic auxiliary Jacobians, and the second only rational points on their quadratic twists by $`-59`$. The convergence refers to each **full** bilinear expression $`q_{h,\pm}`$, with its other local signs retained. The qualification in [`marked-59-points.md`](marked-59-points.md) §5 concerning separation into the two signs is thus removed with these additional inputs. This does not establish absolute convergence in the moving primes.

## 2. The two derivatives of the weight-one kernel

For $`m>0,\ x=4\pi m\Im z`$, write
```math
r_t(m)=\sum_{b\mid m}\chi(b)(b^2/m)^t .
```
After removing $`\mathrm e(\pm mz)`$ the positive and negative modes of $`F_t`$ have coefficients $`r_t(m)W_t^\pm(x)`$. The Fourier integral of [`marked-eisenstein.md`](marked-eisenstein.md) (4), with $`v`$ scaled by $`m`$, gives
```math
\begin{aligned}
       W_t^+(x)&=J(t)\,x^t U(t,1+2t,x),\\
       W_t^-(x)&=-t J(t)e^{-x}x^t U(1+t,1+2t,x),\\
       J(t)&=e^{-\gamma_{\rm Euler} t}/\Gamma(1+t).
 \end{aligned}                                                       \tag{5}
```
Here $`U(a,b,x)`$ is the confluent hypergeometric function with integral $`\Gamma(a)^{-1}\int_0^\infty e^{-xv}v^{a-1}(1+v)^{b-a-1}\,dv`$ for $`\Re a>0`$. In particular the factor $`e^{-x}`$ in the negative mode is needed when using $`\mathrm e(-mz)`$. Kummer's transformation $`U(a,b,x)=x^{1-b}U(1+a-b,2-b,x)`$ shows that the two factors $`x^t U`$ are even in $`t`$. For the second one this transformation also follows near zero by expanding $`(1+v)^{t-1}`$ in its gamma integral and interchanging the two Laplace variables. Since $`J'(0)=0`$, there is **no** second derivative of the negative kernel at zero. Its first derivative is $`-\Gamma(0,x)`$. Thus the negative coefficients of $`X_2,Y_2`$ are $`-2x(m)\Gamma(0,x)`$ and $`-2y(m)\Gamma(0,x)`$, respectively, with $`x(m),y(m)`$ the sequences of §1.

For the positive kernel subtract the constant 1 from $`(1+v)^t`$ inside the integral in (5). Its constant part gives $`J(t)`$. The remaining integral has first term $`t\int_0^\infty e^{-xv}\log(1+v)\,dv/v`$, multiplied by $`1/\Gamma(t)`$ and factors equal to one at zero. Hence
```math
(W^+_t)''|_0=-\zeta(2)+
                         2\int_0^\infty e^{-xv}\log(1+v)\frac{dv}{v}.
                                                                        \tag{6}
```
The positive coefficient of the second derivative also has $`r''_0(m)`$. On the half-plane of absolute convergence the Dirichlet series of $`r_t`$ is $`\zeta(s+t)L(\chi,s-t)`$. Its first and second logarithmic derivatives at zero have coefficients $`\lambda,\mu_2`$, respectively. Thus $`r''_0=(\mu_2+\lambda*\lambda)*r_0`$. The same convolution factors apply after the fixed split and level dilations.

The constant term at infinity of $`X_2`$ is a number, since the split factors already have a double zero. Explicitly it is
```math
2 L(\chi,1)C^{-1}
                 \prod_{r\in P}(1-r)\prod_{r\in Q}\log r .
```
The formula for $`Y_2`$ exchanges $`P,Q`$. In the projected product these constants multiply $`Y_0,X_0`$. They are killed by $`1-U_d`$ because $`a(dn)=a(n)`$, $`b(dn)=b(n)`$. At other cusps a nonzero constant for the undifferentiated factor forces four split zeros for the differentiated one. Thus both products in $`H^{\rm pure}`$ are rapidly decreasing at all cusps. The products in $`H'_h`$ have the same property by the split multipliers, including when $`h`$ shares a prime with $`N`$.

### The positive kernel after projection

At $`j+k=n`$ with $`j,k>0`$, the weight-two projection integrates (6) against $`n e^{-nt}dt`$ with $`x=jt`$ or $`kt`$. For $`a>0`$ put
```math
I(a)=\int_0^\infty \frac{\log(1+v)}{v(1+av)}\,dv
                    =\zeta(2)-\operatorname{Li}_2(1-1/a).
```
Use the substitution $`u=1/(1+av)`$ for the equality. The positive real integral is absolutely convergent. The inversion identity
```math
\operatorname{Li}_2(-z)+\operatorname{Li}_2(-1/z)
                               =-\zeta(2)-\tfrac12\log^2 z
                                              \qquad(z>0)
```
follows by differentiating and evaluating at 1. Consequently the two kernels together contribute
```math
2I(j/n)+2I(k/n)-2\zeta(2)
                                =4\zeta(2)+\log^2(j/k).             \tag{7}
```
The $`4\zeta(2)`$ multiplies $`X_0Y_0`$ and its test vanishes by the central zero.

## 3. The real projection and the prime-order argument

The two Rankin derivatives in (1) each have the same $`f`$-pairing as the mixed derivative. Indeed in [`marked-eisenstein.md`](marked-eisenstein.md) (3) only the term differentiating $`L(f,1+s+t)`$ twice can survive. Lower derivatives vanish. The same split exchanges and trace from the proper lower levels apply.

For the Fricke calculation at $`d`$ one can use the level-$`d`$ identity
```math
F_t|W_d=-i\, d^t e^{-2\gamma_{\rm Euler} t}
                     \frac{\Gamma(1-t)}{\Gamma(1+t)}F_{-t}.        \tag{8}
```
Here the scalar is the ratio of the constants at infinity computed from the two constants in [`marked-59.md`](marked-59.md) §2 and the functional equation of the odd character. Its product with the scalar at $`-t`$ is $`-1`$, so the difference of the two sides has zero constants at both cusps. It is rapidly decreasing with weight-one Laplace eigenvalue $`-t^2`$. For real nonzero small $`t`$ this is impossible unless the difference vanishes. Indeed the weight-one Laplacian of the convention of [`marked-eisenstein.md`](marked-eisenstein.md) §3 has nonnegative pairing on rapidly decreasing forms by integration by parts against the lowering operator, giving $`4\int y|\partial_{\bar z}F|^2\,dx\,dy`$. Continuation proves (8) near zero. Thus the leading second derivative transforms with the same scalar as $`\theta`$, with lower derivatives contributing zero to the pairing. As in [`marked-59.md`](marked-59.md) §2 this gives
```math
\mathfrak t(H^{\rm pure})=2\mathscr A .      \tag{9}
```
There is no change to the Gram row sum or to the coefficient at $`d`$ of the old vector.

The analytic expansion is
```math
\mathfrak t(H^{\rm pure})
                   =\mathfrak t(B')+
                            2\sum_h\lambda_h\,\mathfrak t(H'_h) .   \tag{10}
```
We justify the order of summation. For $`n>0`$ use the cutoff kernel $`w_{n,U}`$ of [`marked-green.md`](marked-green.md). The new Green terms at $`h`$ are
```math
G'_h(U)=\sum_{m\ge1}
                   \big(a(m/h)b(m+n)+b(m/h)a(m+n)\big)w_{n,U}(m).
```
At fixed $`U`$ the sum with $`\lambda_h`$ is absolutely convergent since $`w_{n,U}(m)\le nU/m^2`$ and the remaining coefficients and the sum over $`h\mid m`$ cost $`O_\epsilon(m^\epsilon)`$. By §2 the negative terms in the pure projection are exactly twice this weighted cutoff, with a minus sign in the projected coefficient. To see that the cutoff recovers the actual projection, use (8) of [`marked-eisenstein.md`](marked-eisenstein.md) on $`X_2Y_0+X_0Y_2`$. Remove first the finitely many nonnegative-mode products at $`n`$. Their size and first logarithmic derivative near the lower endpoint are $`O_n(1+|\log y|^2)`$ by (6), splitting the integral at $`v=1`$ and $`v=1/y`$. Thus the remaining incomplete-gamma sum and its first logarithmic derivative still satisfy the $`O_{n,\epsilon}(y^{-3/4-\epsilon})`$ bound there. The integration by parts of (9)–(12) of that note gives the same vanishing cutoff error $`O_{n,\epsilon}(U^{-1/4+\epsilon})`$. For each individual $`h`$ the limit of $`G'_h(U)`$ also exists by the single-derivative projection proof.

### The changed shift

For the ordinary summation of the limits, the arguments of [`marked-shifts.md`](marked-shifts.md) and of [`marked-59.md`](marked-59.md) §3 apply with
```math
C'_l(j)=a(j)b(lj+n)+b(j)a(lj+n)
```
in the inert-prime estimate. We give the sign details to justify this use.

* The uniform norm and Poincaré bounds use the conjugate of the original weight-zero product, or its interchange. The frequency remains of absolute value $`n`$ and the unfolded factor is the same $`2e^{-4\pi U y}\sinh(2\pi n y)`$. For $`m=lj`$, $`w_{n,U}(m)=n/(lj)-n/(lj+U)+O_n((lj)^{-2})`$, uniformly in $`U`$. Thus the remainder and dyadic interchange estimates of [`marked-shifts.md`](marked-shifts.md) (1), (5), (11) apply to $`G'_h`$ with the same powers.
* Replace $`ju-n`$ in the density by $`ju+n`$, including at $`d`$. The sign at $`d`$ still depends only on the $`d`$-valuation of $`j`$ on each prescribed support. All other unit probabilities are identical. The four split local zeros and the two vanishing moments therefore persist. In the hyperbola and Poisson calculations the progression now has the opposite fixed additive shift. The two-slope determinant changes sign, its gcd bounds and nonvanishing being unchanged. Every bound using a divisor of the shift still uses divisors of the positive integer $`n`$. In the complete sums and the smooth ranges the change replaces the corresponding fixed residue or frequency by its negative. The sizes and divisor estimates are unchanged. On the ranges with product of variables of order $`X`$ the shifted argument is still comparable to $`X`$.
* There is a boundary change in the two-slope transport. In (5) of [`marked-variance.md`](marked-variance.md) write $`d_0`$ for the common divisor of the two slopes, to distinguish it from 59. For $`v_1=d_0 u,\ v_2=d_0 v,\ (u,v)=1,\ u,v>n`$, use the frequency of the opposite sign and indices $`a-n=u j,\ b-n=v j`$ with $`d_0\mid j`$. The former Fourier exponential outside the sum becomes $`e^{-2\pi n(u+v)y}`$. Now $`j=0`$ contributes the additional pair $`a=b=n`$. Remove that term explicitly. It costs $`O_n(1)`$ in the length-$`U`$ correlation before division by $`U`$, since the fixed coefficient is bounded and the smoothing weight at zero is finite. Negative $`j`$ cannot occur because $`u,v>n`$. On the unfolding interval the compensating exponential with positive sign is uniformly bounded, since $`(u+v)y\ll (u+v)/(U d_0 u v)`$. Replacing it by one in the growth term costs the same bound as before. In the single-slope lattice sum the new condition is $`m=(b\,\mathrm N(x)-n)/v_i`$ for the fixed dilate $`b`$. Discard the boundedly many vectors with $`b\,\mathrm N(x)\le n`$. The change of the smooth weight by this fixed shift still costs $`O_n(1)`$. Thus the length comparison, including the small-divisor subtraction, works also for this shift.

This proves the same centered estimate using the analytic inputs of [`marked-three.md`](marked-three.md) with the changes of [`marked-59.md`](marked-59.md) §3, hence the ordinary prime-order interchange of [`marked-shifts.md`](marked-shifts.md) §4. It also gives $`|G'_h|\ll_{n,\epsilon}h^{-1+\epsilon}`$ for $`h>2n`$. No assertion of absolute convergence of the varying prime terms is needed.

### Accounting for the positive terms

The sum of the two positive second derivatives, after the kernel contribution (7) and removal of the tested constants, uses $`(\mu_2+\lambda*\lambda)*a`$ on the first side and $`(\mu_2+\lambda*\lambda)*b`$ on the second. Completing the negative-mode expressions to $`2\sum_h\lambda_h H'_h`$ adds the finite positive terms with $`2\lambda*x`$ and $`2\lambda*y`$ on those sides. Subtract them once. This gives exactly the coefficients (2), and proves (10) with the factor two as written.

## 4. The exceptional powers

At $`2^k`$, $`k\ge5`$ odd, the same two-index test on $`n,4n`$ with $`v_2(n)=0,2`$ works as in [`marked-59.md`](marked-59.md) §3. Row 1 vanishes at the relevant indices by its common dilation. In row 2 the **undifferentiated** first factor now satisfies $`a(4j)=a(j)`$, and dividing the two mode indices by four carries the differentiated second factor $`V_{2^k}Y`$ to $`V_{2^{k-2}}Y`$. Here $`Y`$ itself is a first derivative. The incomplete gamma kernel rescales as before. Hence
```math
H'_{2^k}(4n)=H'_{2^{k-2}}(n).
```
The initial powers 2 and 8 are killed by the fixed split projector, since the full first-derivative old projection onto $`f`$ is zero. At $`d^k`$, both undilated factors are theta factors, giving the exact recurrence $`U_d H'_{d^k}=H'_{d^{k-1}}`$ with **no** additional theta term. The initial $`H'_1`$ has zero test by the same central vanishing. The upper boundaries of both telescopes tend to zero by §3. Equations (9), (10) give the purely analytic formula
```math
\mathscr A=\tfrac12\mathfrak t(B')
                             +\sum_{h\in\mathcal I}
                                             \lambda_h\mathfrak t(H'_h).
                                                                        \tag{11}
```

## 5. The new norm sets

At $`h=l^u\in\mathcal I`$ set $`D=Nh`$, $`j^2=D`$ as in [`marked-59.md`](marked-59.md). The new Green terms use the following indefinite sets, where the two labels and their norm-one ideals are as in (12) of that note.
```math
\begin{array}{c|c|c|c|c}
       \text{row}&\alpha&\operatorname{nrd}\alpha & m&
                         \text{split weight}\\\hline
         1&N y+xj&N n &h\mathrm N(x)&W_2\\
         2&x+yj& n &Nh\mathrm N(y)&W_1 .
 \end{array}                                                         \tag{12}
```
The first coordinate after removing its prescribed factor belongs to $`I_{\eta/\tau}`$ and the second to $`I_{\eta\tau}`$. Both split weight orientations are used. In row 1 the positive coefficient at $`m+n`$ is from $`Y_0`$. In row 2 it is from $`X_0`$. In particular the weights in this table are deliberately reversed. The lattice $`I(b_i)`$ of [`marked-59.md`](marked-59.md) now uses $`b_1=N,\ b_2=1`$. The finite coset, descent, Hecke, sign-multiplicity and archimedean calculations apply with these two divisors of $`D`$. Their sum $`Z'_1(n)+Z'_2(n)`$ satisfies
```math
Z'_1(n)+Z'_2(n)=W_h\big(Z_2(n)+Z_1(n)\big)
                                                     \qquad (l\nmid n).
                                                                        \tag{13}
```
Indeed at $`l`$ the original two sets use $`j`$ times the order units, and the new ones use the order units. Remove the local $`j`$-factor by the right-level normalizer, absorbing the norm unit to attain the new prescribed norm. Away from $`l`$ the norms differ by the unit $`h`$, absorbed in left order units at every place with diagonal reductions at the auxiliary split primes. These unit adjustments leave the weights unchanged. At the primes of $`N`$ the original row 2 and the new row 1 have the same $`j`$-cosets, and the original row 1 and the new row 2 have the unit cosets. This proves the identity. The geometric operator $`W_h`$ here carries **no minus sign**. For comparison the analytic Fricke transform at $`h`$ exchanges the two placements with scalar $`\chi(h)=-1`$, a different action.

Define $`\mathcal H'_h(n)=H(Z'_1(n)+Z'_2(n),E_0)`$ on the tested support. The finite norm lists for the new row 1 and row 2 at an inert prime $`w`$ or at $`d`$ have equations and multiplicity coordinates
```math
\begin{array}{c|c|c}
        1&N\mathrm N(y)+hw\mathrm N(x)=n&x\\
        2&\mathrm N(x)+Nh w\mathrm N(y)=n&y .
        \end{array}                                                 \tag{14}
```
The weight uses $`1+v_{\mathfrak w}`$ on the indicated nonzero coordinate and the split tests of (12). As in [`marked-59.md`](marked-59.md) (14) we obtain
```math
4H_h^{\prime i}(n)-2H(Z'_i(n),E_0)
                    =\sum_w\delta'_{i,w}(n)\log w.                  \tag{15}
```
The good inert prime count, the ordinary and split-prime comparisons and the cyclic calculation at $`d`$ of [`marked-59-all.md`](marked-59-all.md) §§1–2 apply to (12). At a split prime of $`N`$ use the $`j`$-case in row 1, the unit case in row 2. At $`d`$ the two weights match their definite products $`\Theta_h^2,\Theta_h^1`$, respectively. In particular (8) there still kills the ramified CM discrepancy. At the prime 2 the same radial calculation and even-conductor separation as in [`marked-59-all.md`](marked-59-all.md) §§3–5 give the $`J_r`$ projection at each odd exponent $`r=1,3,5`$. The row with matching bottom color is now row 2. The ordinary trace from exponent $`r`$ has its derivative term on that same row, since $`Y`$ carries the 2-dilation. Thus (12) of that note has $`Z^2_{r-1,h}`$ in place of $`Z^1_{r-1,h}`$. The same 2-filter gives the correction $`+\log2\,R'_h`$ upon division of (15) by four.

## 6. The moving-prime symbol

There is an additional term at $`l\mid h`$ because **both** new rows have the same bottom vertex color as the test. We use the generic-fiber tower, rooted-chart group action, torus-fixed lift, monodromy rank and CM compatibilities of [`marked-59-all.md`](marked-59-all.md) §3 also at each such $`l`$, for the odd exponents through $`u`$. These are additional hypotheses. They are stated here for the full set of moving primes, with no uniform numerical estimate on the geometry as $`l`$ varies. We also use Tunnell–Saito over each $`\mathbb Q_l`$, the permutation-character identity of [`marked-cartan.md`](marked-cartan.md) and the other local inputs of [`marked-59-all.md`](marked-59-all.md) in these levels.

We detail the changes in the proof. At $`l`$ the labels are units, the two source local cosets are units of the indicated order and the definite comparison algebra at the bottom has generator $`J^2=-N`$. For $`u=2s+1`$ and $`l\nmid n`$, the core pairing scales by $`l^{-2s}`$ from the bottom and has unramified spectrum at $`l`$. At the bottom the definite horizontal equations for the two rows of (12) are
```math
N\mathrm N(y)+\mathrm N(c)=n,\qquad
                       \mathrm N(x)+N\mathrm N(c)=n.
```
The common residue disk requires $`t=v_l(c)\ge1`$. Use the fractional ideal translation convention of [`marked-59-all.md`](marked-59-all.md) §1. As in §4 of that note the extra length at depth $`s`$ depends only on $`t`$ and is eventually $`t`$ plus a constant. For odd $`l`$, the residue action by $`w/\bar w`$ ranges over the norm-one subgroup of $`\mathbb F_{l^2}^\times`$. Its additive span over $`\mathbb F_l`$ is the entire field since its order $`l+1`$ exceeds $`l-1`$. Products of elements at the given positive depth add the leading anti-linear digits. Raising $`1+l^t vJ`$ to the $`l`$-th power and normalizing the scalar unit gives an element of exact depth $`t+1`$. The leading anti-linear term $`l^{t+1}vJ`$ has strictly smaller valuation than the terms with odd binomial index at least three. This proves the same closed-subgroup and radial lemma, including the passage to the deeper digits. Eventual linearity again uses local étaleness near the fixed CM lift.

In the finite equations (14) at $`w=l`$ the new anti-linear coordinate corresponds to $`c=l^{s+1}`$ times that coordinate, so the subtracted length is $`(t-s)_+`$. The error is eventually constant and is a finite rational combination of thresholds on $`t`$. The counts at $`t\ge b`$ are respectively $`4\Theta_{l^{2b}}^1(n),4\Theta_{l^{2b}}^2(n)`$. They all have even conductor exponent at $`l`$. Exactly as in the proof of (11) of [`marked-59-all.md`](marked-59-all.md), the Jacobian spectrum is odd at this division prime. Separation by rational good Hecke polynomials on the orbit of a fixed $`l\nmid n`$ and prime-log independence show
```math
\Big(\sum_i\delta'_{i,l}(n)\Big)\log l
                            =4(J^{(l)}_u H'_{l^u})(n),              \tag{16}
```
where $`J^{(l)}_u`$ retains the even $`l`$-conductor blocks. This argument is at one level at a time, so the auxiliary interpolation polynomials do not have to act uniformly in $`l,u`$.

For every $`l\nmid n`$ and $`u\ge3`$ odd the two-step trace gives
```math
\begin{aligned}
       (J^{(l)}_u H'_{l^u})(n)
          =\frac{2\log l}{l}\Theta_{l^{u-1}}(n)
                  +l^{-2}(J^{(l)}_{u-2}H'_{l^{u-2}})(n).            \tag{17}
 \end{aligned}
```
Both $`l`$-dilations are on differentiated factors. Thus in the embedding-trace formula of [`marked-local.md`](marked-local.md) (3)–(4) both derivative terms have the **positive** $`2\log l`$ in the ordinary trace. All outer $`l`$-dilations vanish at $`l\nmid n`$. The even-exponent theta product on the right is already in the retained parity. At $`u=1`$ the even projection is the old part. Its two traces are multiples of $`X_0Y_0`$, hence it has zero $`\mathfrak t`$-value by the same base vanishing and coefficient argument as in [`marked-59.md`](marked-59.md) §7. This uses that all tested indices are prime to $`l`$.

Combining (15)–(17) with the calculation at 2 gives the levelwise equality
```math
\begin{aligned}
       \mathfrak t(H'_{l^u})
           ={}&\tfrac12\mathfrak t(\mathcal H'_{l^u})
                                +\log2\,R'_{l^u}\\
              &+2\log l\sum_{1\le b\le(u-1)/2}
                            l^{-(u-2b)}\mathfrak t(\Theta_{l^{2b}}).
 \end{aligned}                                                       \tag{18}
```
The extra sum vanishes at $`u=1`$. Over all moving levels the weighted contributions of this sum are absolutely summable since only $`l^{2b}\le B`$ can contribute, and for each such pair
```math
\sum_{u\ge2b+1,\ u\ {\rm odd}}l^{-(u-2b)}
                                      =\frac{l}{l^2-1}.
```
Multiplication by $`\lambda_{l^u}=-2\log l`$ gives the last term of $`A_{\rm pure}`$ in (3), with its minus sign. Equations (11) and (18) now imply
```math
\mathscr A=A_{\rm pure}
                    -\lim_{Y\to\infty}\sum_{\substack{h=l^u\in\mathcal I\\h\le Y}}
                                        \log l\,\mathfrak t(\mathcal H'_h).
                                                                        \tag{19}
```
The convergence follows by subtraction of the absolutely convergent corrections from the analytic series, with no change of ordering in the prime terms.

## 7. Separating the two signs

Under (13) the new pairing is the old one with $`W_h`$ inserted in the argument. This involution commutes with all the cyclic, good Hecke and lowering operations of [`marked-59-points.md`](marked-59-points.md). Thus the factor $`W_h+c`$ of (5) there becomes $`1+W_h c`$. It kills the two unmatched signs, and acts by $`2`$ on **both** matched signs. In the notation of (4) above,
```math
\begin{aligned}
      \mathfrak t(\mathcal H_h)&=4 A_f^*(q_{h,+}-q_{h,-}),\\
      \mathfrak t(\mathcal H'_h)&=4 A_f^*(q_{h,+}+q_{h,-}).
 \end{aligned}
```
Taking the half-sum and half-difference of (19) and (2) of [`marked-59-all.md`](marked-59-all.md) proves (4), by first working at identical finite cutoffs. It also proves absolute summability of the higher powers separately in these two signs, using (18), the analytic bound of §3 and its mixed counterpart. Hence the transfer to orthogonal complements of the preceding moving levels in [`marked-59-points.md`](marked-59-points.md) §5 is valid separately in each sign, with the same factors $`1/(1-l^{-2})`$. The remaining signs within each of those two spaces are the ones of §4 of that note. We have not proved convergence of further arbitrary rearrangements.

Formula (4) eliminates the quadratic-twist point series from the real leading coefficient, and gives that entire series separately in finite logarithms. It uses no rationality hypothesis on any Jacobian height. The unresolved comparison is the evaluation of the rational-point series with its finite terms as $`-1554432 R_E`$. The rational points here live on varying Jacobians, and the conclusion does not identify their heights with the regulator on $`E`$.
