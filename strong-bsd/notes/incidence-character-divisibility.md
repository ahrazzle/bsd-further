# A divisor sum for the rank-two normalization

Use the global minimal Weierstrass plane cubic $`F`$ and the notation $`C_E,d_E,R_E,c,\Omega_E`$ in [`incidence-character-lines.md`](incidence-character-lines.md), called the lines note. Assume analytic and rational ranks two. The finite test below has just the condition $`d\mid F(v)`$ on an integer vector and a positive integer. There are no primitivity conditions, no character sums and no selection by splitting type. Its weights use the ordinary coefficients of $`L(E,s)`$. A divisor switch is exact after the rational cone is removed.

The inputs are those of the lines note and [`incidence-character-lines-finite.md`](incidence-character-lines-finite.md), called the finite note. We also use the standard Erdős–Turán discrepancy inequality and the second derivative estimate for exponential sums. No RH or higher-rank leading formula is used. The comparison with the order of the Tate–Shafarevich group remains open.

## 1. The sum

Let $`W,V`$ be Mellin transforms of real smooth functions supported in $`(1,2)`$, with convention $`f^*(s)=\int_0^\infty f(x)x^s\,dx/x`$. Take
```math
W(0)=V(0)=1,\qquad V(1)=V(1/2)=V(3)=0 .
```
One can impose the zeros by applying $`1+x\partial_x/a`$ to the input function for each required zero $`a`$. Define $`A,G`$ by
```math
\begin{split}
   A^*(s)&=W(s)\zeta(1+s)L(E,1+s),\\
   G^*(t)&=4t V(t)\zeta(1+t)\zeta(1+2t)^2 L(E,1+t).
 \end{split}                                                       \tag{1}
```
Both transforms are entire by rank two, with $`A^*(0)=0,\ G^*(0)=C_E`$. The functions vanish on $`x\ge2`$, are flat at zero and are elementary finite sums for $`x>0`$. Indeed if $`W=w^*,V=f^*`$, write $`a_r`$ for the coefficients of $`L(E,s)`$. Then
```math
A(x)=\sum_{b,r\ge1}\frac{a_r}{br}w(brx),\qquad
   G(x)=-4x\partial_x
         \sum_{a,b,c',r\ge1}\frac{a_r}{abc'r}\,
                          f(ab^2c'^2rx).
```
Flatness with all derivatives follows by Mellin inversion on arbitrary negative lines and the polynomial bounds on vertical strips.

Write $`G_3(x)=G(\|x\|)`$ on $`\mathbb R^3`$, with value zero at zero. Use the Fourier transform with exponential $`e(-x\cdot y)`$, $`e(t)=\exp(2\pi i t)`$. Choose a real smooth $`\chi`$ supported in $`(0,1)`$ with integral one. For
```math
M=Q^\alpha,\qquad T=\log M,\qquad 0<\alpha<1/12 ,
```
put
```math
\Psi_T(x)=\int_0^1\chi(u)G_3(x/e^{uT})\,du,\qquad
   \widehat\Psi_T(y)=\int_0^1\chi(u)e^{3uT}
                                      \widehat G_3(e^{uT}y)\,du .
```
The result is
```math
\boxed{\begin{aligned}
 \mathcal S_Q={}&-2\sum_{d\ge1}d^{-2}
       \sum_{\substack{v\in\mathbb Z^3\\ d\mid F(v)}}
       \left[(-2+x\partial_x-y\cdot\nabla_y)
                   A(x)\widehat\Psi_T(y)\right]_{x=d/Q,\ y=v/d}\\
     ={}&\frac{4\pi^2 C_E c\, d_E^2}{9 R_E}
                                    +O(T^{-1/2}).
 \end{aligned}}                                                    \tag{2}
```
All implied constants may depend on the fixed inputs and smooth functions. The sum in (2) converges absolutely for fixed $`Q`$. The truncations in §5 make it finite with a power saving in $`Q`$. For finite $`s_E=\#\operatorname{Sha}(E/\mathbb Q)`$, strong BSD is equivalent to the independent limit
```math
\mathcal S_Q\longrightarrow
                       4\pi^2\Omega_E c^2s_E/9.                    \tag{3}
```
In particular two factors of $`c`$ occur on the proposed arithmetic side. A further fixed division by $`4\pi^2 c/9`$ would normalize the sum to $`C_E d_E^2/R_E`$.

## 2. The Fourier coefficients without the unit normalization

Use the ordinary Ramanujan sums $`c_q(a)=\sum_{b\bmod q}^* e(ab/q)`$, distinct from the component product $`c`$. Put
```math
U_q(n)=q^{-3}\sum_{X\bmod q}c_q(F(X))e(n\cdot X/q),\qquad
 \mathcal U(n,s)=\sum_{q\ge1} U_q(n)q^{-s}.
```
They are the coefficients of the lines note multiplied by $`\phi(q)/q`$. We require only $`n\ne0`$. Write $`n=g m`$, $`g\ge1`$, $`m`$ primitive with its sign. The line $`m\cdot X=0`$ cuts a divisor of degree three. Define $`u(m)=1/\prod_i\mu_i!`$ if it consists of rational points of multiplicities $`\mu_i`$, and $`u(m)=0`$ otherwise. Write
```math
\rho(n)=\lim_{s\to0}s^2\mathcal U(n,s).
```
The proof of continuation is as in §4 of the lines note, since at each prime the local series changes by the affine operation
```math
\mathcal U_p=1/p+(1-1/p)\mathcal D_p .
```
In particular there is at most a double pole, and only split lines have nonzero $`\rho`$. We record both of the estimates needed below.

### The modulus variable

After multiplication by $`A^*(s)`$ the only pole in the strip to the right of $`\Re s=-\delta`$ is a possible simple pole at zero, of residue $`C_E\rho(n)`$. Here take fixed $`0<\delta<1/3`$ for three distinct roots, and $`\delta=1/8`$ for a repeated root. On the new line, up to a fixed vertical polynomial factor and the rapid decay of $`W`$, the bound is
```math
\begin{cases}
 O_\epsilon\big(g^{3\delta/2+\epsilon}(2+\|m\|)^{3\delta+\epsilon}\big)
                                     &\text{for distinct roots},\\
 O_\epsilon\big(g^{3\delta/2+\epsilon}(2+\|m\|)^\epsilon\big)
                                     &\text{for repeated roots}.
 \end{cases}                                                       \tag{4}
```
For verification, at good $`p\nmid g`$ use $`z=p^{-s}`$, the projective root counts $`H_k`$ of the restricted binary cubic and $`n_p=\#E_{\rm sm}(\mathbb F_p)`$. The local factor is
```math
1+(1-n_p)z/p^2+(1-z/p)
                                  \sum_{k\ge1}H_k(z/p)^k .
```
At simple reduction it is exactly $`1+(H_1-1)z/p+a_p z/p^2`$. Extract the Dedekind zeta quotient (16) of the lines note. The remaining good simple factors have error $`O(p^{-2+2\delta}+p^{-3/2+\delta})`$. At primes dividing the nonzero discriminant the full factor is bounded uniformly by $`H_k\ll p^{k-\lceil k/3\rceil}`$ from (9) there. Their number costs $`O_\epsilon((2+\|m\|)^\epsilon)`$ in products of fixed constants. In fact, the binary discriminant in saturated coordinates is $`O_E((2+\|m\|)^6)`$ and is divisible by the product of the field discriminants, by §2 of the finite note. Standard convexity on the new line therefore costs at most $`(2+\|m\|)^{3\delta+O(\epsilon)}`$ times a polynomial in the imaginary part. For repeated roots the quotient (17) of the lines note has only ordinary zeta factors. The same estimates as in §2 of the finite note give error $`O(p^{-2+6\delta}+p^{-3/2+\delta})`$ outside collisions and a product bounded by $`O_\epsilon((2+\|m\|)^\epsilon)`$ at those collisions. In either case the denominator $`\zeta(1+s)`$ cancels with (1).

For primes dividing $`g`$ and bad primes use (7)–(10) of the lines note. With $`h=v_p(g)`$ the local series is bounded in absolute coefficient norm at $`|z|=p^\delta`$ by $`O_{E,\delta}((h+1)^2p^{3\delta h/2})`$. Indeed the primitive terms $`B_{k,h}`$ for $`k\le h`$ are bounded. Their weighted tail for $`k=h+b,\ b\ge1`$ is $`O_{E,\delta}(p^{\delta h})`$, by the root bound and (10) there. At the finitely many bad primes one may cap $`h`$ in the unweighted bound for $`B_{h+b,h}`$ by the fixed threshold of (10). The same argument bounds the primitive combination $`B_{k,h}-p^{-1}B_{k,h+1}`$. At each recursive step $`h`$ decreases by two and the weight gains $`p^{3\delta}`$. Summing those bounds gives the claimed norm, also for the shifted term $`A_{k-1,h-1}`$ of (7) there. Local reciprocal zeta factors at these primes are bounded. This proves (4) by the divisor bound, also when a bad-prime line meets the singular reduction.

### The common divisors of the frequency vector

For a split $`m`$ let $`K_{p,h}`$ and $`P_p(y)`$ denote the values for the original normalization in (12)–(14) of the lines note. Thus $`\sum_h K_{p,h}y^h=P_p(y)/((1-y)(1-y^2))`$. The changed values and polynomials are
```math
K'_{p,h}=p^{-1}+(1-p^{-1})K_{p,h},\qquad
         P'_p(y)=\frac{1-y^2}{p}+(1-p^{-1})P_p(y).
```
In particular at every prime
```math
P'_p(1)=(1-p^{-1})c_p n_p/p.
```
At good primes the polynomial is exactly
```math
P'_p(y)=1+\frac2p+\frac{a_p}{p^2}
            -\left(\frac{1+a_p}p+\frac1{p^2}\right)y
            -\frac{y^2}p .
```
As in (18) of the lines note,
$`\rho(gm)=u(m)\prod_p(1-p^{-1})^2 K'_{p,v_p(g)}`$.
Consequently, starting at $`\Re t>1`$,
```math
\sum_{g\ge1}\rho(gm)g^{-t}
   =u(m)\frac{\zeta(t)\zeta(2t)}
        {\zeta(1+t)\zeta(1+2t)^2L(E,1+t)}\,J_m(t),\qquad J_m(0)=c,   \tag{5}
```
where $`J_m`$ is holomorphic and uniformly bounded in $`m`$ on $`\Re t\ge -1/20`$. In detail its $`p`$-factor at $`y=p^{-t}`$ is
```math
\frac{(1-p^{-1})^2P'_p(y)}
 {(1-y/p)(1-y^2/p)^2L_p(E,1+t)^{-1}}.
```
The good numerator and denominator agree through the terms $`1-(1+a_p)y/p-y^2/p`$, with error $`O(p^{-3/2+7/20})`$ on this half-plane by Hasse. All denominators are bounded away from zero, and the finitely many bad polynomials have bounded coefficients and degrees uniformly by (12) of the lines note. At $`y=1`$ the factor is $`c_p`$. This justifies (5), including the uniformity at bad primes and all nonprimitive frequencies. In particular there is no need to divide by an individual local value of $`\rho(m)`$.

## 3. Poisson summation and the divisor condition

Set
```math
I_T(t)=\int_0^1\chi(u)e^{uTt}\,du,\qquad
      J_0(b)=-2(1-b)\zeta(b).
```
Here $`J_0`$ is an entire scalar function, $`J_0(0)=1`$. On initial lines $`\Re s=3,\Re t=4`$ consider
```math
\sum_{n\ne0}\frac1{(2\pi i)^2}
    \int\!\!\int Q^s A^*(s) G^*(t) I_T(t) J_0(s+t)
                \mathcal U(n,s)\|n\|^{-t}\,dt\,ds.                 \tag{6}
```
All expansions on these lines are absolutely convergent by $`|U_q(n)|\le q`$ and the rapid transforms. Expanding $`\zeta(s+t)`$ over $`j`$ and inverting both variables gives exactly
```math
-2\sum_{j,q\ge1}\sum_{n\in\mathbb Z^3} U_q(n)
       \left[(1+x\partial_x+z\cdot\nabla_z)
                      A(x)\Psi_T(z)\right]_{x=jq/Q,\ z=jn}.
```
The omitted $`n=0`$ has been inserted since the radial test and all derivatives vanish there. This expression is finite by support.

For any smooth compactly supported $`f`$, Poisson summation gives
```math
\sum_n U_q(n) f(jn)=
          (jq)^{-3}\sum_{v\in\mathbb Z^3}
                           c_q(F(v))\widehat f(v/(jq)).
```
Indeed insert the definition and combine the translated dual lattices over all residues. The Fourier transform sends $`z\cdot\nabla_z`$ to $`-3-y\cdot\nabla_y`$. Group by $`d=jq`$ and use $`\sum_{q\mid d}c_q(F(v))=d\mathbf1_{d\mid F(v)}`$. This proves the identity of (6) with the first line of (2), with no term deleted on either side. The factor $`1-s-t`$ removes the pole that the auxiliary zeta function would otherwise introduce.

## 4. The limit on the line side

In (6) shift $`s`$ using (4). The cost on the new line in the distinct case is
```math
\ll Q^{-\delta}M^4
```
since $`\sum_{m\ne0}\|m\|^{-4+3\delta+\epsilon}<\infty`$ for $`\epsilon`$ small, and the sum of the corresponding powers $`g^{-4+3\delta/2+\epsilon}`$ converges also. Choose $`4\alpha<\delta<1/3`$. In the repeated case first take $`\Re t=3/2`$, legitimate by the $`O_E((1+\log H)^2)`$ bound for the number of repeated primitive directions of norm at most $`H`$ from (20) of the lines note. This costs $`O(Q^{-1/8}M^{3/2})`$ on the shifted $`s`$-line, again a power saving. The entire factors in (6) left over from (1) have arbitrary polynomial decay on fixed vertical lines, up to the indicated powers of $`M`$, absorbing also the growth of $`J_0(s+t)`$.

The pole terms have a factor $`C_E`$. Grouping by $`n=gm`$, (5) cancels the denominator against $`G^*(t)`$, giving
```math
C_E\sum_{\substack{m\ {\rm primitive}\\ \ell_m\ {\rm split}}}u(m)
       \frac1{2\pi i}\int t I_T(t)\,\mathcal G_m(t)
                      \|m\|^{-t}\,dt,\qquad
     \mathcal G_m(t)=4V(t)J_0(t)\zeta(t)\zeta(2t)J_m(t).            \tag{7}
```
Either line of integration above 1 may now be used by continuation and absolute convergence. The zeros of $`V`$ at $`1,1/2`$ remove the remaining poles. Thus $`\mathcal G_m(0)=c`$. If $`g_m`$ is its inverse Mellin transform, then
```math
|g_m(e^x)|\ll e^{-|x|/20},\qquad
                      \int_{\mathbb R}g_m(e^x)\,dx=c
```
uniformly, by the two contours at $`\pm 1/20`$. Integration by parts in $`u`$ makes the integral in (7) equal to
```math
-\frac1T\int_0^1\chi'(u)\,g_m(\|m\|e^{-uT})\,du
       =-\frac{c}{T^2}\chi'\left(\frac{\log\|m\|}{T}\right)
                                      +O(T^{-3}).                  \tag{8}
```
The uniform error follows by the bounded first absolute log moment. Sum this error only for $`\log\|m\|\le2T`$, where the number of split lines is $`O_E(T^2)`$. Beyond that cutoff the exponential tail bound makes the entire sum negligible.

With both signs counted the height calculation (20) and §6 of the lines note give
```math
\sum_{\substack{m\ {\rm primitive}\\\log\|m\|\le x}}u(m)
         =\frac{2\pi^2 d_E^2}{9R_E}x^2+O_E((1+x)^{3/2})
                            \qquad(x\ge0).
```
Apply partial summation to (8). Since $`-\int_0^1 u\chi'(u)\,du=1`$, this proves (2). The sign of the Fourier vector and the multiplicities of a tangent have both been retained.

## 5. Deletions on the divisor side

Work under the integral in $`u`$, putting $`R=e^{uT}`$ so $`1\le R\le M`$, and replacing $`\widehat\Psi_T(y)`$ by $`R^3\widehat G_3(Ry)`$. Fix $`0<\epsilon<1/10`$. We can impose
```math
Q^{1-\epsilon}\le d\le 2Q,\qquad
  \|v\|\le Q^{1+\epsilon}/R,\qquad
              |F(v)|> Q^{2-\epsilon}/R^3                           \tag{9}
```
with error $`O(Q^{-\eta})`$ for some $`\eta>0`$. All estimates are uniform in $`u`$. The two upper bounds and the lower bound on $`d`$ follow by support, rapid decay and flatness at zero. These arguments apply equally to the derivatives by the same properties. In proving the last deletion we may use the stronger upper bound $`\|v\|\le Q^{1+\epsilon/10}/R`$ first.

**The cone.** The vector zero contributes zero because $`\widehat G_3(0)=4\pi G^*(3)=0`$. Sum nonzero vectors on the cone over $`v=jP`$, with $`P`$ primitive up to sign and $`j\ne0`$. For $`f=\widehat G_3`$ or $`y\cdot\nabla_y\widehat G_3`$, with $`\theta=P/\|P\|`$, we have
```math
\sum_{j\ne0}f(RjP/d)=
        \frac{d}{R\|P\|}\int_{\mathbb R}f(t\theta)\,dt
                 +O\left((d/(R\|P\|))^{1/2}\right).
```
For mesh at most one use a bounded derivative integral error, and otherwise use rapid decay. The leading term involves $`\sum_d d^{-1} A(d/Q)`$ or its version with $`x\partial_x A`$. Both are rapidly small by Mellin inversion with $`\zeta(1+s)`$, whose pole cancels by $`A^*(0)=0`$. The sums over $`P`$ of $`\|P\|^{-1}`$ and $`\|P\|^{-1/2}`$ converge by the height bound. Thus the total cone error is $`O(R^{5/2}Q^{-1/2})`$, using the full $`d`$ range.

**Small nonzero values.** The elementary estimate needed here is
```math
\#\{v\in\mathbb Z^3:\ \|v\|\le X,\ |F(v)|\le H\}
          \ll_E (H+X^{5/3})\log(2X)\qquad(X,H\ge1).                \tag{10}
```
Here are details to account for flexes. Use a dyadic shell of radius $`L\ge1`$, dehomogenizing by a coordinate of size comparable to $`L`$. If $`H\ge c_E L^3`$ the trivial bound suffices. Otherwise by smoothness, in finitely many charts on compact subsets of the real affine parts the condition puts an integer $`b`$ within $`O_E(H/L^2)`$ of $`z f(a/z)`$, where $`|z|\asymp L`$, $`a=O_E(L)`$ and the cubic is the analytic graph of $`f`$. We may reverse the sign of the triple. This follows by the inverse function theorem, taking $`c_E`$ small enough to discard the compact complement of the charts. In these coordinates the zeros of $`f''`$ are simple, since otherwise the tangent would have contact order at least four, impossible for a cubic without a line component. There are only finitely many in the chosen compact charts.

If $`H/L^2`$ is bounded below, summing over $`a,z`$ costs $`O_E(H)`$. Otherwise for each $`z`$ remove intervals of size $`L^{-1/3}`$ in the ratio $`a/z`$ at the zeros of $`f''`$, costing $`O_E(L^{2/3})`$ choices of $`a`$. On the remaining intervals with $`|f''|\asymp \tau`$, where $`L^{-1/3}\ll_E\tau\ll_E1`$, take dyadic $`\tau`$ so that the lengths are $`O_E(\tau)`$ with boundedly many intervals per scale. For $`n\ge1`$, the second derivative estimate on such an interval gives
```math
\left|\sum_a e(n z f(a/z))\right|
             \ll_E \tau L\sqrt{n\tau/L}+\sqrt{L/(n\tau)} .
```
In Erdős–Turán with cutoff $`\lfloor L^{1/3}\rfloor`$ the resulting discrepancy in counts is $`O_E(L^{2/3})`$ per interval by summing with weights $`1/n`$. The allowed intervals modulo one for the approximation to the integer $`b`$ have total length $`O_E(H/L^2)`$. Thus the count for one $`z`$ is $`O_E(H/L+L^{2/3}\log(2L))`$, and summing shells proves (10).

For $`F(v)\ne0`$ every divisor contributes at most $`O(R^3Q^{-2})`$ since $`A`$ and its derivatives vanish to arbitrary order at zero. There are $`O_\nu(Q^\nu)`$ divisors for each $`v`$ under the upper cutoff. Apply (10) with $`X=Q^{1+\epsilon/10}/R,\ H=Q^{2-\epsilon}/R^3`$. The discarded part costs
```math
\ll_\nu Q^{2\nu}
             \left(Q^{-\epsilon}+Q^{-1/3+\epsilon/6} R^{4/3}\right),
```
a power saving for sufficiently small $`\nu`$. This proves (9).

## 6. Reversing the divisor

In (9) put $`h=|F(v)|/d`$. The remaining expression in (2) may be written
```math
\begin{split}
 -2\int_0^1\chi(u)\sum_{v}\sum_{h\mid |F(v)|}
   \frac{h^2 R^3}{|F(v)|^2}
  \left[(-2+x\partial_x-y\cdot\nabla_y)
                A(x)\widehat G_3(y)\right]_{
       x=|F(v)|/(hQ),\ y=R h v/|F(v)|}\,du
                       +O(Q^{-\eta}),
 \end{split}                                                       \tag{11}
```
with positive $`h`$ and (9) imposed at the substituted variables. Necessarily
```math
\frac{Q^{1-\epsilon}}{2R^3}<h\ll_E\frac{Q^{2+4\epsilon}}{R^3},
              \qquad \|v\|\gg_E Q^{(2-\epsilon)/3}/R .
```
In this form the question is an average of divisors of **nonzero** values of one fixed cubic, with no local solubility or rank conditions. The derivative in (2) is exactly the derivative with respect to $`\log d`$ of the full factor $`d^{-2}A(d/Q)\widehat\Psi_T(v/d)`$. Consequently replacing the divisor sum by a continuous logarithmic integral would give zero. The replacement does not evaluate (11), even after smoothing. An independent proof of (3) is still required.

## 7. Finite checks

The companion [`incidence-character-divisibility-check.py`](../checks/incidence-character-divisibility-check.py) checks the exact identity
```math
d^{-2}\sum_{\substack{v\bmod d\\d\mid F(v)}}e(n\cdot v/d)
        =\sum_{j\mid\gcd(d,n)} U_{d/j}(n/j).
```
It follows by Fourier inversion of the Ramanujan identity, since the transform of $`c_q(F(v))`$ on the grid of denominator $`d`$ vanishes unless $`d/q`$ divides every frequency coordinate. Unit averaging makes both sides rational. The script verifies 173 cases with prime powers and composite moduli up to 27 for $`Y^2=X(X-10)(X-17)`$ and 3,360 local coefficient identities for the changed polynomials in §2. These checks concern the finite arithmetic and do not verify (3).
