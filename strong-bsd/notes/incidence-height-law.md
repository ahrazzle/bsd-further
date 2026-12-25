# A positive local law at the double height residue

We work at the original double height parameters
```math
(a,b,s)=(1,1,u).
```
At every ordinary odd prime the weight divided by its angular mean is a positive probability density for real $`u>0`$. As $`u\downarrow0`$ it concentrates on incidence. On the product over primes it changes from an absolutely continuous law for $`u>1`$ to a singular law for $`0<u\le1`$.

For a rational off-incidence pair, dividing its weight by the local angular means and by an explicit divisor power exposes $`L(E,1+u)`$ directly. We prove this by continuation from absolute convergence, with a summable error for the ordinary factors and a uniform estimate at all exceptional divisors of the pair. Consequently a positive Selmer test on the rationally split directions gives the criterion (20) below using the double height residue at the very same parameters. The proof does not require an elliptic zero-location hypothesis. The independent evaluation of the criterion remains open.

## 1. The four scalar coordinates

Use a good odd prime $`p`$ of the smooth incidence model $`F`$ of [`incidence-discriminant.md`](incidence-discriminant.md) with finite projections, on a soluble curve with Jacobian $`E`$. Write
```math
\lambda=p^{-1},\quad \gamma=(1+\lambda)^{-1},\quad
 t=p^{-u},\quad q=t^2,\quad A=B=\lambda,\quad C=t/\lambda,
 \qquad F_p(X)=1-\lambda a_p X+\lambda X^2 .
```
Let $`\omega=F_p(1)/(1+\lambda)^2`$, $`\kappa=\omega-2\gamma`$, and $`D=v_p(F(v,w))<\infty`$. Write $`H`$ for the pencil-normalized local weight. With the scalar coordinates $`(f_0,a_1,a_1,c_1)`$ in (5) of [`incidence-four.md`](incidence-four.md),
```math
H=f_0-\omega c_1-2\kappa(a_1-c_1)
        +c_1 W_C+(a_1-c_1)(U_v+U_w),\qquad
 W_C=\frac{1-t}{t}\sum_{j=1}^{D} C^j .                              \tag{1}
```
Here $`f_0`$ is the probability angular mean on the two projective directions. We use (2)–(3) of [`incidence-diagonal.md`](incidence-diagonal.md) on $`z=w'=\sqrt\lambda`$. Put $`Q_n=q^n`$ and $`w_0=1`$, with
```math
\frac{w_n}{w_{n-1}}
  =\frac{t}{1-Q_n}\,\mathcal A(Q_{n-1}),\qquad
 \mathcal A(X)=
  \frac{(1-\lambda^2 X)(1-\lambda^2 q^2 X^2)}{1-\lambda^2X^2}
                  \frac{F_p(X)}{F_p(\lambda q X)}.                  \tag{2}
```
For real $`0<t<1`$ these are positive summable weights. Use $`\mathbb E`$ for their normalized average and $`Q=Q_n`$ under that average.

Define $`e_0=0`$. For $`n\ge1`$ write $`P=Q_{n-1}, Q=Q_n`$ in the recursion
```math
e_n=\lambda\,
 \frac{(1+\lambda)(P-Q)+(1+\lambda Q)(1-P)e_{n-1}}
      {(1-\lambda^2 Q)(1+\lambda P)},\qquad
 B_n=\frac{Q_n(1+\lambda)^2}{(1+\lambda Q_n)^2}.
```
Then
```math
\begin{split}
 \omega a_1/f_0 &=\mathbb E[(1-B_n)(1-e_n)],\\
 \omega c_1/f_0 &=\mathbb E[(1-B_n)(1-e_n)^2],\\
 G_I:=1-\omega(2a_1-c_1)/f_0
               &=\mathbb E[B_n+(1-B_n)e_n^2].                     \tag{3}
 \end{split}
```
To verify this, set $`h_j=(\lambda;q)_j/(q;q)_j`$,
$`S_n=\sum_{j=0}^n h_jh_{n-j}\lambda^j`$. The generating function gives
```math
\sum_{n\ge0}S_n s^n=\frac{(\lambda^2s;q)_\infty}{(s;q)_\infty},
                 \qquad S_n=\frac{(\lambda^2;q)_n}{(q;q)_n}.
```
These identities follow by the first-order $`q`$-difference equation, or by multiplying the generating functions for $`h_j`$ at $`s,\lambda s`$. For the diagonal polynomial $`P_n(z)`$ we have $`P_n(\sqrt\lambda)=\lambda^{-n/2}S_n`$. Thus the terms of the first scalar after removing its common radial factor are $`w_n=t^n D_n S_n^2`$, with $`D_n`$ of the diagonal note. This gives (2).

For the second polynomial $`t^n P_n(\sqrt\lambda/t)`$, removing $`\lambda^{-n/2}`$ multiplies the generating function for $`S_n`$ by $`(1-s)/(1-\lambda s)`$. Hence, with $`L_n=\sum_{j=0}^n\lambda^j S_{n-j}`$ and $`L_{-1}=0`$, the ratio in the second scalar is
```math
r_n=1-\frac{1+\lambda}{1+\lambda Q_n}
             \frac{S_n-(1-\lambda)L_{n-1}}{S_n}.
```
Using $`L_{n-1}=S_{n-1}+\lambda L_{n-2}`$ gives
```math
r_n=\frac{1-Q}{1+\lambda Q}
           \left(1-\lambda+\frac{\lambda(1+\lambda P)}{1-\lambda^2P}
                                                       r_{n-1}\right).
```
Substitute $`r_n=(1-B_n)(1-e_n)`$, with $`r_0=0`$, to obtain the recursion for $`e_n`$. The diagonal expansion gives the second scalar term $`r_n/\omega`$ relative to the first and the fourth term $`r_n^2/(\omega(1-B_n))`$ for $`n\ge1`$. Both relative terms are zero at $`n=0`$. This proves (3).

The common radial factor is holomorphic and nonzero for $`|t|<1`$, and the geometric ratio in (5) of the diagonal note is $`|t|`$. The scalar $`f_0`$ itself is nonzero there. Indeed its local formula is the Euler factor of
```math
\prod_{j\ge1}Z(4ju)Z(2+4ju)
 \prod_{j\ge1}Z((2j-1)u)Z(1+(2j-1)u)
 \prod_{j\ge1}\frac{L^S(E,1+2ju)}{L^S(E,1+(2j-1)u)},               \tag{4}
```
where $`Z=\zeta^S`$ omits a finite set $`S`$ as in the tube note. This follows for $`p\notin S`$ by comparing the double height calculation with and without $`p`$ in $`S`$, first at large $`\Re u`$, in (18) of [`incidence-tube.md`](incidence-tube.md) and (4) of [`affine-residues.md`](affine-residues.md). Equivalently one uses their good local identities. The local product has no zeros or poles in $`|t|<1`$. The arguments for real positivity below use only (2)–(3) and the positive radial factor.

## 2. Positivity and angular mass

For real $`0<t<1`$,
```math
0\le e_n\le e_1=\frac{\lambda(1-q)}{1-\lambda^2q},\qquad
 0\le\frac{a_1-c_1}{c_1}
       \le\frac{\lambda(1-q)}{(1-\lambda)(1+\lambda q)}.           \tag{5}
```
The first estimate follows by induction in the recursion. After substituting $`e_1`$ as the preceding upper bound and clearing the denominator, the needed difference is
$`(1-\lambda)(1-P)(1-\lambda^2 qP)\ge0`$. The second follows from (3).

We need a lower bound for $`U_v`$. Use the counts $`N_{j,l}`$ of §3 of the discriminant note for the primitive quadratic $`F(v,\cdot)`$. Directly from (1) of the four-coordinate note,
```math
U_v=\frac{\gamma}{\lambda t}
 \left[(1-\lambda^2)(1-\lambda t)\sum_{j,l\ge0} C^j\lambda^{2l}N_{j,l}
       -(1-\lambda^2)L_C-\lambda^2(1+C)\right],\qquad
 L_C=\sum_{j=0}^{D}C^j.
```
Here $`N_{0,l}=1`$, $`N_{j,0}=\mathbf1_{j\le D}`$. Retaining just the terms $`j=0`$ or $`l=0`$ gives
```math
U_v\ge-2\gamma-(1-\lambda)(L_C-1).
```
The same bound holds for $`U_w`$. Equations (1), (3) and (5) now imply
```math
\frac H{f_0}\ \ge\
 G_I+\left(\frac{c_1}{f_0}
     -\frac{2t(1-\lambda)}{1-t}\frac{a_1-c_1}{f_0}\right) W_C
       \ \ge\ G_I>0.                                               \tag{6}
```
Indeed the ratio of the subtracted term to $`c_1/f_0`$ is bounded above by $`2\lambda t(1+t)/(1+\lambda t^2)\le4\lambda/(1+\lambda)\le1`$ for good odd primes.

For the convergence and the mass note that $`N_{j,l}=0`$ for $`j>D+l`$, and $`N_{j,l}\le2p^l`$ for all $`j,l`$. The first assertion follows by congruence of the polynomial values and the second by counting directions in the prescribed disk, or all directions when $`j\le l`$. The series is absolutely convergent for $`|t|<1`$, with bounds on compact subsets of the punctured disk
```math
|U_v|+|U_w|+|W_C|\ll_{p}(1+D)\max(1,|C|)^D
```
where the constant also depends on the compact subset. The angular probability of $`D\ge j`$ is $`\omega\lambda^j`$ for $`j\ge1`$ by smooth lifting. Thus integration is locally normally convergent. The angular mean is $`f_0`$ by (1) and (4) of the four-coordinate note, continued from small $`|t|`$ by these bounds. The exact curve has measure zero. It follows that $`H/f_0`$ defines a probability density $`\nu_{p,u}`$ relative to product angular probability $`m_p`$. We analyze its two limits below.

## 3. Estimates for the scalar ratios

Write $`A_p=\lambda a_p`$, $`\mu=\mathbb E Q`$, and
```math
b(X,q)=\frac{\mathcal A(X)-(1-X)}{X}.
```
For $`j=0,1`$, (2) gives
```math
(1-tq^j)\mathbb E Q^j
      =\mathbb E\!\left[Q^{j+1}(1-tq^j+tq^j b(Q,q))\right].          \tag{7}
```
This follows by shifting the sum for $`\mathbb E[Q^j(1-Q)]`$ by one index. Uniformly for $`|X|,|q|\le1`$ and large primes,
```math
b(X,q)=1-A_p+\lambda X+O(\lambda^{3/2}),\qquad
 b(X,q)=b(0,1)+O(\lambda |X|+\lambda^{3/2}|1-q|).
```
Expand the rational function (2), using $`|A_p|\le2\sqrt\lambda`$. The second estimate follows also by differentiation, since the denominators are bounded away from zero and $`b(0,q)=1-\lambda^2-A_p+\lambda qA_p`$. At $`q=1`$ one has the identity
```math
b(X,1)=(1-\lambda)F_p(1)\frac{1+\lambda X}{F_p(\lambda X)}.         \tag{8}
```
In particular $`b(X,q)`$ is uniformly positive on real $`0\le X\le1`$ for large primes, and for any remaining fixed prime once $`q`$ is sufficiently near one.

**Uniform expansion at large primes.** For $`0<t<1`$, (7) gives
```math
\frac{\mathbb E Q^2}{\mu}=(1-t^3)(1+O(\sqrt\lambda)),\qquad
 \frac{\mu}{1-t}=
      \frac1{1-A_p t+\lambda t(1-t^3)+O(\lambda^{3/2})}.
```
The error in $`e_n`$ after its first-order term satisfies for $`n\ge1`$
```math
e_n=\lambda(1-q)Q_{n-1}+
 \begin{cases}
 O(\lambda^2(1-q)Q_{n-1}),& q\ge1/2,\\
 O(\lambda^2),&q<1/2 .
 \end{cases}                                                      \tag{9}
```
In the first case the recursion gives $`e_n\ll\lambda(1-q)Q_{n-1}`$ by geometric summation, since the ratio of the successive majorants is at most $`\lambda/((1-\lambda^2)q)<1`$. Insert this back into the recursion. In the second case use (5).

Use (3) and (9), expanding $`B_n=Q+2\lambda Q(1-Q)+O(\lambda^2 Q)`$. The results are
```math
\begin{split}
 G_I&=\mu(1+2\lambda t^3+O(\lambda^{3/2})),\\
 (a_1-c_1)/f_0&=\mu\bigl(\lambda t(1-q)+O(\lambda^{3/2})\bigr).
 \end{split}                                                       \tag{10}
```
For the first line, the $`e_n^2`$ contribution is $`O(\lambda^2\mu)`$. When $`q<1/2`$ one uses $`\mu\gg1`$. For the second line, the main expectation is
```math
\lambda(1-q)\sum_{n\ge1}
       \frac{w_n}{\sum_j w_j}(1-Q_n)Q_{n-1}
      =\lambda(1-q)t\,\mathbb E[Q\mathcal A(Q)] .
```
Here $`\mathcal A(Q)=1+O(\sqrt\lambda)`$. The errors in (9) cost $`O(\lambda^2\mu)`$ and the factor $`1/\omega`$ is $`1+O(\sqrt\lambda)`$, proving (10).

For a split pair with $`p\nmid F(v,w)\Delta_1(v)\Delta_2(w)`$, write
$`G_0=H/f_0=G_I+4\gamma(a_1-c_1)/f_0`$. Put
```math
P_p(t)=\frac{(1-t)(1-\lambda t^3)^2}
      {F_p(t)(1-\lambda t)^3(1-\lambda t^2)(1-\lambda t^4)} .
```
The preceding estimates imply
```math
G_0/P_p(t)=1+O(\lambda^{3/2}).            \tag{11}
```
Indeed after factoring $`(1-t)/F_p(t)`$ the degree-one term in $`\lambda`$ is
$`\lambda(3t+t^2-2t^3+t^4)`$. The $`A_p`$ terms are retained in $`F_p(t)`$.

For complex $`u`$ on compact subsets of $`\Re u>0`$, (11) remains valid for all sufficiently large primes. Here $`|t|\le p^{-\epsilon}`$ and $`|w_n|\ll(2|t|)^n`$ by (2). The normalized sum has total variation bounded and $`\mu=1+O(|t|)`$ is bounded away from zero. Thus (7) gives the displayed moment expansions by direct substitution, with the error $`O(\sqrt\lambda)`$ in the second moment interpreted additively. In the recursion $`e_n=\lambda(1-q)Q_{n-1}+O(\lambda^2)`$ uniformly by the same geometric bound for the preceding term as in the small-$`q`$ case. Consequently the proof of (10)–(11) applies with absolute error bounds for the complex sums.

## 4. The boundary and the product law

We need estimates at real $`0<t<1`$, valid for all sufficiently large primes, and also for each remaining fixed prime as $`t\to1`$. Equations (7)–(8) imply
```math
\frac{\mathbb E Q^2}{\mu}\ll1-t,\qquad
 \frac{\mu}{1-t}=\frac{1+O(\sqrt\lambda(1-t))}
                         {(1-\lambda)F_p(1)} .                     \tag{12}
```
For the second estimate write
$`1-t+t b(Q,q)=b(0,1)+O(\sqrt\lambda(1-t)+\lambda Q)`$
and use the first. For each fixed prime the same argument near one uses the strict positivity in (8). Then
```math
\begin{split}
 \frac{G_0}{1-t}&=\frac{1+O(\sqrt\lambda(1-t))}{(1-\lambda)\omega},
 \qquad
 \frac{c_1}{f_0}=\frac t\omega(1+O(\sqrt\lambda(1-t))),\\
 0\le\frac{a_1-c_1}{f_0}&\ll\lambda t(1-t)^2 .
 \end{split}                                                       \tag{13}
```
To see the last bound when $`q\ge1/2`$, insert the bound preceding (9) and use
$`\mathbb E[(1-Q_n)Q_{n-1}\mathbf1_{n\ge1}]=t\mathbb E[Q\mathcal A(Q)]\ll t\mu`$.
When $`q<1/2`$, use $`e_n\ll\lambda`$ and $`\mathbb E(1-Q)\ll t`$. For the first bound use $`B_n=(1+\lambda)^2 Q+O(\lambda Q^2)`$ and (12). The error from $`e_n^2`$ is $`O(\lambda^2t(1-t)^2)`$ by the same argument. For the middle bound,
$`\mathbb E(1-Q)=t\mathbb E\mathcal A(Q)=t(1+O(\sqrt\lambda\,\mu))`$. Replacing $`1-Q`$ by $`1-B_n`$ costs $`O(\lambda\mathbb E[Q(1-Q)])=O(\lambda t\mu)`$ by (7), and the $`e_n`$ terms satisfy the last bound. This proves (13). In particular
```math
\lim_{t\uparrow1}G_0/P_p(t)=(1-\lambda^2)^2.           \tag{14}
```

**Concentration at a fixed prime.** By (6) and (13), $`\nu_{p,u}`$ dominates a multiple of $`W_C\,dm_p/\omega`$ of mass $`1-O_p(1-t)`$ as $`t\to1`$. The latter probability is explicitly
```math
\frac{W_C}{\omega}dm_p
          =\sum_{j\ge1}(1-t)t^{j-1}\,dm_p(\,\cdot\mid D\ge j).
```
For a test of fixed depth the conditional expectations are constant for all sufficiently large $`j`$ by smooth lifting. Thus the weak limit of $`\nu_{p,u}`$ is the uniform incidence probability on $`E(\mathbb Q_p)`$, equivalently normalized invariant differential measure. The total variation distance to the displayed mixture is $`O_p(1-t)`$, by subtracting the common dominated submeasure.

**A threshold on the product over primes.** On the product of the ordinary angular spaces the probability $`\bigotimes_{p\notin S}\nu_{p,u}`$ is equivalent to $`\bigotimes_{p\notin S}m_p`$ for $`u>1`$ and singular with respect to it for $`0<u\le1`$. In fact, for $`u>1`$, (3) and $`\mathbb E(1-Q)\ll t`$ give $`1-G_I\ll t`$. By (6) the $`L^1(m_p)`$ distance of the density from one is at most $`2(1-G_I)`$. Telescoping the finite products gives an $`L^1`$-Cauchy sequence of densities, since $`\sum_p t<\infty`$. The limit defines the indicated product by testing on finite cylinders and is bounded below by the strictly positive product $`\prod_p G_I`$.

For $`0<u\le1`$, on the event $`D=0`$, the counts for $`j>l`$ vanish and direct substitution gives
```math
U_v=\gamma\left((1-\lambda t)\sum_{j\ge1}
                       (\lambda t)^{j-1}N_{j,\infty}-2\right).
```
This is $`O(1)`$ uniformly, by $`N_{1,\infty}\le2`$ and
$`N_{j,\infty}\le2p^{\lfloor j/2\rfloor}`$ for $`j\ge2`$. Thus (1) and (13) show
```math
\nu_{p,u}(D\ge1)=\omega\lambda+t(1+O(\sqrt\lambda)).
```
Under angular probability the corresponding value is $`\omega\lambda`$. Count the primes $`p\le X`$ with $`D\ge1`$ and divide by $`B_X=\sum_{p\le X,\ p\notin S}p^{-u}`$. Under angular probability the ratio of expectations tends to zero if $`u<1`$, and to one if $`u=1`$. The first assertion follows by splitting at a fixed large prime and using $`p^{u-1}\to0`$, the second from $`\omega\to1`$. Under the new product law the limiting value increases by one. The variance of the count under either measure is $`O(B_X)`$ by independence. Along a subsequence with $`B_X\ge j^3`$, Chebyshev's inequality and Borel–Cantelli therefore give the two different limits almost surely, proving singularity.

The weak limit on the entire compact product as $`u\downarrow0`$ is the product of the local incidence probabilities by approximation by cylinder functions. This is a weak limit of probability measures. No claim of convergence of their infinite products of densities at that boundary is required.

## 5. Rational off-incidence pairs

Use primitive rational columns and $`D=v_p(F(v,w))<\infty`$, with no upper bound. Define
```math
R_p(v,w;u)=\frac{H}{f_0\,C^D P_p(t)} .
```
For real $`u>0`$ sufficiently small we have
```math
\frac{R_p(v,w;u)}{G_0/P_p(t)}
                     =1+O(\sqrt\lambda(1-t))                      \tag{15}
```
uniformly over all pairs. The equality with one is exact at split pairs for $`p\nmid F(v,w)\Delta_1(v)\Delta_2(w)`$. In particular $`R_p`$ tends to $`(1-\lambda^2)^2`$ at every fixed prime, including those dividing the incidence or discriminant values.

For the proof take $`u<1/8`$, so that $`C^{-1}=\lambda/t\le\lambda^{7/8}`$. The angular reversal (2) of the four-coordinate note gives
```math
C^{-D}U_v(\lambda,t/\lambda)=U_v(t^2/\lambda,\lambda/t)=:U'_v,
```
and likewise for $`U_w`$. We claim $`|U'_v|+|U'_w|\ll1/t`$. Indeed put $`S_l'=\sum_{j\ge0}(\lambda/t)^j N_{j,l}`$. The general quadratic root bound gives $`S_l'=1+O(\lambda/t^2)`$ by summing the even and odd $`j`$ separately, and $`S_0'=L_{\lambda/t}`$. The numerator inside the brackets of the four-coordinate formula becomes
```math
(1-t^2)(1-\lambda t)\sum_{l\ge0} t^{2l}S_l'
                       -(1-t^2)S_0'-t^2(1+\lambda/t).
```
The $`l=0`$ terms combine to $`O(\lambda)`$, and replacing $`S_l'`$ by one at $`l\ge1`$ costs $`O(\lambda)`$. The remaining terms are also $`O(\lambda)`$. The prefactor is $`\gamma/(\lambda t)`$, proving the claim. The series used here and the original series converge on an open neighborhood of this specialization. Equivalently the reversal follows by continuation for a finite-valuation pair from the polynomial identity coefficientwise in the first angular variable of the seed.

By (1) the left side of (15) is
```math
C^{-D}+
     \frac{(c_1/f_0)(1-t)}
          {t G_0(1-\lambda/t)}(1-C^{-D})
       +\frac{a_1-c_1}{f_0G_0}(U_v'+U_w').
```
The coefficient of $`1-C^{-D}`$ is $`1+O(\sqrt\lambda(1-t))`$ by (13) and
$`(1-\lambda)/(1-\lambda/t)=1+O(\sqrt\lambda(1-t))`$. The last term is $`O(\lambda(1-t))`$, proving (15).

Let a circle on the sum denote exactly the restriction in (1) of the discriminant note, so both $`\Delta_i`$ are nonzero squares and $`F\ne0`$. For such pairs set $`J(v,w)=|F(v,w)\Delta_1(v)\Delta_2(w)|`$. Combining (11), (14) and (15), uniformly in the omitted set $`S`$,
```math
\begin{split}
 \prod_{p\notin S}R_p(v,w;u)
   &= Z(2)^{-2}(1+o(1))\,(1+\epsilon_{v,w}),\\
 |\epsilon_{v,w}|&\le
        \exp\!\left(Ku\sqrt{\log(3J(v,w))}\right)-1
                  \qquad(u\downarrow0).                            \tag{16}
 \end{split}
```
The first relative error is independent of the pair. Indeed large-prime (11) is summable, and positivity and (14) handle each fixed prime, giving uniformity even over subsets of primes. For the second error use $`1-t\le u\log p`$ and
$`\sum_{p\mid J}(\log p)/\sqrt p\ll\sqrt{\log(3J)}`$ by splitting at $`\max(3,\log(3J))`$ and using Chebyshev's bound below the split.

**Complex interior and summation.** At each fixed split pair the product of $`R_p`$ converges locally normally for $`\Re u>0`$, by the complex form of (11) outside the finitely many exceptional divisors. The product is holomorphic there. To sum over pairs on a compact subset we need the following bound at every exceptional divisor,
```math
|R_p(v,w;u)|\ll (1+D)\max(1,|C|^{-1})^D .                   \tag{17}
```
For large primes on the compact subset one has $`c_1/f_0=O(|t|)`$,
$`(a_1-c_1)/f_0=O(\lambda |t|)`$, from (2)–(3) and the complex bound on $`e_n`$. For the angular series in §2 the terms with $`l=0`$ combine with the explicit subtraction to cost $`O(\lambda|t|(1+D)\max(1,|C|)^D)`$ inside the brackets, apart from $`\lambda^2(1+C)`$. At $`l\ge1`$ bound the counts by $`2p^l`$, use $`j\le D+l`$, and sum the resulting geometric series with ratio
$`\lambda\max(1,|C|)=\max(\lambda,|t|)`$. This gives
```math
|U_v|+|U_w|\ll
        \left(\frac1{\lambda}+\frac1{|t|}\right)
                        (1+D)\max(1,|C|)^D .
```
The contribution of $`W_C`$ costs $`O((1+D)\max(1,|C|)^D)`$ after multiplication by $`c_1/f_0`$. Since $`P_p(t)\to1`$ uniformly at large primes, (17) follows. For the other primes use the fixed-prime bounds of §2 and nonvanishing of $`P_p(t),f_0`$ there.

Finally
```math
N=\prod_{p\notin S}p^{v_p(F(v,w))}
   =\delta_S(v,w)L(v)^2L(w)^2\ll L(v)^2L(w)^2
```
with $`\delta_S`$ from §7 of the discriminant note. Thus (17) over the exceptional divisors costs $`O_\epsilon(J^\epsilon N^{\max(0,\Re u-1)})`$ for any $`\epsilon>0`$. Multiplication by $`L(v)^{-2\Re u}L(w)^{-2\Re u}`$ leaves a positive inverse power of each length on every compact subset if $`\epsilon`$ is sufficiently small. The rationally split directions are images of the Mordell–Weil group, so these bounds are summable.

## 6. Comparing the projected series and the unprojected height residue

Let $`T(u)`$ be the original double height residue with constant angular test and $`e=\tfrac{\pi}{2}\prod_{p\in S}(1-p^{-2})`$. For large $`\Re u`$ one has $`T(u)=e^2\prod_{p\notin S} f_0`$ by the tube note. Use (1) of the discriminant note for the split off-incidence series $`\mathcal B^S`$. Write
```math
\begin{split}
  \ell_S'(u)&=\prod_{p\in S}L_p(E,1+u)^{-1},\\
  \mathcal Y_f^S(u)&=
     \frac{Z(2)^2 Z(u) Z(1+3u)^2}
        {\ell_S'(u)Z(1+u)^3 Z(1+2u) Z(1+4u)}
       \frac{e^2\,\mathcal B^S_{f\delta_S^{\,u-1}}(1,1,u)}{T(u)} .
 \end{split}
```
The symbol $`\ell_S'`$ denotes the displayed finite product. The denominator uses the ambient double height residue, before frequency projection. For bounded angular $`f`$ this expression has the continuation
```math
\boxed{\displaystyle
  \mathcal Y_f^S(u)=
      L(E,1+u) Z(2)^2
      \sum_{v,w}^{\circ}\frac{f(v,w)}{L(v)^{2u} L(w)^{2u}}
                               \prod_{p\notin S} R_p(v,w;u) .}      \tag{18}
```
This is holomorphic on $`\Re u>0`$, even at apparent singularities of the quotient. Begin at $`\Re u>2`$. The split sum at the height parameters converges by §7 of the discriminant note. The angular test $`f\delta_S^{u-1}`$ is bounded there, and one can obtain the same sum with cutoffs as in §1 of that note by dominated convergence. The product of $`P_p(t)`$ equals
```math
\frac{L^S(E,1+u) Z(1+u)^3 Z(1+2u) Z(1+4u)}{Z(u) Z(1+3u)^2}.
```
The product of $`C^D`$ is $`N^{1-u}`$, canceling the power of $`\delta_S`$ and changing the two height powers exactly. This gives (18) by absolute expansion and then by (17). It also continues the raw split series meromorphically by solving the identity with (4). The individual angular means have already been taken in the initial domain. No infinite density at real $`u\le1`$ and no interchange of a height residue with the split projection are used.

For the next assertion take $`r>0`$, the two translated pencils of §6 of the discriminant note, even $`k`$, its angular mask $`f_k`$ and the required enlarged set $`S`$. Put $`\mathcal Y_k^S=\mathcal Y_{f_k}^S`$, and take $`\mathcal Y_0^S`$ with constant test one. Write $`b_k=|\operatorname{Sha}(E/\mathbb Q)[k]|`$, let $`M^*`$ be the dual of the free Mordell–Weil lattice with squared length $`2\widehat h`$, and denote its original Gram determinant by $`R_E`$ and the rational torsion order by $`d`$. Then as $`u\downarrow0`$ on the positive axis, uniformly in $`k,S`$,
```math
\begin{split}
 \mathcal Y_k^S(u)
    &=L(E,1+u)\frac{d^2}{4R_E}
       \left(\frac{\pi}{2u}\right)^r
       b_k\sum_{\nu\in M^*}e^{-\pi^2\|\nu\|^2/(k^2u)}
          (1+o(1)),\\
 \mathcal Y_0^S(u)
    &=L(E,1+u)\frac{d^2}{4R_E}
       \left(\frac{\pi}{2u}\right)^r (1+o(1)).
 \end{split}                                                       \tag{19}
```
Indeed the Gaussian calculation is exactly the one in (13) of the discriminant note with its parameter replaced by $`2u`$. For (16), $`\log(3J)\ll 1+h(P)+h(Q)`$ on the rational lifts. Multiplying its second error by $`e^{-2u(h(P)+h(Q))}`$ gives $`O_E(\sqrt u)e^{-u(h(P)+h(Q))}`$, by bounding $`\sqrt{1+z}\exp(K'\sqrt{1+z}-z)`$ for $`z\ge0`$. The Gaussian mass at half the parameter is $`O_E(1)`$ times the original one even with the congruence constraint, by completion of the square and Poisson summation as there. This controls the sum uniformly, including the multiplier $`|G_k|`$ of the mask. The $`Z(2)^2`$ in (18) cancels the constant in (16).

Let $`V=\Omega_E\prod_p c_p`$, $`C_E`$ the first nonzero Taylor coefficient of $`L(E,s)`$ at 1, and $`r_a`$ its order there. Put $`k=m!`$, $`u=1/(k^3(1+|\operatorname{Sel}_k(E/\mathbb Q)|))`$. Equations (18)–(19) give
```math
\boxed{\displaystyle
   \frac{4(2/\pi)^r}{V}
        \frac{\mathcal Y_0^S(u)^2}{\mathcal Y_k^S(u)}
      \ \sim\ \frac{C_E d^2}{V R_E b_k}\,u^{\,r_a-r}.}            \tag{20}
```
Indeed the dual sum tends to one since $`k^2u\to0`$. The ratio is defined for all sufficiently small positive parameters on this sequence by the central Taylor expansion and positivity of the rational sums. Its limit is one exactly when the ranks agree, $`\operatorname{Sha}`$ is finite and $`C_E=V R_E|\operatorname{Sha}|/d^2`$. For unequal ranks the ratio tends to zero or diverges in modulus because $`u b_k\to0`$. For equal ranks $`b_{m!}`$ increases to $`|\operatorname{Sha}|`$, including infinity.

The calculation exposes the analytic coefficient using two evaluations at the **same** spectral parameters. After normalization the rational sums are explicit, while the scalar left from the ordinary primes is exactly $`L(E,1+u)`$. The positive product law in §4 supplies local incidence probabilities. It becomes singular relative to the ambient law before the required boundary is reached. An independent evaluation of the left side of (20), including its absolute normalization, is still needed.

## Checks

The companion script [`incidence-height-law-check.py`](../checks/incidence-height-law-check.py) verifies 150 exact rational instances of the scalar recursion and positivity bounds. In 147 floating-point sums the largest observed value of $`p^{3/2}|G_0/P_p-1|`$ was below 1.57. In 105 unramified split examples at $`t=0.999`$, with depths $`0,1,2,5,12`$, the normalized weights differed from their limiting value by less than 0.004 in relative terms. Those finite tests include synthetic local traces within the Hasse interval. The proof uses analytic bounds independent of the tests.
