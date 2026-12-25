# Bounded weights on rational directions of every Selmer covering

For each degree $`m\ge5`$ Selmer model, take a rational pencil of its hyperplane sections. We construct two weights of absolute value at most one on its rational directions. The first uses the nonsplit Taylor coefficients of [`incidence-character-pencil-nonsplit.md`](incidence-character-pencil-nonsplit.md). The second is its constant term. Their quotient of second moments in (3) below has two different limit calculations. In rational and analytic rank two, the quotient of these limits, with explicit local factors, is
```math
\frac{C_E d_E^2}{\Omega_E c R_E\#\mathcal X[m]}.
```
There is no need to choose rational marks or to know which coverings are soluble. We give explicit paths to the two limits. Modularity, Faltings' theorem and standard results on curves over finite fields suffice for the iterated limits together with ordinary Chebotarev. For the explicit path with $`T=t`$ we also use unconditional effective Chebotarev. No Riemann hypothesis is needed.

The open issue is an **independent comparison** of the limits. The last two sections address whether compatibility with every locally soluble model could force it. In the quadratic pencil the compatibility condition on nonnegative weights distinguishes unramified from ramified nonsplit values at many primes, while leaving one scalar free. In every higher degree the local means below are the same on every model, yet a finite change of the local series changes the analytic answer alone.

## 1. The two limits

Use an elliptic curve $`E/\mathbb Q`$ of rational and analytic rank two, with
```math
C_E=L''(E,1)/2,\quad d_E=\#E(\mathbb Q)_{\rm tors},\quad
      c=\prod_p c_p(E),\quad \mathcal X=\operatorname{Sha}(E/\mathbb Q).
```
Use the regulator $`R_E`$ of the full logarithmic abscissa height and the full real period $`\Omega_E`$. For fixed $`m\ge5`$ use the finite family of complete degree-$`m`$ Selmer models $`C_\xi`$ as in [`incidence-character-covers.md`](incidence-character-covers.md). Choose a simply branched degree-$`m`$ projection $`f_\xi:C_\xi\to\mathbb P^1`$ over the rationals as in §2. The bounds use fixed $`m`$ and these fixed models and projections. In particular no uniformity in the complexity of Selmer models will be needed.

Use a common finite exceptional set $`S`$ as in §3. Write
```math
\begin{aligned}
  \kappa_S&=\prod_{p\in S}(1-p^{-1}),&
  D_S&=\prod_{p\in S}L_p(E,1)^{-1},&
  J_S&=\frac{D_S\kappa_S^2}{6\zeta^S(2)},\\
  T_p&=1+p^{-1}+3(p^{-1/3}+p^{-2/3}),&
  I_\infty&=3\,\mathrm B(1/3,1/3),\\
  H_S&=I_\infty\prod_{p\in S}(1-p^{-1})T_p
                        \prod_{p\notin S}(1-p^{-2}).
 \end{aligned}                                                       \tag{1}
```
Here $`\mathrm B`$ is Euler's beta function and $`\zeta^S`$ omits $`S`$.

Let $`t\ge2`$ be an integer and $`X=2^{t^4}`$. For $`T>0`$, use primitive vectors $`v=(x,y)`$ up to sign with $`\|v\|_\infty\le e^T`$. Omit the three directions with $`D(v)=xy(x-y)=0`$. This auxiliary split cubic is the same for every projection. The weights $`\Theta_{\xi,X,t},\Gamma_{\xi,X}`$ will be specified in §3. Put
```math
M_\xi(T,t)=\frac1T\sum_v\Theta_{\xi,X,t}(v),\qquad
 N_\xi(T,t)=\frac1T\sum_v\Gamma_{\xi,X}(v),\qquad
 \|A\|_2=\left(\frac{\sum_\xi|A_\xi|^2}{\#\operatorname{Sel}_m(E)}\right)^{1/2}.
                                                                    \tag{2}
```
With the inner product for this norm, use the ratio
```math
Z_m(T,t)=\frac{\langle M(T,t),N(T,t)\rangle}{\|N(T,t)\|_2^4}.
                                                                    \tag{3}
```
The denominators are nonzero in the limits below. Then
```math
\boxed{\begin{aligned}
       Z_m^{\rm ar}&=\lim_{T\to\infty}\lim_{t\to\infty}Z_m(T,t)
          =\lim_{t\to\infty} Z_m(t,t)
          =\frac{m^2R_E\#\mathcal X[m]}{4\pi^2 d_E^2},\\
       Z_m^{\rm an}&=\lim_{t\to\infty}\lim_{T\to\infty}Z_m(T,t)
          =\lim_{t\to\infty} Z_m(\exp(X^2),t)
          =\frac{J_S C_E}{H_S^2}.
 \end{aligned}}                                                       \tag{4}
```
For the second iterated limit take $`X>\max S`$. The errors on the two paths in (4) are respectively $`O(t^{-1/2})`$ and $`O(t^{-1})`$, with the fixed data above understood.

Thus the open leading-formula comparison in rank two is
```math
\lim_{m=n!,\ n\to\infty}
        \frac{m^2 H_S^2}{4\pi^2 J_S \Omega_E c}
                            \frac{Z_m^{\rm an}}{Z_m^{\rm ar}}=1.      \tag{5}
```
Indeed the left side before this last limit equals the scalar in the introduction for each $`m`$, with the dependence on $`S`$ canceled. The increasing groups $`\mathcal X[n!]`$ exhaust $`\mathcal X`$ by restriction and corestriction over splitting fields. In particular (5) requires finiteness and is equivalent to finiteness together with the rank-two leading formula. It is enough to compare the two limits at one $`m`$ known to kill $`\mathcal X`$.

## 2. Pencils and their exceptional fibers

On a smooth genus-one curve with a rational line bundle of degree $`m\ge5`$, a general pencil is base-point free, with each singular member having one double zero and all other zeros simple. Indeed, at any geometric point the vanishing condition costs one dimension. Pencils lying in such a hyperplane have codimension two in the Grassmannian before varying the point. In the complete projective system, sections vanishing to order three at a specified point have codimension three. Two specified distinct double zeros cost four dimensions. These follow by Riemann–Roch since $`m-4>0`$. Varying the points leaves both exceptional loci of codimension at least two, hence avoidable by a line. The open conditions can be met over $`\mathbb Q`$ since rational lines are Zariski dense. We obtain $`f=f_\xi`$ with $`2m`$ distinct simple branch values by Riemann–Hurwitz. After removing finitely many primes the same holds on the smooth reductions in characteristic greater than $`m`$.

The geometric monodromy is $`S_m`$. Indeed it is transitive and generated by the ramification transpositions, since the quotient killing inertia gives an unramified cover of the projective line. A connected graph of transpositions generates the full symmetric group. This argument also holds over the indicated finite fields. The arithmetic monodromy then agrees with the geometric one.

Over $`\mathbb Q`$, all but finitely many rational unbranched fibers are either irreducible or have exactly one rational point. To prove the assertion, let $`A<S_m`$ be any proper subgroup, $`e=[S_m:A]`$, and let $`k(A)`$ be its number of transpositions. In the quotient of the Galois closure by $`A`$, the fixed fraction of a branch transposition on the $`e`$ sheets is $`k(A)/\binom m2`$, by counting conjugates. Thus the smooth quotient has genus $`g_A`$ given by
```math
2g_A-2=e\left(m-2-\frac{m k(A)}{\binom m2}\right).
                                                                    \tag{6}
```
The graph of transpositions in $`A`$ is disconnected. Hence $`k(A)\le\binom{m-1}2`$, with equality possible only for a point stabilizer. Indeed the largest possible edge count of a disconnected graph requires one isolated vertex and a complete graph on the rest. Then $`A`$ contains the full symmetric group on the latter component and preserves it. Thus every proper subgroup other than a point stabilizer gives genus at least two. Faltings' theorem on the finitely many such quotients gives only finitely many projected rational directions. For any unbranched rational direction the Galois image on the fiber, up to conjugation, fixes a coset in the quotient by that image. Away from the excluded directions the image is therefore $`S_m`$ or a point stabilizer, giving the assertion and even the full groups in those cases.

Here is the corresponding local abundance statement. For a good prime outside the exclusions, let
```math
\mathcal N_{\xi,p}=\{a\in\mathbb P^1(\mathbb F_p)\setminus
      \{0,1,\infty\}:f_\xi^{-1}(a)(\mathbb F_p)=\varnothing\},\qquad
       A_{\xi,p}=|\mathcal N_{\xi,p}|/p .
```
Then $`A_{\xi,p}\ge1/(2m)`$ for all sufficiently large $`p`$, with a threshold depending only on $`m`$ once the stated good reduction holds. In fact write $`r_a`$ for the number of rational preimages on an unbranched fiber, summing over the unbranched directions other than $`0,1,\infty`$. The sum of $`r_a`$ is $`p+O_m(\sqrt p)`$ by Hasse, and the sum of $`r_a(r_a-1)`$ is $`p+O_m(\sqrt p)`$ by the Weil bound on the connected cover of ordered distinct pairs. The latter is the quotient by $`S_{m-2}`$, of genus $`(m-1)^2`$ by (6), with $`O_m(1)`$ deleted geometric points. Use
```math
\mathbf1_{r_a=0}=1-r_a+(r_a-1)_+,\qquad
             (r_a-1)_+\ge r_a(r_a-1)/m .
```
This proves the lower bound, even if all branch directions are left out of $`\mathcal N_{\xi,p}`$.

## 3. Calibration and boundedness

At a prime use Haar measure on $`\mathbb Z_p^2`$ of mass one. On primitive pairs, a function homogeneous of degree $`-2`$ under absolute scaling can be integrated by taking $`1-p^{-1}`$ times the projective integral in the charts $`(x,1)`$, $`x\in\mathbb Z_p`$, and $`(1,y)`$, $`y\in p\mathbb Z_p`$, using additive Haar measure in each chart. In particular the projective integral of $`|D|_p^{-2/3}`$ is exactly $`T_p`$ of (1). Away from the three zeros modulo $`p`$ the integrand is one. Each of their residue disks has integral
```math
(1-p^{-1})\sum_{j\ge1}p^{-j/3}
                 =p^{-1/3}+p^{-2/3}+p^{-1}.
```
On the disks in $`\mathcal N_{\xi,p}`$ the integral is $`A_{\xi,p}`$ in total.

Use $`U_p(q)`$ of the nonsplit note, and set
```math
B_p=1+p^{-1},\qquad \tau_p=T_p-B_p,\qquad
       \rho_{\xi,p}(q)=1-\frac{\tau_p}{A_{\xi,p}}
                   +\frac{B_p}{A_{\xi,p}}(U_p(q)-1).                \tag{7}
```
Take $`S`$ large enough to contain the exceptions of §2, the bad primes of $`E`$, the primes below $`1024`$, and all primes where one of
```math
A_{\xi,p}\ge1/(2m),\qquad \tau_p\le A_{\xi,p}/2,\qquad
         B_p\|U_p-1\|_1\le\tau_p/2
```
fails for some $`\xi`$. Here $`\|F\|_1=\sum_j|[q^j]F|`$. Such a finite set suffices by §2 and the $`O(p^{-1/2})`$ bound in §3 of the nonsplit note. We have
```math
\|\rho_{\xi,p}\|_1\le1-\frac{\tau_p}{2A_{\xi,p}}<1,\qquad
                  \frac14\le \rho_{\xi,p}(q)\le1
                                \quad (0\le q\le1).
```
On multiplying the integrand by $`\rho_{\xi,p}`$ just on the disks in $`\mathcal N_{\xi,p}`$, its projective integral is
$`T_p+A_{\xi,p}(\rho_{\xi,p}-1)=B_p U_p(q)`$. The same series occurs on every covering.

For a series in variables $`q_p`$ indexed by the primes through $`X`$ outside $`S`$, let $`\mathcal T_{X,t}`$ retain the monomials $`\prod q_p^{j_p}`$ with $`\prod p^{j_p}\le X`$ and evaluate them at $`q_p=p^{-1/t}`$. Define
```math
\begin{aligned}
  \mathcal P_\xi(v;X)&=\{p\le X:p\notin S,\ [v\bmod p]\in\mathcal N_{\xi,p}\},\\
  W_X(v)&=|D(v)|^{-2/3}\prod_{p\le X}p^{2v_p(D(v))/3},\\
  \Theta_{\xi,X,t}(v)&=W_X(v)\,\mathcal T_{X,t}
                              \prod_{p\in\mathcal P_\xi(v;X)}\rho_{\xi,p}(q_p),\\
  \Gamma_{\xi,X}(v)&=W_X(v)
                              \prod_{p\in\mathcal P_\xi(v;X)}\rho_{\xi,p}(0).
 \end{aligned}                                                       \tag{8}
```
Since $`D(v)`$ is a nonzero integer, $`0<W_X(v)\le1`$. Each monomial multiplier has absolute value at most one. In particular
```math
|\Theta_{\xi,X,t}(v)|,\ \Gamma_{\xi,X}(v)
       \le W_X(v)\exp\!\left(-\sum_{p\in\mathcal P_\xi(v;X)}
                                        \frac{\tau_p}{2A_{\xi,p}}\right).
                                                                    \tag{9}
```
The first weight may have signs after truncation. The second is positive. All occurrences of $`q_p`$ use finitely many Taylor coefficients, obtainable from (3) of the nonsplit note.

## 4. The rational-point limit

Fix a rational direction $`v`$. If the fiber has a rational point, it reduces on the fiber at every prime outside $`S`$ by properness, so $`\mathcal P_\xi(v;X)`$ is empty. Both weights tend to one, and are exactly one as soon as $`X`$ includes the prime factors of $`D(v)`$.

If an unbranched fiber is irreducible, its Galois group has an element fixing no point. Indeed in a transitive action the average number of fixed points is one, and the identity fixes $`m>1`$. By Chebotarev a positive density of primes detect this absence of a fixed point on the reduction. We may omit the finitely many primes dividing $`D(v)`$, ramifying in the fiber or giving bad specialization. Since $`\tau_p/(2A_{\xi,p})\gg p^{-1/3}`$, (9) gives zero in the limit. For any of the finitely many remaining exceptional directions the weights have limits as well. If the sum in (9) diverges they vanish. Otherwise $`\sum_{p\in\mathcal P_\xi(v;\infty)}\|\rho_{\xi,p}-1\|_1<\infty`$ by (7). The multivariable product is absolutely summable in its coefficients and dominated convergence through the cutoff gives a limit.

Let $`e_\xi=1`$ if $`C_\xi(\mathbb Q)\ne\varnothing`$, and $`e_\xi=0`$ otherwise. The count of rational directions in the box with at least one rational point on the fiber is
```math
e_\xi\,\frac{2\pi d_E}{m\sqrt{R_E}}\,T+O_\xi(\sqrt T)
                                  \qquad(T\ge1).                     \tag{10}
```
Indeed we can count rational points on the covering with multiplicity one at a cost $`O_\xi(1)`$, by §2. On a soluble covering choose a rational origin to identify it with $`E`$. Its degree-$`m`$ bundle is represented by $`(m-1)[O]+[Q]`$ for a point $`Q\in E(\mathbb Q)`$. The Weil height comparison for twice this divisor gives, for the usual projective log height $`h`$,
```math
h(f_\xi(P))=\frac{(m-1)H(P)+H(P-Q)}{2}+O_\xi(1),
```
where $`H`$ is the canonical full abscissa height. This uses $`x_E^*\mathcal O(1)\sim 2[O]`$ and its translate. The free lattice with norm squared $`H`$ has covolume $`\sqrt{R_E}`$, and the sublevel sets differ by a bounded change of squared radius from disks centered at $`Q/m`$ of squared radius $`2T/m`$. Thus the count of points is $`2\pi d_E T/(m\sqrt{R_E})+O_\xi(\sqrt T)`$.

In particular in these degrees there is no division by two from exchanging the points of a quadratic pencil. The choice of the sign of the primitive vector was already accounted for by counting projective directions. The finite exceptions in (10) contribute $`O_\xi(1/T)`$ to (2). Thus after first letting $`t\to\infty`$, both entries in (2) have leading value $`e_\xi\,2\pi d_E/(m\sqrt{R_E})`$ with error $`O_\xi(T^{-1/2})`$. The soluble fraction is $`1/\#\mathcal X[m]`$ by the Selmer exact sequence, giving the first iterated limit of (4). The trivial class ensures a nonzero denominator for sufficiently large $`T`$.

### Uniformity along $`T=t`$

The following details are only needed for the explicit path. For any unbranched rational fiber in the box let $`K`$ be its splitting field. Then
```math
[K:\mathbb Q]\le m!,\qquad
              \log|\Delta_K|\ll_\xi 1+T .
```
To see the ramification assertion, spread out the finite étale cover away from the branch polynomial over a localization of the integers. Outside the fixed exceptions and the primes dividing the specialized branch polynomial, the fiber is finite étale with its unramified permutation action giving the points on the reduction. The polynomial is homogeneous of degree $`2m`$ and its value has log size $`O_\xi(1+T)`$. For a Galois field of degree $`d`$, ramification at $`p`$ costs discriminant exponent at most $`d(1+v_p(d))`$ by the local different bound. This proves the assertion.

For an irreducible fiber choose a derangement class. For clarity we use the standard effective Chebotarev theorem of Lagarias and Odlyzko, in the same range as [`toric-cutoffs.md`](toric-cutoffs.md). At bounded degree and $`\log X\gg_m(1+\log|\Delta_K|)^2`$ the count through $`X`$ is at least
```math
\frac{1}{m!}\big(\operatorname{Li}(X)-\operatorname{Li}(X^\beta)\big)
             -O_m(X\exp(-c_m\sqrt{\log X})),
```
where the subtracted integral may be omitted in the absence of an exceptional zero $`\beta`$ of $`\zeta_K`$. The only lower bound needed is $`1-\beta\gg_m |\Delta_K|^{-C_m}`$ for some $`C_m`$. Here is one justification. The class number formula gives $`\operatorname{Res}_{s=1}\zeta_K(s)\gg_m|\Delta_K|^{-1/2}`$. The regulator is bounded below in bounded degree since every nontorsion unit has logarithmic embedding of norm bounded below by Northcott's theorem, and lattice packing bounds the covolume below. The roots of unity have bounded order in bounded degree. Meanwhile $`(s-1)\zeta_K(s)`$ and its derivative on $`[3/4,1]`$ are $`O_m(|\Delta_K|^{C_m})`$ by the usual convexity bound and Cauchy's estimate. The polynomial bound follows directly on a fixed neighborhood by the Euler bound at real part two, the functional equation at real part $`-1/2`$, Stirling's formula and the three-lines principle with a polynomial denominator. Applying the real mean value theorem between $`\beta`$ and one gives the claimed lower bound for $`\beta\ge3/4`$. Smaller $`\beta`$ are harmless.

At $`T=t,\ X=2^{t^4}`$, the difference of logarithmic integrals is $`\gg_\xi X\exp(-C_\xi t)/\log X`$, since $`1-X^{\beta-1}\gg\min(1,(1-\beta)\log X)`$. Thus at least $`X^{9/10}`$ primes detect the absence of a point for large $`t`$, uniformly, even after removing the $`O_\xi(1+t)`$ exceptions and prime divisors of $`D(v)`$. It follows from (9) that each irreducible fiber contributes at most $`\exp(-cX^{9/10-1/3})`$, negligible after summing over $`O(e^{2t})`$ directions. Each rationally soluble fiber has weight exactly one since $`|D(v)|\le2e^{3t}<X`$. The finitely many remaining exceptions are bounded by one each. This proves the asserted path with $`T=t`$ with its error. Its threshold can depend ineffectively on the exceptional fibers.

## 5. A logarithmic mean with singular factors

We justify the other order of limits. The following estimate applies to any fixed function $`g`$ of the residue directions through the primes $`p\le X`$, with $`|g|\le1`$. It also holds uniformly over such $`g`$ at $`T=\exp(X^2)`$. The weights in (8) after removal of $`W_X`$ are examples. At finite places define $`dv_p`$ as Haar measure of mass one on $`\mathbb Z_p^2`$, and write $`v_p^*`$ here for a primitive pair in this space. Then
```math
\begin{aligned}
  \frac1T\sum_v W_X(v)g(v)
    ={}& I_\infty\prod_{p>X}(1-p^{-2})\\
       &{}\cdot\int g((v_p^*)_{p\le X})
            \prod_{p\le X}|D(v_p^*)|_p^{-2/3}\,dv_p+o(1).
 \end{aligned}                                                       \tag{11}
```
The integral is over the indicated primitive pairs. The error tends to zero for fixed $`X`$ as $`T\to\infty`$, and is $`O(\exp(-cX^2))`$ along the stated path, for some absolute $`c>0`$. The relevant real integral over a shell $`R\le\|v\|_\infty<2R`$, with the factor $`1/2`$ for sign, is $`I_\infty\log 2`$. Indeed take $`x=uy`$ and integrate first in $`|y|`$. The remaining integral is
$`\int_\mathbb R|u(u-1)|^{-2/3}du`$, giving (1) by the substitutions on the three intervals separated by zero and one.

The issue in (11) is that the weights have singularities both over the reals and at each finite place. We detail a bound using only determinants of primitive pairs.

### Rare directions with high concentration

Let $`h=1+\pi(X)`$ be the number of places used including infinity. Put $`R_v=\|v\|_\infty`$ and
```math
a_\infty(v)=\log\frac{R_v}{\min(|x|,|y|,|x-y|)},\qquad
  a_p(v)=v_p(D(v))\log p,\qquad a(v)=\sum_w a_w(v).
```
All are nonnegative. Record at each place which of $`x,y,x-y`$ gives the small factor, choosing one in case of a tie. At a prime only one can be divisible by $`p`$ by primitivity. At the real place the other two factors have size between $`R_v/2`$ and $`2R_v`$. Consequently
```math
a(v)\le 3\log R_v+O(1),\qquad
        W_X(v)\ll R_v^{-2}\exp(2a(v)/3).
```
For two distinct directions with the same recorded choices, writing $`[v,w]`$ for their integer determinant gives
```math
1\le |[v,w]|_\infty\prod_{p\le X}|[v,w]|_p
       \le 2R_v R_w\exp\!\left(-\sum_\nu
                                \min(a_\nu(v),a_\nu(w))\right).     \tag{12}
```
At a finite place this uses the common divisible linear form. At infinity it follows by expressing the determinant using the common small form and either $`x`$ or $`y`$ completing it to a unimodular basis.

The directions with $`a(v)>\tfrac94\log R_v`$ number at most
```math
(Ch)^h(1+\log(2+T)).                           \tag{13}
```
Indeed group $`\log R_v`$ into intervals $`[L,(1+1/32)L)`$ for $`L`$ starting at a sufficiently large absolute constant and growing by that fixed ratio. Partition each $`a_\nu/L`$ into bins of length $`1/(16h)`$, with $`O(h)`$ possibilities per place. Two such high-concentration directions in a common box with the same choices would have $`\sum\min(a_\nu(v),a_\nu(w))\ge (9/4-1/16)L`$, contradicting (12) since $`2(1+1/32)<9/4-1/16`$. The bounded initial range costs an absolute constant. Each direction in (13) contributes at most one by (9) or $`W_X\le1`$.

### Summable tails for the remaining directions

In a shell $`R\le R_v<2R`$, group the other directions by the integers $`b_\nu=\lfloor a_\nu\rfloor`$ and the recorded choices. Put $`b=\sum b_\nu`$. The number in one group is at most $`C(1+R^2e^{-b})`$. In fact their projective real angles are in an interval of length $`O(e^{-b_\infty})`$ on the circle of directions, and two are separated by at least $`e^{\sum_{p\le X}b_p}/(8R^2)`$ using divisibility of the determinant. The same bound holds if the interval is the whole circle.

Multiplying by the weight estimate gives
```math
\ll e^{2h/3}(e^{-b/3}+R^{-2}e^{2b/3})
                    \ll e^{2h/3} e^{-b/6}
```
per group. For the last inequality use $`b\le(9/4)\log(2R)`$, so $`R^{-2} e^{5b/6}\ll1`$. Summing over nonnegative integer tuples and the three choices per place gives an $`O(C^h)`$ bound per shell and $`O(C^h e^{-K/12})`$ on the part with any $`a_\nu>K`$. Here and below $`C`$ may increase by an absolute factor. The corresponding integral tails in (11) are $`O(C^h e^{-K/12})`$ too, by the geometric integrals near the simple zeros at every place, including the real integral. For example one can insert $`\exp(\sum a_\nu/12)`$ in the product integral and use a uniform bound per place.

### The truncated lattice integral

Impose $`a_\nu\le K`$ at every place, where $`K\ge1`$. The finite factors with $`g`$, including primitivity at the primes through $`X`$, now form a periodic function modulo
```math
M=\prod_{p\le X}p^{1+\lfloor K/\log p\rfloor},
          \qquad \log M\le h(K+\log X).
```
Its absolute value is at most $`\exp(2hK/3)`$. On scaling to the real shell of radii one and two the remaining real function, with its factor $`R^{-2}`$ removed, is piecewise Lipschitz with bounds $`O(\exp(CK))`$ on its size and Lipschitz constants and a bounded number of polygonal pieces of bounded perimeter. These statements follow from the three linear forms and their lower bounds on the retained region. The bounds hold also for a partial shell ending at $`e^T`$.

For precision, impose primitivity away from $`M`$ by the sum of $`\mu(d)`$ over common divisors prime to $`M`$. Only $`d\le2R`$ occur. In each residue class modulo $`M`$ this gives a grid of spacing $`dM/R`$ on the scaled shell. The error in its unnormalized Riemann sum is at most $`C\exp(CK)(1+R/(dM))`$ by boundary squares and the Lipschitz bound on the other squares. Sum over $`d\le2R`$ and at most $`M^2`$ classes, restoring the factor $`R^{-2}`$ and the bound on the finite factors. The main term has the periodic mean by the Chinese remainder theorem and the integral on the real shell. Extending the sum of $`\mu(d)/d^2`$ to infinity costs $`O(1/R)`$ times the bounds, and gives $`\prod_{p>X}(1-p^{-2})`$. Thus a bound for the full error per shell is
```math
C\exp(C h K) M^2 (1+\log(2R))/R .                 \tag{14}
```
Dividing by two accounts for the sign, since the factors are even.

For fixed $`X,K`$ sum (14) over shells, divide by $`T`$ and let $`T\to\infty`$. Equations (13) and the summable tails then allow $`K\to\infty`$. For $`T=\exp(X^2)`$ take $`K=X^2`$. Discard first the shells with $`\log R\le X^5`$. By (13) and the bound $`O(C^h)`$ per shell for the other directions, their normalized contribution is
```math
\ll T^{-1}\left((Ch)^h(1+\log(2+T))+(1+X^5)C^h\right)
                              \ll e^{-cX^2}.
```
The same holds for the discarded integral. On the remaining shells use (14) with $`\log M=O(X^3)`$. The tail estimate and (13) together cost $`O(e^{-cX^2})`$ after normalization. This proves (11) in both regimes, including the asserted uniformity.

## 6. The analytic limit

Apply (11) to the residue functions in (8). The dependence on each $`\mathcal N_{\xi,p}`$ is locally constant. In the integral we can apply $`\mathcal T_{X,t}`$ after multiplying the single-prime integrals because the retained coefficients are a finite list. For $`X>\max S`$ the primitive local masses are
```math
\begin{array}{c|c}
   p\in S &(1-p^{-1})T_p\\
   p\le X,\quad p\notin S &(1-p^{-2})U_p(q_p)\\
   p>X &1-p^{-2}.
 \end{array}
```
In the constant term replace $`U_p(q_p)`$ by one. Put
$`U_X(t)=\sum_{n\le X}c(n)n^{-1/t}`$ as in (8) of the nonsplit note, where $`c(n)`$ is multiplicative, with local series $`U_p`$ off $`S`$ and one on $`S`$. The preceding calculation gives
```math
M_\xi(T,t)=H_S U_X(t)+o(1),\qquad
             N_\xi(T,t)=H_S+o(1).                                  \tag{15}
```
Here we first take $`T\to\infty`$ for fixed $`t`$, or take $`T=\exp(X^2)`$ with the error of (11). In both cases the main terms are identical on every Selmer class, soluble or otherwise.

By (7) and (8) of the nonsplit note,
```math
U_X(t)=J_S C_E(1+O_{E,S}(1/t))
                    +O_{E,S}\big(X^{-1/t}(1+t+\log X)^4\big).
```
This uses modularity in the coefficient cutoff and the two zeta factors of the local series. In particular it requires no convergence claim for an Euler product at the central point. Substitution in (3) proves the second line of (4), since $`X=2^{t^4}`$. The mixed moment retains the sign of the analytic coefficient. Neither positivity of the leading coefficient nor finiteness of $`\mathcal X`$ was used in (4).

## 7. Which local weights are forced on quadratic pencils?

Here is a separate calculation on genuine quadratic pencils, including the residual pencils after a contact of order $`m-2`$. Fix an odd good prime and a locally soluble curve. After choosing a local origin its degree-two system is $`|[O]+[W]|`$. Use coordinates with a smooth integral double-cover model $`Y^2=F(x,y)`$, where $`F`$ is a binary quartic with simple branch values modulo $`p`$. Such coordinates follow by extending the two sections $`O,W`$ of the good elliptic model, using their degree-two linear system on both fibers, and splitting the trace of the finite flat double cover in odd characteristic. The trace-free summand is $`\mathcal O(-2)`$ by genus one, giving the quartic equation. This includes equal reductions of the two sections.

Use the projective measure of §3 and integrate $`|F|_p^{-1/2}`$ over the four squareclasses of $`F`$. For $`\epsilon`$ a nonsquare unit and $`b_p`$ the number of rational branch points modulo $`p`$, the respective integrals are
```math
\begin{array}{c|cccc}
  \text{class}&1&\epsilon&p&p\epsilon\\ \hline
  \text{integral}&(1+p^{-1}-a_p/p)/2&(1+p^{-1}+a_p/p)/2&
                    b_p/(2\sqrt p)&b_p/(2\sqrt p).
 \end{array}                                                        \tag{16}
```
Indeed off the branch locus the split and nonsplit counts are $`(p+1-a_p-b_p)/2`$ and $`(p+1+a_p-b_p)/2`$. On each branch disk $`F`$ is a local parameter in the primitive chart. Summing over strictly positive even valuations gives $`1/(2p)`$ for each unit class, and over odd valuations gives $`1/(2\sqrt p)`$ for each ramified class. This proves (16).

Suppose the weight is one times $`|F|_p^{-1/2}`$ on the split class, with fixed nonnegative multipliers $`u,v,w`$ on the other three classes. Require the resulting integral to be independent of the marked local system. If $`\#E[2](\mathbb F_p)>1`$, the branch number can be zero or $`\#E[2](\mathbb F_p)`$, since the branch points solve $`2P=W`$. Both cases occur by reduction and the image size of multiplication by two on the finite group. They occur even on the trivial degree-$`m`$ covering for odd $`m\ge5`$ when the local mark varies, since then $`W=-(m-2)P_{\rm mark}`$ varies over all classes modulo two. For $`y^2=x(x-10)(x-17)`$ the two possible numbers are zero and four at every odd good prime. Thus (16) forces
```math
v=w=0,\qquad u\ \text{arbitrary nonnegative}.    \tag{17}
```
In fact equality of the integrals gives $`v+w=0`$. The unramified term is already independent of $`W`$. This is a statement about common squareclass multipliers in good integral coordinates. It imposes no constancy for weights depending on the individual marks in other ways.

## 8. Even full endpoint data leave global freedom

In (7) all locally soluble models have the same calibrated integral for every $`q`$. The following perturbation respects that compatibility, the boundedness in (9), **every real derivative at $`q=1`$**, and Taylor segments of growing length at $`q=0`$. It preserves the entire arithmetic conclusion while changing the analytic coefficient by an arbitrary prescribed positive factor. This concerns the force of compatibility and boundary data alone. In particular the perturbation changes the original local reflection solution, which has a prescribed recurrence at every depth.

For fixed real $`\alpha`$, at all sufficiently large primes outside $`S`$ replace $`U_p(q)`$ by
```math
\widetilde U_p(q)=U_p(q)
                   \left(1+\frac{\alpha}{p}F_0(q^{k_p})\right),
       \qquad k_p=\lfloor\log p\rfloor,\qquad
       F_0(q)=q\exp\!\left(-\frac{1}{\sqrt{1-q}}\right).            \tag{18}
```
The square root is principal in the open unit disk. The function is smooth on the closed disk when defined by zero at one, with all derivatives zero there. In fact $`\Re (1-q)^{-1/2}\ge 2^{-1/2}|1-q|^{-1/2}`$, dominating the polynomial factors in every derivative. Consequently its Taylor coefficients are absolutely summable, by twice integrating its boundary Fourier coefficients by parts. Composition with $`q^{k_p}`$ keeps their absolute sum and makes the first possible change in degree $`k_p`$. The real smoothness of $`U_p`$ up to one was proved in §2 of the nonsplit note. Thus all the endpoint assertions hold. The perturbation costs $`O_\alpha(1/p)`$ in the coefficient norm, so starting sufficiently far out preserves all bounds of §3 without changing $`S`$.

Write $`f(u)=F_0(e^{-u})`$. It is flat at zero and decays exponentially with its derivatives at infinity. The product of the extra factors at $`q=p^{-z}`$, real $`z\downarrow0`$, satisfies
```math
\log\prod_{p\ {\rm changed}}
       \left(1+\frac{\alpha}{p}f(z k_p\log p)\right)
       =\frac{\alpha}{2}\int_0^\infty f(u)\frac{du}{u}
                                    +O_\alpha(\sqrt z).             \tag{19}
```
Constants here may depend on the fixed starting prime. To verify this, take it large enough that all factors are positive. Terms beyond the first in the logarithm cost $`O_\alpha(z^2)`$ by $`f(u)\ll u`$ and $`\sum_p p^{-2}(\log p)^4<\infty`$. Replacing $`k_p`$ by $`y=\log p`$ costs at most a constant times
$`\sum_p p^{-1}zy\exp(-zy^2/2)=O(\sqrt z)`$
over the changed primes, by summing dyadic blocks in $`y`$ and Mertens' theorem. Indeed the derivative is $`O(e^{-u})`$ and $`k_p\ge y/2`$. Now integrate $`f(zy^2)`$ against
```math
\sum_{\log p\le y}\frac1p=\log y+C+O(1/y).
```
Partial integration bounds the error by a constant times
$`z\int_0^\infty|f'(zy^2)|\,dy=O(\sqrt z)`$
plus a negligible endpoint term. The main integral with $`dy/y`$ gives (19).

This evaluation passes to the total integer cutoff. The extra product has absolutely convergent Dirichlet series for $`\Re z>0`$, and the sum of absolute coefficients through $`x`$ is bounded by
```math
\prod_{p\le x}\left(1+\frac{|\alpha|\|F_0\|_1}{p}\right)
                    \ll_\alpha (1+\log x)^{C_\alpha}.
```
Convolving with the partial-sum bound $`O_{E,S}((1+\log x)^4)`$ of §4 of the nonsplit note gives a bound by a fixed power of $`1+\log x`$ for the new partial sums. Partial summation gives the same negligible tail at $`X=2^{t^4},\ z=1/t`$. Therefore $`Z_m^{\rm an}`$ is multiplied by
```math
\exp\!\left(\frac{\alpha}{2}
                             \int_0^\infty f(u)\frac{du}{u}\right),
```
with relative error $`O_\alpha(t^{-1/2})`$ in this multiplier. The integral is finite and strictly positive. The constant terms $`\Gamma`$ are unchanged. The mixed moment on the rational-point path has the same limit by §4 and the unchanged estimates in §3. Thus (5) requires information about the full family of local values and their global summation beyond these compatibility conditions.

## 9. Finite checks

The companion [`incidence-character-pencil-weight-check.py`](../checks/incidence-character-pencil-weight-check.py) uses $`E:y^2=x(x-10)(x-17)`$ and the degree-five function
```math
g=\frac{(x+1)y}{x^2+1}.
```
Its poles are the four points over $`x^2=-1`$ and the origin, each simple. The polynomial for its five critical abscissas is
```math
x^5-x^4-111x^3-615x^2+456x+170.
```
This follows by differentiating $`g^2`$ in $`x`$ away from its zeros and poles. At each of the six primes below the script checks that all five roots are distinct, yield nonzero finite $`g^2`$ values and have distinct $`g^2`$ values from one another. Thus there are ten simple branch values over the algebraic closure, exhausting the ramification. This pencil supplies a degree-five example over the rationals too.

| $`p`$ | $`a_p`$ | $`\#\mathcal N_p`$ | branch count for $`(y+12)/(x-1)`$ |
| ---: | ---: | ---: | ---: |
| 12043 | 184 | 4533 | 0 |
| 12373 | 110 | 4642 | 4 |
| 13259 | 80 | 4918 | 0 |
| 13337 | 2 | 4882 | 4 |
| 13399 | 24 | 4942 | 0 |
| 15361 | -10 | 5760 | 4 |

The two quadratic tests use $`x`$ and $`(y+12)/(x-1)`$. The latter has discriminant $`(26+t^2)^2-4(t+12)^2`$ on the line of slope $`t`$ through $`(1,-12)`$ after removing that point. The unit-class masses in (16) are checked by exact rational arithmetic. The tests also check (7) at five arguments and evaluate the first-degree truncation on the six primes by all 64 choices of which sets $`\mathcal N_p`$ occur. After dividing by the product of $`B_p`$, the values for $`t=3,6,24`$ were $`1.001361300,\ 1.006547269,\ 1.021264030`$. The half-integral in (19) was approximately $`0.15286735025`$ by numerical quadrature. These last computations use floating point, and none of the finite tests establishes (5).
