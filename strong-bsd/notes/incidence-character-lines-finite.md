# A finite test with split lines on one side and no point of the cubic on the other

Use $`E,F,H,C_E,d_E,R_E,c,\Omega_E,D_q`$ of [`incidence-character-lines.md`](incidence-character-lines.md), called the lines note. Assume rational and analytic ranks two. We derive a single-limit test with moduli of order $`Q`$ up to powers $`Q^\epsilon`$ and line coefficients of size at most $`M=Q^\alpha`$, $`0<\alpha<1/9`$. On the frequency side only rational intersection triples contribute to the limit. After Poisson summation every vector on the affine cubic, including zero, may be deleted together with the short off-curve vectors. This leaves an explicit sum over large off-curve vectors for the absolute comparison. We do not evaluate that sum independently in terms of the Tate–Shafarevich group.

Use the arithmetic coefficients $`a_r`$ of $`L(E,s)`$, so the good local factor is $`(1-a_p p^{-s}+p^{1-2s})^{-1}`$. Besides the inputs of the lines note use the standard functional equations and vertical strip polynomial bounds for $`L(E,s)`$, Riemann and Dedekind zeta functions, including the usual convexity bound for fields of bounded degree. No zero hypothesis is needed.

## 1. The finite sum

Use the Mellin transform $`W(s)=\int_0^\infty w(x)x^s\,dx/x`$. Take a real smooth $`w`$ supported in $`(1,2)`$ with
```math
W(0)=1,\qquad W(1/3)=W(-1/3)=0.
```
For example apply $`1-9(x\partial_x)^2`$ to a smooth bump with transform one at zero. Let $`N`$ be the conductor and $`D=\prod_{p\mid N}(1-a_p/p)`$. Define
```math
b_k=\frac1{Dk}\sum_{\substack{r\mid k\\(r,N)=1}}a_r,\qquad
 A(y)=\sum_{k\ge1} b_k w(ky),\qquad
 J_q(m)=\frac1q\sum_{j\bmod q}D_q(jm).
```
Choose $`\chi`$ smooth compactly supported in $`(0,1)`$ with $`\int_0^1 2u\chi(u)\,du=1`$. Put $`T=\log M`$ and
```math
\begin{split}
 Z_Q&=\sum_{q\ge1} A(q/Q)J_q(0),\\
 S_Q&=\frac1{2T^2}\sum_{\substack{m\in\mathbb Z^3\\ \gcd(m)=1}}
    \chi\left(\frac{\log\|m\|}{T}\right)
                  \sum_{q\ge1} A(q/Q)J_q(m).
 \end{split}                                                       \tag{1}
```
All these sums are finite. Both signs are included for $`m`$. For every $`L>0`$,
```math
\boxed{\displaystyle
      Z_Q=-c/2+O_{E,w,L}(Q^{-L}),\qquad
      S_Q=\frac{2 C_E d_E^2}{3R_E}+O_{E,w,\chi,\alpha}(T^{-1/2}).}    \tag{2}
```
Indeed $`B(s)=\sum b_k k^{-s}=\zeta(1+s)L^{(N)}(E,1+s)/D`$ is entire and has a simple zero at zero of leading coefficient $`C_E`$. Thus $`A(y)\ll_L y^L`$ for $`0<y\le1`$, by shifting the Mellin integral to $`-L`$, and $`A(y)=0`$ for $`y\ge2`$. In either sum in (1), $`q<Q^{1-\epsilon}`$ for any fixed $`\epsilon>0`$ may be deleted with error $`O_L(Q^{-L})`$, since $`|J_q|\le q`$. By (6) of the lines note the Mellin integral for $`Z_Q`$ has integrand $`Q^sW(s)\zeta(1+s)\zeta(3s)J_*(s)`$, where the finite correction $`J_*`$ is now a Dirichlet polynomial with $`J_*(0)=c`$. Indeed $`L^{(N)}`$ omits the bad primes, clearing the denominators of the correction in the lines note. The pole at $`1/3`$ is removed by $`W`$. Shift to $`-L`$ to get the asserted value at zero.

## 2. Summing the projected coefficients

Write $`R_q(y)=q\,c_q(y)/\phi(q)`$ with $`c_q(y)=\sum_{a\bmod q}^* e(ay/q)`$, and $`e(x)=\exp(2\pi i x)`$. Orthogonality gives
```math
J_q(m)=q^{-3}\sum_{\substack{X\bmod q\\m\cdot X=0\bmod q}}
                                   R_q(F(X)).                       \tag{3}
```
For primitive $`m`$ let $`H_k`$ count the projective roots of the restricted binary cubic modulo $`p^k`$, as in the lines note, and put $`z=p^{-s}`$. For $`\mathcal J_m(s)=\sum_q J_q(m)q^{-s}`$, the local identity is
```math
(1-z^3/p^2)\mathcal J_{p,m}(s)=
      1-z/p+z^2/p^2+(1-z/p)\sum_{k\ge1}H_k(z/p)^k.                 \tag{4}
```
In fact, with $`P_k`$ the probability of divisibility by $`p^k`$ on the binary plane, the right hand side of (3) at $`q=p^k`$ is $`(pP_k-P_{k-1})/(p-1)`$ for $`k\ge1`$. The primitive part of $`P_k`$ is $`(1-p^{-1})p^{-k}H_k`$. The remaining part is $`p^{-2}P_{k-3}`$ with $`P_j=1`$ for $`j\le0`$. These recurrences give (4). At a prime of simple reduction the right side is $`1+(H_1-1)z/p+z^2/p^2`$.

The argument of §4 of the lines note applies directly to (4). In the distinct case remove $`\zeta(2+3s)\prod_i\zeta_{K_i}(1+s)/\zeta(1+s)`$, with one field per Galois orbit. In the repeated case remove $`\zeta(2+3s)\prod_i\prod_{j=1}^{\mu_i}\zeta(1+js)/\zeta(1+s)`$. At zero on every split line the evaluation $`\sum H_k p^{-k}=3/(p-1)`$ gives $`\mathcal J_{p,m}(0)=(p+1)/(p-1)`$, including at bad primes. Consequently
```math
\lim_{s\to0}s^2\mathcal J_m(s)=u(m)/\zeta(2).            \tag{5}
```
Here $`u(m)=1/\prod_i\mu_i!`$ for split lines, zero otherwise. Multiplying by $`B(s)`$ cancels the denominator $`\zeta(1+s)`$, with no singularities from its zeros. The additional pole from $`\zeta(2+3s)`$ is canceled by $`W(-1/3)=0`$.

We give details of uniformity since there are $`O(M^3)`$ lines and most are nonsplit. Put $`H_m=2+\|m\|`$. A basis of the saturated integral plane has product of lengths $`\ll H_m`$, by two-dimensional lattice reduction and covolume $`\|m\|`$. One can take a shortest vector and reduce a second basis vector along it, giving angle sine at least $`\sqrt3/2`$. Use the corresponding binary cubic $`f`$. It is primitive at every prime by §3 of the lines note. Each coefficient at the $`i`$-th power of the second variable is $`O_E(L_1^{3-i}L_2^i)`$ for the two basis lengths. For distinct roots,
```math
1\le |\Delta_f|\ll_E H_m^6
```
since the discriminant has degree six in each basis vector. Let $`D_K`$ be the product of the absolute field discriminants of the root orbits. We claim that $`a(p)=(v_p(\Delta_f)-v_p(D_K))/2`$ is a nonnegative integer, and
```math
H_k\ll \min(p^k,p^{a(p)})                       \tag{6}
```
uniformly.

Here is a verification. For $`p>2`$, choose a projective point where the binary form is a unit modulo $`p`$ and take this point to infinity. The resulting monic integral polynomial presents an order in the étale root algebra over $`\mathbb Q_p`$. Its index in the maximal order is $`p^{a(p)}`$ by the trace discriminant identity. One may first extend unramified to a residue field of size greater than three and use the same order argument there. The trace discriminant of the maximal order has unchanged valuation under unramified extension, since its integral closure base changes to the product of the unramified extensions of its local factors. This proves the integer assertion also at two.

Factor over a splitting field with each linear form normalized to unit maximum norm, so that the scalar is a unit by the Gauss norm. The sum of the valuations of the three pair determinants is $`v_p(\Delta_f)/2`$ by the discriminant identity. For a projective solution take the closest geometric root as measured by the valuation of its primitive linear factor. Each remaining valuation is at most the pair valuation with that root by the ultrametric inequality. The first valuation is therefore at least $`k-v_p(\Delta_f)/2`$. For $`p\ge5`$ tame inertia on three letters gives field discriminant exponent $`0,1`$ or $`2`$. The possible rational parameters assigned to a fixed root are in a ball of radius $`p^{-k+v_p(\Delta_f)/2}`$ in a unit chart. Their pairwise differences are rational, so the integer radius exponent rounds up. For exponent two the root algebra is a totally ramified cubic field. The three pair valuations are equal by transitivity on unordered pairs. The two valuations bounding the other factors sum to $`v_p(\Delta_f)/3=(2+2a(p))/3`$, whose floor is at most $`a(p)`$. For $`p=2,3`$ the coarser bound suffices since the field discriminant exponent is bounded absolutely in degree at most three. For example a totally ramified extension of degree $`e\le3`$ over an unramified base has different exponent at most $`e-1+e v_p(e)`$ by the derivative of an Eisenstein polynomial, whose leading derivative term cannot cancel terms of different valuations modulo $`e`$. Each ball with positive radius exponent uses a single residue chart, and for nonpositive exponent we may count both charts. This proves (6).

Fix $`0<\delta<1/2`$. On $`\Re s\ge-\delta`$ the series term in (4) is $`O_\delta(p^{\delta a(p)})`$ by splitting at $`a(p)`$. Outside the primes of $`\Delta_f`$, after the above zeta extraction the difference of the local factor from one is $`O(p^{-2+2\delta})`$, by cancellation of the linear term and the bounded degree. At the exceptional primes the reciprocal zeta corrections and $`1/(1-z/p)`$ if needed are bounded by absolute constants for fixed $`\delta`$. The product of these constants costs $`O_\epsilon(H_m^\epsilon)`$ by the elementary divisor bound. Convexity on $`\Re s=-\delta`$ bounds $`\prod_i\zeta_{K_i}(1+s)`$ by $`O_{\epsilon,\delta}(D_K^{\delta/2+\epsilon}(1+|\Im s|)^C)`$, with an absolute polynomial exponent for fixed $`\epsilon,\delta`$. Combining the factors costs at most
```math
H_m^\epsilon D_K^{\delta/2+\epsilon}
                   \prod_p p^{\delta a(p)}\ll_{E,\epsilon} H_m^{3\delta+O(\epsilon)}.
```
For repeated roots use instead $`\delta=1/8`$. Outside the primes where distinct roots meet, (4) after extraction has error $`O(p^{-2+6\delta})`$ by the geometric series for the multiplicities. At the other primes the bound $`H_k\ll p^{k-\lceil k/3\rceil}`$ of the lines note gives bounded local factors. These primes divide a nonzero integer of size $`O_E(H_m^{O(1)})`$, since the primitive linear factors are integral of polynomial height, by the rational root theorem in the two charts, and their nonzero pair determinants detect collisions. The correction thus costs $`O_{E,\epsilon}(H_m^\epsilon)`$.

Shifting the Mellin integral gives, for distinct roots,
```math
\sum_q A(q/Q)J_q(m)
    =\frac{C_E u(m)}{\zeta(2)}
       +O_{E,w,\delta,\epsilon}(Q^{-\delta}H_m^{3\delta+\epsilon}).
                                                                    \tag{7}
```
The repeated-root error is $`O_{E,w,\epsilon}(Q^{-1/8}H_m^\epsilon)`$. In these shifts take $`\delta`$ near $`1/2`$ in the distinct case. Only the pole at zero contributes. The rapid decay of $`W`$ absorbs all vertical polynomial bounds. The distinct-root errors summed over (1) are $`O(Q^{-\eta})`$ for some $`\eta>0`$ by $`9\alpha<1`$. All repeated lines are split and there are $`O_E(T^2)`$ of them by §6 of the lines note, so their total error is also negligible. The mean of $`u(m)`$ from that section and partial summation with $`\chi`$ prove (2).

## 3. The physical sum

Use a smooth dyadic partition $`\sum_{Y=2^j}\psi(r/Y)=1`$ on $`r>0`$, with $`\psi`$ supported in $`(1/2,2)`$. Write
```math
\Psi_Y(x)=\psi(\|x\|)\chi(\log(Y\|x\|)/T)
```
and use the ordinary Fourier transform with exponential $`e(-x\cdot\xi)`$. Only $`1\ll Y\le2M`$ occur, and all Schwartz bounds for the transforms are uniform. Set
```math
K_{q,r}(v)=q^{-4}
          \sum_{g\bmod q}\sum_{\substack{X\bmod q\\rgX=v\bmod q}}
                                R_q(F(X)).
```
These are even in $`v`$. For any fixed $`0<\epsilon<1/3`$, (1) has the alternative evaluation
```math
\boxed{\begin{split}
 S_Q={}&\frac1{2T^2}\sum_Y\sum_{r\le 2Y}\mu(r)(Y/r)^3
       \sum_{q\ge1} A(q/Q)
          \sum_{\substack{v\in\mathbb Z^3,\ F(v)\ne0\\
                         \|v\|>Q^{2/3-\epsilon}/Y}}
                 K_{q,r}(v)\widehat\Psi_Y(Yv/(rq))
                +O(Q^{-\eta}) .
\end{split}}                                                       \tag{8}
```
Here $`\eta>0`$ can depend on $`\alpha,\epsilon`$. All fixed smooth tests and $`E`$ may enter implied constants. We can also truncate the innermost sum at $`\|v\|\le Q^{1+\epsilon}r/Y`$ and require $`q\ge Q^{1-\epsilon}`$ at the cost of a rapid error. In particular (8) can be made finite with all the displayed removals.

Without deletions and without the error (8) follows exactly by applying Möbius inversion to $`\gcd(m)`$, then Poisson summation to each class modulo $`q`$. Indeed $`K_{q,r}`$ is the normalized finite Fourier transform of $`m\mapsto J_q(rm)`$ by (1). There is no zero-vector correction in the Möbius sum since $`\Psi_Y(0)=0`$. The upper truncation and lower modulus cutoff follow by rapid decay and $`|K_{q,r}|\le q`$. We prove the other deletions below. Multiplicativity of $`K_{q,r}(v)`$ in $`q`$ follows by the Chinese remainder theorem since $`R_q`$ is multiplicative in $`q`$.

## 4. Local bounds on the cone

For a prime power modulus $`p^k`$, $`k\ge1`$, write $`u=\min(k,v_p(r))`$ and $`\beta_k=(1-p^{-1})p^{-2k}`$. For $`v=jP`$ with $`P`$ a primitive integer triple put $`\ell=\min(k,v_p(j))`$, allowing $`j=0`$. The local coefficient depends on $`j`$ only through $`\ell`$, since the units preserve the sum. Denote it by $`K_k(\ell)`$, with $`r,p,P`$ understood. For $`\ell=k`$ the value is independent of $`P`$. At every prime it is
```math
K_k(k)=p^u\left[
  \beta_k\sum_{a=u}^{\lfloor 2k/3\rfloor}p^{2a}
   +p^{-k}\sum_{b=0}^{\min(k-u,\lfloor(k-1)/3\rfloor)}
                         \phi(p^b)D_{p^{k-3b}}(0)\right].          \tag{9}
```
Indeed for $`a=v_p(rg)<k`$ there are $`p^u\phi(p^{k-a})`$ choices of $`g`$. The vector $`X`$ is then divisible by $`p^{k-a}`$ and has $`p^{3a}`$ choices. If $`3(k-a)\ge k`$ the character factor is $`p^k`$. Otherwise extracting $`p^{3(k-a)}`$ from the cubic reduces the average to the zero coefficient at modulus $`p^{k-3(k-a)}`$ multiplied by $`p^{3(k-a)}`$. This is the term $`b=k-a`$. The case $`rg=0\bmod p^k`$ has $`p^u`$ choices and gives $`b=0`$.

If $`F(P)=0`$, at every good prime for $`\ell<k`$ we have
```math
K_k(\ell)=p^u\beta_k
                       \sum_{a=u}^{\lfloor 2\ell/3\rfloor}p^{2a}.   \tag{10}
```
In fact a solution with $`a<k`$ requires $`a\le\ell`$, and its lifts have the form
```math
X=p^{\ell-a}(\xi P+p^{k-\ell}Z)
```
for a unit $`\xi`$ and Haar-uniform $`Z`$ in the lift average. The value of $`F(\xi P+p^{k-\ell}Z)`$ is uniform in $`p^{k-\ell}\mathbb Z_p`$ by solving in a smooth coordinate. Thus the primitive character average vanishes if $`3a>2\ell`$, and otherwise has value $`p^k`$ before the normalization in $`K`$. This gives (10).

The following weaker bound works at *every* prime for every primitive $`P`$, on or off the cubic, with integer $`C_p\ge0`$ which is zero outside a finite set.
```math
|K_k(\ell)|\le p^u\beta_k
                \sum_{\substack{u\le a\le\ell\\3a\le 2\ell+C_p}}p^{2a}
                       \qquad(\ell<k).                            \tag{11}
```
At a good prime, if $`F(P)\not\equiv0\bmod p`$, a nonzero contribution needs $`3(\ell-a)\ge k-1`$ and hence $`3a\le2\ell`$. On the smooth reduction the same uniformity as above applies with a shifted coset. For bad primes the gradient of the homogeneous cubic has no common zero on primitive $`p`$-adic vectors, since in characteristic zero Euler's identity would give a singular point. Some partial derivative therefore has valuation at most a fixed $`c_p'`$ there by compactness. Subdivide the ball of radius $`p^{-(k-\ell)}`$ into balls of depth $`k-\ell+c_p'+1`$. On each, varying the selected coordinate gives uniform measure on a coset of an ideal of depth at most $`k-\ell+2c_p'+1`$, with the other coordinates fixed. This follows by factoring out the linear derivative in the Taylor expansion, leaving a unit linear term with higher coefficients in $`p\mathbb Z_p`$. Thus the character average vanishes if $`k-3(\ell-a)>k-\ell+2c_p'+1`$, proving (11).

## 5. Removing zero and every nonzero rational direction

Fix $`0<\delta<1/3`$ and take $`r`$ squarefree as suffices in (8). The following bounds are uniform in $`P`$. By (5) of the lines note, $`|D_{p^k}(0)|\ll_E1`$ for all $`k`$, and at good primes $`D_p(0)=-a_p/p`$. Thus (9) yields
```math
|K_k(k)|\ll_E p^u
 \begin{cases}
 p^{-3/2}, & k=1,\\
 p^{-2}, & k=2,3,\\
 p^{-2k/3}, &k\ge4 .
 \end{cases}                                                       \tag{12}
```
The bound for $`k\ge4`$ follows by summing the geometric series up to the floors. Consequently
```math
\sum_q q^\delta |K_{q,r}(0)|\ll_{E,\delta,\nu} r^\nu
                         \qquad(\nu>0).
```
Indeed the positive local tails for $`p\nmid r`$ are $`O(p^{-1-\gamma})`$ for some $`\gamma>0`$, and for $`p\mid r`$ increase by at most a factor $`p`$. As $`|A(q/Q)|\ll_\delta (q/Q)^\delta`$, zero costs $`O(M^3 Q^{-\delta})`$ in (8), negligible by choosing $`\delta>3\alpha`$.

For a primitive $`P`$ on the cubic define coefficients $`b_{q,r,P}(d)`$, $`d\mid q`$, multiplicatively in $`q`$ by
```math
K_{q,r}(jP)=\sum_{d\mid(q,j)} b_{q,r,P}(d).
```
Thus locally these are $`K_k(\ell)-K_k(\ell-1)`$, with $`K_k(-1)=0`$. Put $`b(d)=b_{q,r,P}(d)`$ inside each local or finite sum. We use the bounds
```math
\begin{split}
 \sum_q q^\delta\sum_{d\mid q}|b(d)|(q/d)^{2/3}&\ll r^\nu,\\
 \sum_q q^{-s}\sum_{d\mid q} b(d)q/d&=\zeta(1+s)L_{r,P}(s),\\
               |L_{r,P}(s)|&\ll r^\nu\qquad(\Re s\ge-\delta).
 \end{split}                                                       \tag{13}
```
The last factor is holomorphic there. To check both assertions, bound the weighted differences at exponent $`\lambda=2/3,1`$ by twice
$`\sum_{\ell=0}^k |K_k(\ell)|p^{\lambda(k-\ell)}`$. Use (12) for $`\ell=k`$. The part with $`\ell<k`$ is
```math
\ll_E p^{u-2k+\lambda k}
                 \sum_{\ell<k}p^{(4/3-\lambda)\ell}
 \ll_E p^{u-2k/3-(4/3-\lambda)}
```
by (11). For $`k=1`$ the first bound gives $`O_E(p^{u-2+\lambda})`$. For $`k=2,3`$ the second bound already suffices for both exponents. These estimates give the first line of (13). For $`\lambda=1`$ the only nonsummable coefficient after weighting by $`p^{\delta k}`$ at $`p\nmid r`$ is at $`k=1`$. At a good prime it equals
```math
(p-1)K_1(0)+K_1(1)=p^{-1}+O(p^{-3/2})
```
before the weight, by (10) and (12). Remove $`\zeta(1+s)`$. At $`p\mid r`$ this $`K_1(0)`$ is zero since $`u=1`$, so the local corrected factors remain bounded by constants, as do the factors at bad primes. This proves (13) by the divisor bound.

Count each primitive $`P`$ up to sign once, so the nonzero multiples use $`j\in\mathbb Z\setminus\{0\}`$. Put $`\theta=P/\|P\|`$. For $`U=rq/(dY\|P\|)`$ the sum on the multiples of $`dP`$ satisfies
```math
\sum_{j\ne0}\widehat\Psi_Y(j\theta/U)
             =U\int_{\mathbb R}\widehat\Psi_Y(t\theta)\,dt+O(U^{2/3}).
```
For $`U\ge1`$ ordinary interval summation has bounded error by the uniform derivative integrals. For smaller $`U`$ use rapid decay. For any $`\gamma>0`$, $`\sum_P\|P\|^{-\gamma}<\infty`$ over the primitive point directions of the cubic by rank two and the height comparison with $`(3/2)H`$. The error now costs $`O(Y^{7/3}Q^{-\delta})`$ per dyadic block before division by $`2T^2`$, by the first line of (13) and summation of $`r^{-7/3+\nu}`$. For the leading term the Mellin integrand contains
```math
B(s)\zeta(1+s)L_{r,P}(s).
```
The pole of the extra zeta function is canceled by the zero of $`B`$. Shift to $`-\delta`$ as before, giving $`O(Y^2 Q^{-\delta})`$ after summing $`r^{-2+\nu}`$ and the point weights. Both bounds are negligible in the claimed range. In particular deleting the entire rational cone here requires the summation in the modulus. The estimate for $`K_1(0)`$ in (13) alone would allow a larger contribution.

## 6. Deleting the short off-curve vectors

For a primitive $`P`$ with $`F(P)\ne0`$ and $`\nu>0`$ we use
```math
\sum_q q^{2-\nu}|K_{q,r}(jP)|
            \ll_{E,\nu} r^{1+\nu} |F(P)|^\nu j^{4/3+\nu}
                                  \qquad(j\ge1).                   \tag{14}
```
It suffices to prove this for small $`\nu`$. At $`p\nmid j`$, terms with $`k\ge1`$ vanish if $`p\mid r`$. Otherwise the only possible $`g`$'s are units, and the exact coefficient is $`p^{-3k}c_{p^k}(F(P))`$. This gives a summable local tail $`p^{-1-\nu}`$ if $`p\nmid F(P)`$, and a bounded geometric majorant otherwise. At $`p^e\Vert j`$, $`e\ge1`$, the terms $`k\le e`$ are bounded by (12), while $`k>e`$ uses (11). After multiplying by $`p^{k(2-\nu)}`$ their total is
```math
\ll_{E,\nu} p^u p^{4e/3}.
```
The factor $`p^u`$ is at most $`p`$ for $`p\mid r`$, and is one otherwise. This proves (14) by the elementary divisor bound.

With $`V=Q^{2/3-\epsilon}/Y`$, insert (14) and $`|A(q/Q)|\ll(q/Q)^{2-\nu}`$. Since $`|F(P)|\ll_E \|P\|^3`$, the total cost in one block before normalization is
```math
\ll Y^3 Q^{-2+\nu}
         \sum_{r\le2Y}r^{-2+\nu}
         \sum_{j\le V}j^{4/3+\nu}(V/j)^{3+3\nu}
       \ll Y^3 Q^{-2+\nu} V^{3+3\nu}.
```
An empty sum costs zero. This is a power saving for $`\nu`$ small depending on $`\epsilon`$. Sections 3–6 prove (8).

## 7. Remaining comparison

Assuming finiteness with $`s_E=\#\operatorname{Sha}(E/\mathbb Q)`$, the desired independent limit of (8) is $`2\Omega_E c s_E/3`$, or equivalently
```math
S_Q+\tfrac43\Omega_E s_E Z_Q=o(1).
```
Neither (8) nor its finite truncation imposes a condition on the rank, regulator or group order of any twist. The removal of the cubic from (8) shows that counting the exact rational directions of the dual variables would miss the whole nonzero limit. This leaves the contribution of the large off-curve vectors to be evaluated by another argument.

The companion [`incidence-character-lines-finite-check.py`](../checks/incidence-character-lines-finite-check.py) evaluates finite identities on $`Y^2=X(X-10)(X-17)`$. It checks 90 projected coefficients, 136 transforms computed in both directions, 36 zero modes and 352 primitive or rational modes by rational arithmetic. It uses the prime powers at most 27 at $`2,3,5,7,11,13,17,19,23`$, with the alternative full transform check restricted to moduli at most 9. These tests cover finite identities only.
