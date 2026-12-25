# The shifted sum in the Green pairing expansion

Use $`N,\chi,P,Q,b_0,L,X_0,Y_0,a(j),b(j),H_n`$ and $`G^i_{h,n}`$ of [`marked-green.md`](marked-green.md). Fix $`n>0`$. Here $`h`$ ranges over the support of $`\lambda_h`$ in that note, which is prime to $`b_0`$. Write
```math
G_h(U)=G^1_{h,n}(U)+G^2_{h,n}(U),\qquad
         G_h=G^1_{h,n}+G^2_{h,n}.
```

We first prove a level-dependent remainder estimate **without** the uniform spectral-gap assumption in §5 of [`marked-green.md`](marked-green.md). For every $`\epsilon>0`$ and $`U\ge 2n`$,
```math
\boxed{\displaystyle
       G_h-G_h(U)\ll_{n,\epsilon}
             h^\epsilon\big(U^{-1/2}
                         +h^{-1/2}U^{-1/4+\epsilon}\big).}           \tag{1}
```
The constants may depend on the fixed auxiliary primes. The estimate applies also to either summand. It narrows the moving interval for inert primes to
```math
U^{1/2-\delta}<\ell\le U^{1+\delta}         \tag{2}
```
for every $`0<\delta<1/2`$.

The rest of this note gives a sufficient centered shifted-sum estimate for replacing the entire cutoff by a series of genuine degree-zero Green pairings. We calculate the density terms in that test. Four local zeros make their total contribution vanish. The later notes [`marked-dispersion.md`](marked-dispersion.md), [`marked-variance.md`](marked-variance.md) and [`marked-three.md`](marked-three.md) prove the centered estimate in (9).

## 1. A uniform norm at level $`Lh`$

For $`z=x+iy`$, put
```math
\Psi_h(z)=yX_0(hz)\overline{Y_0(z)} .
```
This has weight zero on $`\Gamma_0(Lh)`$. We claim
```math
\|\Psi_h\|_{L^2(\Gamma_0(Lh)\backslash\mathbb H,d\mu)}
                           \ll_\epsilon h^\epsilon,\qquad
                         d\mu=dx\,dy/y^2 .                          \tag{3}
```
The argument applies with $`X_0,Y_0`$ interchanged.

For fixed $`s>1`$, use the positive majorants
```math
\mathcal E_s(z)=\sum_{(c,d)\ne(0,0)}
              \frac{y^s}{|cz+d|^{2s}},\qquad
    \mathcal E_s^*(z)=\mathcal E_s(z)-2\zeta(2s)y^s .
```
The second sums over $`c\ne0`$. For $`y\ge1`$ it is comparable to $`y^{1-s}`$, by summing first over $`d`$, with constants depending on $`s`$. For $`0<y\le1`$, $`\mathcal E_s^*`$ is bounded below by a positive constant. Indeed reduction to a fundamental domain bounds $`\mathcal E_s`$ below, giving the assertion for sufficiently small $`y`$. On a compact interval of positive $`y`$ one term with $`c=1`$ and the nearest integer suffices.

For a weight-one form $`A`$ among the finitely many translates $`X_0|_1\sigma`$, $`\sigma\in\operatorname{SL}_2(\mathbb Z)`$, we have $`y|A|^2\ll_s\mathcal E_s`$ by boundedness on the reduced domain apart from linear cusp growth. When the translate has zero constant at infinity one also has $`y|A|^2\ll_s\mathcal E_s^*`$, using its exponential decay for $`y\ge1`$ and comparability of the majorants for $`y\le1`$. The same statements hold for $`Y_0`$.

Integrate over translates of a fixed level-one fundamental domain by representatives $`\gamma\sigma`$, with $`\sigma`$ running over representatives of $`\Gamma_0(L)\backslash\operatorname{SL}_2(\mathbb Z)`$ and $`\gamma`$ over $`\Gamma_0(Lh)\backslash\Gamma_0(L)`$. For the first form write
```math
\operatorname{diag}(h,1)\gamma\sigma
       =\sigma'\begin{pmatrix}u&v\\0&w\end{pmatrix},
         \qquad uw=h,\quad u,w>0,\quad 0\le v<w .
```
For fixed $`\sigma`$ the multiplicity of a particular triangular representative is bounded by $`L`$. Indeed two representatives give the same left $`\operatorname{SL}_2(\mathbb Z)`$-class precisely when the intervening matrix $`\gamma_1\gamma_2^{-1}`$ has lower-left entry divisible by $`h`$. Together with the level condition this gives $`\Gamma_0(\operatorname{lcm}(L,h))`$, of index at most $`L`$ over the finer subgroup $`\Gamma_0(Lh)`$ by the index formula.

At every prime of $`b_0`$, the lower entry of the first column of $`\sigma'`$ vanishes modulo that prime exactly when the corresponding entry of $`\sigma`$ does. This follows from the displayed matrix product, since $`h`$ is a unit there and $`\gamma`$ is upper triangular modulo $`b_0`$. Consequently if $`Y_0|_1\sigma`$ has nonzero constant then $`X_0|_1\sigma'`$ has zero constant by the disjoint split-prime supports of [`marked-green.md`](marked-green.md) §1. This implication only uses the split primes.

With $`z'=(uz+v)/w`$, the normalized square of the integrand is
```math
|\Psi_h(\gamma\sigma z)|^2
        =h^{-1}\Im(z')\,\left|(X_0|_1\sigma')(z')\right|^2
                    \ y\left|(Y_0|_1\sigma)(z)\right|^2 ,
```
where the absolute values on the right apply to the slashed forms. The elementary Hecke identity
```math
\sum_{uw=h}\ \sum_{v\bmod w}\mathcal E_s((uz+v)/w)
              =\left(\sum_{uw=h}u^s w^{1-s}\right)\mathcal E_s(z)
```
holds also for $`\mathcal E_s^*`$, since the leading power has the same eigenvalue. The identity follows by the level-one double coset formula, or by summing the lattice series over all index $`h`$ sublattices. The eigenvalue is $`O_s(h^s)`$. For each $`\sigma`$, sum the majorants using this identity. If $`Y_0|_1\sigma`$ decays at infinity, the full majorant is integrable against $`y\left|Y_0|_1\sigma\right|^2\,d\mu`$ there. Otherwise use the starred majorant, giving $`O_s(y^{-s})\,dy`$ after integration in $`x`$. We obtain $`\|\Psi_h\|_2^2\ll_s h^{s-1}`$, proving (3).

## 2. A short Poincaré series estimate

Let $`\psi`$ be supported on $`Y\le y\le2Y`$, with $`|\psi|\le1`$. Take the weight-zero incomplete Poincaré series $`P_\psi`$ for $`\Gamma_0(Lh)`$ at infinity with seed $`\psi(y)\mathrm e(nx)`$. Then
```math
\|P_\psi\|_2^2\ll_{n,\epsilon}
                  Y^{-1}+h^{-1}Y^{-3/2-\epsilon}.                  \tag{4}
```
To prove this, unfold one of the two copies in its squared norm. The diagonal contributes at most $`1/Y`$. For the other terms group by the positive left lower entry $`c`$, a multiple of $`Lh`$. For each $`d\bmod c`$ prime to $`c`$, the translations by $`d/c`$ unfold the horizontal integral to the whole line. The condition that both heights lie in $`[Y,2Y]`$ forces
```math
c\ll 1/Y,\qquad |x+d/c|\ll 1/c .
```
In the shifted variable the remaining integral is independent of $`d`$, except for the ordinary Kloosterman phase with indices $`n,n`$ up to signs. Thus the Weil bound gives total off-diagonal contribution at most
```math
\ll_{n,\epsilon}\frac1Y
                   \sum_{\substack{c\ll 1/Y\\Lh\mid c}}
                                      c^{-1/2+\epsilon},
```
as asserted. This proof needs no derivative bound on $`\psi`$.

For $`i=1`$ put
```math
\Phi_h(t)=\sum_{m\ge1} b(m)a((m+n)/h)e^{-mt}.
```
The coefficient of $`\mathrm e(nx)`$ in $`\Psi_h`$ at height $`y`$ is
$`y e^{-2\pi n y}\Phi_h(4\pi y)`$.
By (2) and the cutoff integral in [`marked-green.md`](marked-green.md),
```math
G^1_{h,n}-G^1_{h,n}(U)=
         \int_0^\infty \frac{1-e^{-nt}}{t}\,
                                e^{-Ut}\Phi_h(t)\,dt .
```
After $`t=4\pi y`$ this is the unfolded pairing against a seed with vertical factor $`2e^{-4\pi U y}\sinh(2\pi n y)`$. On a dyadic interval $`[Y,2Y]`$ it is bounded by $`O_n(Y e^{-2\pi UY})`$ for $`U\ge2n`$. By (3), (4) and Cauchy–Schwarz the contribution is
```math
\ll_{n,\epsilon} h^\epsilon e^{-2\pi UY}
                  (Y^{1/2}+h^{-1/2}Y^{1/4-\epsilon}) .
```
The sum of these bounds proves (1), and the other term just interchanges the forms.

For $`h>2n`$ the positive indices in (2) of [`marked-green.md`](marked-green.md) have $`m=h j-n`$ with $`j\ge1`$. Directly summing the kernel bound $`\ll_n\min(m^{-1},Um^{-2})`$ up to $`U=h^2`$, then applying (1) for larger $`U`$, gives
```math
|G_h|+\sup_{U\ge1}|G_h(U)|\ll_{n,\epsilon}h^{-1+\epsilon},
                 \qquad G_h(U)\ll_{n,\epsilon}U h^{-2+\epsilon}.    \tag{5}
```
For the second bound absolute values can be taken on the left. Thus the higher prime powers are absolutely summable. Summing (1) over primes up to $`U^{1/2-\delta}`$ and the second estimate of (5) above $`U^{1+\delta}`$, including logarithmic weights and choosing $`\epsilon`$ sufficiently small, proves (2) with total error $`o(1)`$.

## 3. The density calculation

The shifted correlation at an inert prime $`\ell>2n`$ is
```math
C_\ell(j)=a(j)b(\ell j-n)+b(j)a(\ell j-n).
```
We define $`c(j)`$ by the local probabilities below. The definitions, Euler products and vanishing moments are unconditional. Their role as the main term of a uniform prime estimate is the analytic issue in §4.

Write $`a(m)=\sum_{d\mid b_0}A_d r(m/d)`$ and
$`b(m)=\sum_{d\mid b_0}B_d r(m/(Nd))`$, with the coefficients of the split multipliers in [`marked-green.md`](marked-green.md) §1. For a positive $`D`$ prime to three, define
```math
\begin{aligned}
       \rho_{j,l}(t)&=
          \Pr_{u\in\mathbb Z_l^\times}\{v_l(ju-n)\ge t\},\\
       E_{j,l}(d)&=\sum_{k\ge0}\chi(l)^k \rho_{j,l}(d+k)
                                                    \qquad(l\ne3),\\
       \Delta_{j,D}&=
        \Pr_{\substack{u\in\mathbb Z_3^\times\\u\equiv-1\bmod3}}
          \left\{\frac{ju-n}{3^{v_3(ju-n)}}\equiv D\bmod3\right\},\\
       R_{j,D}&=2\Delta_{j,D}\prod_{l\ne3}E_{j,l}(v_l(D)).
 \end{aligned}                                                       \tag{6}
```
Each measure is normalized to probability on the indicated domain, with a possible $`ju=n`$ ignored as a null set. Finally set
```math
c(j)=a(j)\sum_{d\mid b_0}B_d R_{j,Nd}
                      +b(j)\sum_{d\mid b_0} A_d R_{j,d}.            \tag{7}
```
The normalization is relative to the inert primes. The factor two comes from the divisor pairing on the 3-free part of $`(\ell j-n)/D`$ in the expression $`r((\ell j-n)/D)`$. If that 3-free part is $`2\bmod3`$, the divisor sum vanishes. Otherwise the complementary divisors have the same character and the two halves agree apart from a middle square. This explains the proposed density. No asymptotic for the average over $`\ell`$ has been used to define it.

For $`w=v_l(j), v=v_l(n)`$, the probability $`\rho_{j,l}(t)`$ is one for $`0\le t\le\min(w,v)`$. For larger $`t`$ it is zero if $`w\ne v`$, and is $`1/\varphi(l^{t-v})`$ if $`w=v`$. Thus outside the primes of $`3Djn`$,
```math
E_{j,l}(0)=
              1+\frac{\chi(l)l}{(l-1)(l-\chi(l))}.
```
Multiplying by $`1-\chi(l)/l`$ leaves $`1+\chi(l)/(l(l-1))`$, so the product in (6) converges in increasing prime order by the prime number theorem in progressions for the fixed character. Local factors at exceptional primes are bounded in terms of $`n`$, including when $`v_l(j)`$ is unbounded. In particular $`c(j)\ll_{n,\epsilon} j^\epsilon`$.

The useful conclusions are
```math
\sum_{j\le J}c(j)=O_n(J^{1/2}),\qquad
     \sum_{j\ge1}\frac{c(j)}j=
     \sum_{j\ge1}\frac{c(j)\log j}j=0 .                              \tag{8}
```

### Proof of (8)

Consider first the term of (7) with multiplier $`a(j)`$. On its support the 3-free part of $`j`$ is $`1\bmod3`$, since the same holds for all norms and the auxiliary primes are split. The 3-free part of $`j`$ is $`2\bmod3`$ on the support of $`b(j)`$, since $`N\equiv2\bmod3`$. Accordingly in each term $`\Delta_{j,D}`$ depends only on $`v_3(j)`$ for fixed $`n`$. Indeed one may divide by the unit part of $`j`$ in the Haar variable, and the new residue class is determined by this sign. Equivalently $`ju`$ is uniform on the prescribed class at valuation $`v_3(j)`$. The residue of $`D`$ is fixed separately in each term.

The series of each term is a product of local series, allowing that an exceptional local series may have zero constant term. At $`l\in P`$, the $`a`$ multiplier on $`j`$ contributes $`1-(l-1)w`$. The $`b`$ multiplier on the shifted argument contributes
$`E_{j,l}(0)-E_{j,l}(1)=1`$.
Hence the local series in $`z=l^{-s}`$ is
```math
\frac{1-lz}{(1-z)^2}.
```
For $`l\in Q`$ the $`a`$ multiplier on $`j`$ gives one. The other contribution is
```math
E_{j,l}(0)-l E_{j,l}(1)
       =1-(l-1)\min(w,v)-\frac{l}{l-1}\mathbf1_{w=v}.
```
Its generating series is
```math
\frac{1-lz}{(1-z)^2}
                        \left(1-\frac{l}{l-1}z^v(1-z/l)\right).
```
Both vanish at $`s=1`$ for every $`v`$, including when $`l\mid n`$. In the second term of (7) the roles of $`P,Q`$ are interchanged, giving the same four zeros.

At $`l\nmid 3N b_0 n`$, write
$`e_l=1+\chi(l)l/((l-1)(l-\chi(l)))`$. The local series is
```math
e_l+\sum_{w\ge1} r(l^w)z^w
                =e_l-1+\frac1{(1-z)(1-\chi(l)z)} .
```
Upon removing the constant $`e_l`$ and the local factors of $`\zeta(s)L(\chi,s)`$, the remaining factors are polynomials with constant one and other coefficients $`O(1/l)`$. The product of the constants is well defined as in (6). At the finitely many exceptional primes the local series converge absolutely for $`\Re s>0`$. It follows that
```math
\sum_j c(j)j^{-s}=\zeta(s)L(\chi,s)F(s)
```
for $`\Re s>1`$, with $`F(s)`$ an absolutely convergent Dirichlet series in $`\Re s>0`$ vanishing at least to order four at one. This argument uses the sum of the two products, so no nonvanishing of either exceptional part is required.

Writing $`F(s)=\sum f_d d^{-s}`$, convolve with
$`\sum_{m\le Y}r(m)=c_K Y+O(\sqrt Y)`$, the elementary count of points of the hexagonal lattice in a disk divided by six. Since $`F(1)=0`$ and $`\sum |f_d|d^{-1/2}<\infty`$, the contribution of the linear term and the total error are $`O(\sqrt J)`$. This proves the first estimate of (8). It permits ordinary convergence and differentiation of the series at one. The four zeros more than compensate the simple pole of $`\zeta(s)`$, proving both moments.

## 4. A sufficient estimate for the remaining interchange

Here is one explicit arithmetic input that would suffice. It only concerns sums with two long variables or with one short $`j`$-variable, and includes subintervals for partial summation.

**Centered estimate (hypothesis).** For some $`\eta,\sigma>0`$, for $`H`$ sufficiently large, $`1\le J\le H^{1+\eta}`$, and all subintervals $`I\subset[H,2H]`$, $`I'\subset[J,2J]`$, suppose
```math
\left|\sum_{\substack{\ell\in I\\\ell\ {\rm inert\ prime}}}
       \log\ell\sum_{j\in I'}(C_\ell(j)-c(j))\right|
                  \ll_n HJ(\log H)^{-2-\sigma}.                     \tag{9}
```
The bound is relative to the enclosing dyadic lengths. We do not require a saving relative to the length of a very short subinterval.

**Conditional conclusion.** Under (9), the ordinary series in increasing prime order converges and
```math
\lim_{U\to\infty}\sum_h\lambda_h G_h(U)
                            =\sum_h\lambda_h G_h .                  \tag{10}
```
In combination with (3) and (7) of [`marked-green.md`](marked-green.md) this would replace the entire archimedean contribution by a sum of actual degree-zero Green pairings. Higher prime powers already cause no difficulty by (5). The conclusion does not assert absolute convergence at the varying inert primes.

### Proof

For a prime $`\ell>2n`$, set
```math
S_\ell(W)=
           \sum_{j\ge1}\frac{C_\ell(j)}{j(1+\ell j/W)},\qquad
       f(t)=\sum_{j\ge1}\frac{c(j)}{j(1+jt)} .
```
For finite $`W`$ both sums are absolutely convergent. Expanding the logarithms with $`m=\ell j-n`$ gives
```math
G_\ell(W)=\frac{n}{\ell} S_\ell(W)
                                    +E_\ell(W),\qquad
              E_\ell(W)\ll_{n,\epsilon}\ell^{-2+\epsilon}.          \tag{11}
```
Indeed the kernel differs from $`n/(\ell j)-n/(\ell j+W)`$ by $`O_n((\ell j)^{-2})`$. This error is absolutely summable after including the coefficients and the prime weights, uniformly in $`W`$, and has a termwise limit. For each $`\ell`$, (11) therefore defines $`S_\ell(\infty)`$ by its limit without any assumption about sharp partial sums in $`j`$.

By (8) and partial summation,
```math
f(t)\ll_n\min(t^{1/2},t^{-1})\quad(t>0).
```
For small $`t`$, subtract the zero constant sum in (8) and use $`-t\sum_j c(j)/(1+jt)`$ with summatory bound $`O(\sqrt J)`$. For large $`t`$ use absolute convergence. Furthermore
```math
\int_0^\infty f(t)\,\frac{dt}{t}
                     =-\sum_j c(j)\log j/j=0.                       \tag{12}
```
For instance on $`-1/2<\Re s<1`$ the Mellin integral of $`f`$ is regular. In $`0<\Re s<1`$ it is $`\pi\sum_j c(j)j^{-1-s}/\sin(\pi s)`$ by absolute integration. Its value at zero gives (12). The prime number theorem in the fixed progression $`2\bmod3`$ now yields
```math
\lim_{W\to\infty}
         \sum_{\ell\ {\rm inert\ prime}}
                    \frac{\log\ell}{\ell} f(\ell/W)
                       =\tfrac12\int_0^\infty f(t)\,\frac{dt}t=0 . \tag{13}
```
One first restricts $`\ell/W`$ to a compact subinterval of the positive axis. The preceding bounds and the elementary Chebyshev estimate control the two tails uniformly. Deleting finitely many primes does not change the limit.

It remains to interchange the prime sum and limit for the centered expression
```math
\sum_{\ell>2n\ {\rm inert\ prime}}
                  \frac{\log\ell}{\ell}
                         (S_\ell(W)-f(\ell/W)).
```
On $`\ell\in[H,2H]`$ take $`V=H^{2+\eta/3}`$, decreasing $`\eta`$ to at most one if necessary. For $`W>V`$ we may replace $`W`$ by $`V`$ in that block, with total error $`O_n(H^{-\delta})`$ for some $`\delta>0`$. This follows from (1), (11) and the small-argument bound on $`f`$. Indeed after multiplying by the prime weights in (11) the two principal errors are bounded, up to a small power of $`H`$, by $`HV^{-1/2}`$ and $`H^{1/2}V^{-1/4}`$, both negative powers of $`H`$. The same assertion holds for any subinterval of the block. For $`W\le V`$ no change is needed.

Now cut the $`j`$-sum at $`H^{1+2\eta/3}`$ with another error bounded by a negative power of $`H`$. This uses the divisor bound and $`1/(1+\ell j/W)\le V/(Hj)`$. All remaining dyadic $`j`$-blocks fall under (9). On each rectangle the weight
```math
\frac1{\ell j(1+\ell j/W)}
```
is $`O(1/(HJ))`$, and its first derivatives in each variable and their mixed derivative obey the same bound after scaling the variables to unit dyadic intervals. Two partial summations therefore give $`O_n((\log H)^{-2-\sigma})`$ per rectangle. There are $`O(\log H)`$ such rectangles in the prime block. The resulting bound is summable over dyadic $`H`$ and holds uniformly for partial prime blocks and for $`W\to\infty`$. This proves the centered interchange. Combining with (13), (11), and the absolutely summable higher powers proves (10).

A useful distinction is that the uncentered estimate in (9) would generally require a false zero main term for individual fixed $`j`$. The density calculation removes the full proposed main term and shows its actual logarithmic contribution would vanish by the two moments in (8). The proof supplies the moment cancellation and the sufficient distribution test. It does not establish (9), identify the finite local counts with an arithmetic intersection, or relate the resulting series to the regulator of $`E(\mathbb Q)`$.

## 5. Reduction to distribution of a convolution just past the square-root range

We give a second, more familiar sufficient hypothesis for (9). This pins down the required range of moduli and the local restrictions at 3. The hypothesis below is a form of maximal distribution in arithmetic progressions for a prime sequence and a prime convolution. We do not invoke an unproved estimate as a theorem.

For a sequence $`A(m)`$ supported in a fixed multiple of $`[1,X]`$, write
```math
\mathcal E(A;d)=
  \max_{(a,d)=1}\ \sup_{v\ge0}
     \left|\sum_{\substack{m\le v\\m\equiv a\bmod d}} A(m)
             -\frac1{\varphi(d)}
                 \sum_{\substack{m\le v\\(m,d)=1}}A(m)\right| .
```
Fix $`0<\eta\le1/4`$ in (9). It suffices to assume the following estimates with arbitrary fixed $`A_*,B_*>0`$.

* For the ordinary sequence $`(\log l)\mathbf1_{l\ {\rm prime}}`$ on $`[H,2H]`$, the sum of the discrepancies for moduli up to $`H^{1/2+\xi}`$ is $`O_{A_*}(H(\log H)^{-A_*})`$ for some fixed $`0<\xi<1/4`$.
* Put $`X=HJ`$ and take $`H^\xi<J\le H^{1+\eta}`$. Let $`g=g_0 3^t`$, $`g_0\mid n,\ 3^t\le(\log X)^{B_*}`$. Take the Dirichlet convolution of the ordinary prime sequence restricted to $`I`$ with $`a(gj')`$ or $`b(gj')`$ restricted to $`gj'\in I'`$ and either one of the two nonzero classes of $`j'\bmod3`$. Assume that the sum of the discrepancies for this convolution up to $`X^{1/2}(\log X)^{B_*}`$ is $`O_{n,A_*,B_*}(X(\log X)^{-A_*})`$, uniformly for the stated intervals and multipliers.

### Proof of sufficiency

Consider first $`\log\ell\, a(j)r((\ell j-n)/D)`$, where $`D=Nd`$ for a fixed split dilate $`d\mid b_0`$, and restrict to inert primes $`\ell`$. The other term is identical with $`b(j)`$ and $`D=d`$. All constants in this proof can depend on the finitely many $`D`$. We may take $`H`$ large enough that $`\ell j-n>0`$.

For a prescribed logarithmic saving, omit $`j`$ or $`\ell j-n`$ divisible by a power of 3 larger than $`(\log X)^B`$, taking $`B`$ sufficiently large. The first omission costs $`O(X(\log X)^{-A_*})`$ after adjusting $`B`$, by a divisor moment estimate or directly as follows. At a given value $`m=\ell j`$, all terms in absolute value together are bounded by a constant times
$`(\log X)\tau(m)^2\tau(m-n)`$.
The same bound handles the second omission. Apply Cauchy–Schwarz to either exceptional progression and the ordinary fixed divisor moments on $`m\le4X`$, using $`\sum_{m\le4X}\tau(m)^k\ll_k X(\log X)^{O_k(1)}`$. These moment bounds follow by bounding $`\tau^k`$ by a fixed higher divisor function and summing its convolution. The model averages on the omitted $`j`$'s are bounded in the same way from (6).

For the remaining terms write $`m=\ell j`$, $`k=v_3(m-n)`$, $`m-n=D3^k v`$, with $`v\equiv1\bmod3`$. The hyperbola expansion gives
```math
r(v)=2\sum_{\substack{r\mid v\\r^2<v}}\chi(r)
                       +\mathbf1_{v=\square}\chi(\sqrt v),
```
with the last term understood only on squares. The square terms together are $`O_\epsilon(X^{1/2+\epsilon})`$ by counting $`m=n+D3^k t^2`$ and using the divisor bound. The remaining inner conditions on $`r`$, with $`(r,3)=1`$, are exactly
```math
m\equiv n\bmod Dr,\qquad
   m\equiv n+D3^k\bmod 3^{k+1},\qquad m>n+D3^k r^2 .                \tag{14}
```
The modulus $`3^{k+1}Dr`$ is $`O_D(X^{1/2}(\log X)^{B/2})`$. Let $`g`$ be the common divisor of the target residue and this modulus. Its part away from 3 divides $`n`$, and its 3-part has size at most $`3^{k+1}`$. At large $`H`$, $`\ell`$ is prime to $`g`$, so $`g\mid j`$.

Here are details of the reduction at 3 to ensure that the convolution hypothesis applies only to coprime classes. Fix $`t=v_3(j)\le \log_3((\log X)^B)`$ and first divide the non-3 congruence by $`g_0=(n,Dr)`$, writing $`j=g_0 3^t j'`$. If $`t<k+1`$, the second congruence is either impossible or reduces to a coprime product class for $`\ell j'\bmod 3^{k+1-t}`$. If $`t\ge k+1`$, it is either impossible or automatic. In that case use $`\ell j'\bmod3`$ in place of the automatic condition. After fixing $`j'`$ in one of its two nonzero classes modulo 3, impose that the product class is the one forcing $`\ell\equiv-1\bmod3`$, discarding incompatible classes. The non-3 condition is a coprime product class modulo $`Dr/g_0`$, as the removed $`3^t`$ is a unit there. The combined reduced modulus is a multiple of three and bounded by a fixed multiple of the preceding modulus. For fixed $`D,k,t,g_0`$ it determines $`r`$. The inequality in (14) is a lower cutoff on $`\ell j'`$, covered by the maximal form of the estimate.

Consequently the second hypothesis permits replacing each of these reduced coprime progression sums by the average over the units, with total error smaller than any prescribed logarithmic power after increasing the parameters. For $`J\le H^\xi`$, fix $`j`$ instead. The condition on $`\ell`$ reduces to a coprime class modulo a divisor of $`3^{k+1}Dr`$, or is impossible, after imposing $`\ell\equiv-1\bmod3`$. The resulting modulus is at most $`H^{1/2+\xi}`$ for large $`H`$. For fixed $`j,D,k`$ the multiplicity of any reduced modulus is $`O_n(1)`$, since in a compatible non-3 congruence $`(j,Dr)\mid n`$. The first hypothesis gives the required saving after summing the $`j`$-weights by the divisor bound in mean.

To identify the average, expand the coprime sum back into its two variables. Primes dividing the reduced modulus may be restored at negligible cost. Indeed for each $`j,k,r`$, their total logarithmic weight is $`O(\log X)`$, with the factor $`1/\varphi`$ of the reduced modulus. Summing these factors over $`r`$ costs a power of $`\log X`$, since the non-3 part is $`Dr/g_0`$ with $`g_0\mid n`$ and $`\sum_{r\le Y}1/\varphi(r)\ll\log(2Y)`$. The latter follows by expanding $`r/\varphi(r)=\sum_{d\mid r}\mu(d)^2/\varphi(d)`$. The same bound permits replacing the unrestricted prime weight by twice the inert prime weight in every interval by the prime number theorem in the fixed progression modulo three with arbitrary logarithmic saving. For each $`j`$ the resulting conditional unit probability is exactly
```math
\Pr_{u\equiv-1\bmod3}
          \{ju-n\equiv D3^k\bmod 3^{k+1}\}
                         \prod_{l\ne3}\rho_{j,l}(v_l(Dr)).
```
Indeed reducing a linear congruence after its common factors is the Haar measure calculation in (6). Incompatible $`j`$ give zero, including those violating coprimality with the reduced modulus.

It remains to remove the hyperbola endpoint in the density sum. For $`r`$ prime to three put $`B_j(r)=\prod_{l\ne3}\rho_{j,l}(v_l(Dr))`$, taking zero on multiples of three. Then
```math
\sum_{r>Y}\chi(r)B_j(r)
                         \ll_{D,n,\epsilon} j^\epsilon Y^{-1+\epsilon}.
```
To see this, the series of $`\chi(r)B_j(r)`$ factors as $`L(1+s,\chi)`$ times an absolutely convergent Dirichlet series whose coefficient absolute sum at $`s=-1+\epsilon`$ is $`O_{D,n,\epsilon}(j^\epsilon)`$. Away from $`3Djn`$ the remaining local factor is $`1+\chi(l)l^{-s}/(l(l-1))`$. At $`l\mid j`$, $`l\nmid3Dn`$, it is $`1-\chi(l)l^{-1-s}`$. The product of $`1+l^{-\epsilon}`$ over such divisors is $`O_\epsilon(j^\epsilon)`$. The fixed exceptional primes have uniformly bounded local norms by the formula for $`\rho`$ in §3. Convolution and bounded partial sums of $`\chi`$ prove the tail estimate. Since the endpoint from (14) is comparable to $`\sqrt{X/(D3^k)}`$, the total error is negligible. Finally the omitted high $`k`$ in the probabilities cost an arbitrarily small logarithmic error after increasing $`B`$, by bounding the 3-adic mass of $`ju\equiv n\bmod 3^k`$ for $`k>v_3(n)`$. This completes the evaluation of the main term as (6), (7), and proves (9) under the two distribution hypotheses.

The second hypothesis requires control of moduli near $`\sqrt X`$ including the logarithmic factors and the middle divisors in (14). The usual Bombieri–Vinogradov statement restricted below $`\sqrt X/(\log X)^A`$ does not by itself give this step.
