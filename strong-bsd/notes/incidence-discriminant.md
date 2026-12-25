# Discriminant phases and the split part of the incidence series

Use the pencil normalization in [`incidence-tube.md`](incidence-tube.md). This note treats the original Euler weights at the incidence face $`s=2`$, including their dependence on the rational pair. Angular phases followed by a frequency projection select the rationally split pairs. After removing incidence, the selected series divided by the incidence scalar $`\mathcal Z^S(a,b)`$ is holomorphic for $`\Re a,\Re b>0`$. Its positive-real asymptotic gives the absolute rational-pair mass, with the finite torsor factor when using a Selmer mask. The projection also destroys the double height residue. Section 7 explains the resulting limitation for strong BSD.

## 1. The selection by frequencies

Write $`F(v,w)`$ for a smooth integral $`(2,2)`$ model with finite projections and $`\Delta_1(v),\Delta_2(w)`$ for the two binary quartic discriminants. We use primitive integer directions modulo independent signs. Put $`L(v)=\|v\|_2`$. Let $`S`$ include the exceptional primes of the tube note. Put
```math
H_p(a,b,s;v,w)=H_p^*(p^{1-2a},p^{1-2b},p^{1-s};v,w)
```
in the three original variables $`A,B,C`$. For a bounded angular test $`f`$ write
```math
\mathcal B^S_f(a,b,s)=\sum_{v,w}^{\circ}
   \frac{f(v,w)}{L(v)^{2a}L(w)^{2b}}
           \prod_{p\notin S}H_p(a,b,s;v,w).                         \tag{1}
```
The circle requires $`F(v,w)\ne0`$ and both discriminants to be nonzero squares in $`\mathbb Q`$. Thus the two fibers separately split over $`\mathbb Q`$. Initially take all three real parts large.

Here is an extraction of (1) from the original family $`\mathcal H`$. Use real angular cutoffs to the region of positive discriminants and nonzero incidence polynomial, and a finite smooth partition into charts where fixed integral linear forms $`l_1(v),l_2(w)`$ are nonzero. Start with compact supports inside the indicated regions. On each chart set
```math
n=\frac{\sqrt{\Delta_1(v)\Delta_2(w)}}{l_2(w)^2},
 \qquad m=\frac{l_2(w)^4}{l_1(v)^2}
                   \sqrt{\frac{\Delta_1(v)}{\Delta_2(w)}} .
```
They have bidegrees $`(2,0)`$ and $`(0,2)`$. In the unprojected angular series replace $`(a,b,s)`$ by
$`(a-i\tau,b-i\sigma,s+i\tau+i\sigma)`$ and multiply the angular test by
```math
(n/L(v)^2)^{i\tau}(m/L(w)^2)^{i\sigma}.
```
The powers in this angular test are well defined on the real projective directions. Retain all frequencies $`r^{i\tau}z^{i\sigma}`$ with
```math
(r,z)\in \mathcal D=\{(r,z)\in\mathbb Q_{>0}^2:
                                         r/z\in\mathbb Q^{\times 2}\},
```
and sum the retained coefficients at $`\tau=\sigma=0`$. Equivalently each coefficient can first be taken by its ordinary two-variable mean.

The kernel monomial $`A^iB^j C^h`$ at a prime contributes the frequencies $`p^{2i-h},p^{2j-h}`$, a pair in the subgroup $`\mathcal D`$. The shifted height and test contribute exactly $`n,m`$. Thus every monomial of a given rational pair survives or every one is lost. Since
```math
n/m=\Delta_2(w)\,l_1(v)^2/l_2(w)^6,
```
membership first forces $`\Delta_2(w)`$ to be a square and then $`\Delta_1(v)`$ to be a square. Conversely those two conditions suffice. Squares of linear forms in the phase correction preserve this implication.

Absolute expansion in the initial domain follows from the bound (B) of the tube note and its radial terms. Hence averaging and summing the selected coefficients are justified there. One can sum the charts and remove the cutoffs by dominated convergence on the rational pairs, with the cutoffs tending to one where both discriminants are positive and $`F\ne0`$. The result is (1). No average of a continued series on a new vertical plane is being taken. This projection uses frequencies outside $`S`$. The obstruction in [`incidence-height-mean.md`](incidence-height-mean.md) applies to a smaller frequency set.

For the rest of the note assume the incidence curve is an elliptic curve $`E/\mathbb Q`$ with a rational origin. Write $`h=2\widehat h`$ and use the free height lattice $`M`$, Gram determinant $`R_E`$, rank $`r`$, and torsion order $`d`$ as in [`incidence-selmer-mass.md`](incidence-selmer-mass.md).

## 2. Local normalization at $`s=2`$

Let $`u=a+b`$ and $`Z=\zeta^S`$. Use the incidence scalar from (14) of the tube note,
```math
\begin{split}
 \mathcal Z^S(a,b)
 &=\prod_{j\ge1}\frac{Z(4ju)Z(2+4ju)}{Z(2ju)Z(1+2ju)}\\
 &\qquad\cdot\prod_{j\ge0}
   Z(2a+2ju)Z(1+2a+2ju)Z(2b+2ju)Z(1+2b+2ju).
 \end{split}                                                       \tag{2}
```
Its individual Euler factor $`\mathcal Z_p`$ is holomorphic and nonzero on the product of right half-planes $`\Re a,\Re b>0`$. On this domain the global expression is meromorphic. For $`p\notin S`$ set
```math
\lambda=p^{-1},\quad x=p^{-2a},\quad y=p^{-2b},\quad
  q=xy,\quad A=x/\lambda,\quad B=y/\lambda,\quad C=\lambda .
```
We distinguish the four scalar coordinates $`(f_0,a_1,b_1,c_1)`$ of (5) of [`incidence-four.md`](incidence-four.md) from the test and the exponents. With $`D=v_p(F(v,w))`$, the angular function $`W_\lambda`$ is
```math
W_\lambda=(1+\lambda)(1-\lambda^D)/\lambda.
```
Put $`\gamma=(1+\lambda)^{-1}`$, $`\omega=\lambda\gamma^2|E(\mathbb F_p)|`$, $`\kappa_p=\omega-2\gamma`$. The local weight at any incident pair is
```math
\begin{split}
 H_*&=f_0+c_1((1+\lambda)/\lambda-\omega)
                  -\kappa_p(a_1+b_1-2c_1),\\
 (1-\lambda)H_*&=\mathcal Z_p(a,b).                                \tag{3}
 \end{split}
```
Indeed $`U_v(B,\lambda)`$ and $`U_w(A,\lambda)`$ vanish at either root by (20) of [`incidence-recursion.md`](incidence-recursion.md) substituted into (1) of the four-coordinate note. The second identity is (18)–(19) of the recurrence note. These identities start at large real parts and extend by the local formulas below.

For an arbitrary split pair the normalized local weight becomes
```math
\begin{split}
 K_p(v,w)&=\frac{H_p(a,b,2;v,w)}{\mathcal Z_p(a,b)}\\
 &=\frac{1}{1-\lambda}\left(1-\frac{(1+\lambda)c_1\lambda^{D-1}}{H_*}
    +\frac{(a_1-c_1)U_v+(b_1-c_1)U_w}{H_*}\right).
 \end{split}                                                       \tag{4}
```
At $`p\nmid F(v,w)\Delta_1(v)\Delta_2(w)`$ call this $`K_p^0`$. At such a prime $`D=0`$ and both $`U`$'s are zero. We establish estimates uniform in every valuation, including simultaneous exceptional valuations.

## 3. A uniform estimate in a split quadratic fiber

For $`U_v`$ fix the primitive split quadratic $`Q=F(v,\cdot)`$ and the second argument $`w`$. In the notation of (8) of the recurrence note, $`N_{j,l}`$ counts projective roots modulo $`p^j`$ restricted to the class of $`w`$ modulo $`p^{j-l}`$ if $`j>l`$. Otherwise it counts all roots, denoted $`N_{j,\infty}`$, with the depth-zero convention $`N_{0,l}=1`$. Put
```math
S_l=\sum_{j\ge0}\lambda^j N_{j,l},\quad
 S_\infty=\sum_{j\ge0}\lambda^j N_{j,\infty},\quad T_l=S_l-S_\infty .
```
Here $`S_0=L_\lambda=\sum_{j=0}^D\lambda^j`$. If the two roots have determinant valuation $`m`$, the unrestricted counts for positive $`j`$ are $`p^{\lfloor j/2\rfloor}`$ for $`j\le2m`$ and $`2p^m`$ for $`j>2m`$. This follows by factoring the primitive quadratic into the two primitive brackets times a unit and counting the one or two root disks. Summing gives
```math
S_\infty=\frac{1+\lambda}{1-\lambda},\qquad
         |T_l|\le 2\sum_{j>l}\lambda^{\lceil j/2\rceil}
                    \ll\lambda^{1+\lfloor l/2\rfloor}.
```
Substitute $`(1-\lambda B C^2)G_Q=\sum_{l\ge0}y^l S_l`$ at $`C=\lambda`$ in the four-coordinate formula. The terms involving $`S_\infty`$ cancel because $`(1-\lambda y)S_\infty-y(1+\lambda)=(1-y)S_\infty`$. Hence
```math
U_v=\frac{\gamma(1-y)}{\lambda}
              \sum_{l\ge1}y^{l-1}(T_l-\lambda T_{l-1}),\qquad
 |U_v|\ll|1-y|,\quad |U_w|\ll|1-x|.                               \tag{5}
```
The estimates are absolute for $`|x|,|y|\le1`$. If the discriminant is a unit then $`N_{j,l}=2`$ for $`1\le j\le l`$, and $`N_{j,l}=\mathbf1_{j-l\le D}`$ for $`j>l`$ by simple lifting. This gives $`T_l=\lambda^l T_0`$ and $`U_v=0`$, and likewise for $`U_w`$.

## 4. The diagonal calculation

Use (2)–(3) of [`incidence-diagonal.md`](incidence-diagonal.md), referring to its polynomial $`1-\lambda a_p s+\lambda s^2`$ as $`F_p(s)`$ to avoid conflict with the incidence polynomial. In particular
```math
h_j=\frac{(\lambda;q)_j}{(q;q)_j},\qquad
 D_n=\frac{(q;q)_n}{(\lambda^2;q)_n}
      \frac{1-\lambda^2 q^{2n}}{1-\lambda^2}
          \prod_{j=0}^{n-1}\frac{F_p(q^j)}{F_p(\lambda q^{j+1})}.
```
For $`z^2=x/\lambda,\ w'^2=y/\lambda,\ t^2=q`$ take $`zw't=\!q/\lambda`$. The geometric ratio in (5) of that note is
```math
\lambda |t|\max(|z|,|z|^{-1})\max(|w'|,|w'|^{-1})
                =\max(|x|,\lambda)\max(|y|,\lambda)<1 .
```
The radial denominators are $`(x,\lambda^2y;q)_\infty`$ and $`(y,\lambda^2x;q)_\infty`$, with the standard multiple-argument product notation. Thus the local series are holomorphic for $`\Re a,\Re b>0`$.

Put
```math
\begin{split}
 S_n^\sharp(\eta)&=\sum_{j=0}^n h_j h_{n-j}\eta^j,\qquad
 \eta_x=\lambda/x,\quad \eta_y=\lambda/y,\\
 d_n(\eta)&=(1+\lambda q^n)S_n^\sharp(\eta)
                           -(1+\lambda)S_n^\sharp(q\eta).
 \end{split}
```
The vector formulas, after removing their common radial factor
$`L(q)/(\mathcal D(z)\mathcal D(w'))`$, are
```math
\begin{split}
 \widetilde f_0&=\sum_{n\ge0}q^n D_n S_n^\sharp(\eta_x)S_n^\sharp(\eta_y),\\
 \widetilde a_1&=\sum_{n\ge1}q^n D_n
              \frac{d_n(\eta_x)S_n^\sharp(\eta_y)}{\omega(1+\lambda q^n)},\\
 \widetilde c_1&=\sum_{n\ge1}q^n D_n
        \frac{d_n(\eta_x)d_n(\eta_y)}
               {\omega(1-q^n)(1-\lambda^2q^n)} .
 \end{split}                                                       \tag{6}
```
Obtain $`\widetilde b_1`$ by exchange. The identity
$`(1-q^j)h_j=(1-\lambda q^{j-1})h_{j-1}`$ gives the useful recurrence
```math
d_0=0,\qquad
 d_n(\eta)=\frac{(\eta-\lambda)(1-\lambda^2 q^{n-1})}{1+\lambda}
                S_{n-1}^\sharp(\eta)
          +\frac{\lambda(1+\eta)}{1+\lambda}d_{n-1}(\eta).           \tag{7}
```
Indeed $`S_n^\sharp(\eta)-S_n^\sharp(q\eta)`$ equals
$`\eta(S_{n-1}^\sharp(\eta)-\lambda S_{n-1}^\sharp(q\eta))`$, while
$`S_n^\sharp(q\eta)-q^n S_n^\sharp(\eta)`$ equals
$`S_{n-1}^\sharp(q\eta)-\lambda q^{n-1}S_{n-1}^\sharp(\eta)`$. Eliminate $`S_{n-1}^\sharp(q\eta)`$.

**Boundary estimates.** For real $`0<a,b\le1/4`$, so that $`0<\eta_x,\eta_y\le\sqrt{\lambda}`$, we claim
```math
\begin{split}
 a_1/f_0&=\lambda y(1-x)(1+O(\sqrt\lambda)),\\
 b_1/f_0&=\lambda x(1-y)(1+O(\sqrt\lambda)),\\
 c_1/f_0&=\lambda^2(1-x)(1-y)(1+O(\sqrt\lambda)).
 \end{split}                                                       \tag{8}
```
For either $`\eta`$, positivity gives
```math
\frac{1-q^n}{1+\eta}
 \le\frac{S_{n-1}^\sharp(\eta)}{S_n^\sharp(\eta)}
 \le\frac{1-q^n}{1-\lambda}.
```
For the upper bound compare $`h_{n-1-j}`$ with $`h_{n-j}`$ termwise. For the lower bound use $`1-q^n=(1-q^j)+q^j(1-q^{n-j})`$ in the sum. Thus (7) yields
```math
\frac{d_n(\eta)}{S_n^\sharp(\eta)}
      =(\eta-\lambda)(1-q^n)(1+O(\sqrt\lambda)).
```
In fact after factoring out $`(\eta-\lambda)S_{n-1}^\sharp(\eta)`$ the tail of (7) is $`O(\lambda)`$, by the geometric bound with ratio at most
$`\lambda(1+\sqrt\lambda)/(1-\lambda^2)<1`$ for $`\lambda\le1/3`$.

Normalize the positive summands in $`\widetilde f_0`$ to probabilities $`w_n`$. By Hasse,
$`\omega=1+O(\sqrt\lambda)`$ and $`D_n/D_{n-1}=(1-q^n)(1+O(\sqrt\lambda))`$ uniformly in $`n`$. Consequently
```math
(1-q^n)w_n=q w_{n-1}(1+O(\sqrt\lambda)),
        \qquad \sum_{n\ge1}(1-q^n)w_n=q(1+O(\sqrt\lambda)).
```
All reciprocal estimates here have uniform constants, since $`F_p`$ on the closed unit disk has modulus at least $`(1-\sqrt\lambda)^2`$. Taking these expectations in (6) proves (8).

**Interior estimates.** On compact subsets of $`\Re a,\Re b>0`$ put
```math
m_x=\max(|x|,\lambda),\qquad m_y=\max(|y|,\lambda),\qquad
 \epsilon_p=m_xm_y .
```
These quantities tend to zero uniformly as $`p\to\infty`$. For large primes, $`h_j,D_n`$ are uniformly bounded. Thus
```math
\begin{split}
 |S_n^\sharp(\eta_x)|&\ll (n+1)(m_x/|x|)^n,\\
 |d_n(\eta_x)|&\ll (n+1)|\eta_x-\lambda|(m_x/|x|)^{n-1}\quad(n\ge1),
 \end{split}
```
and likewise for $`\eta_y`$. For the second estimate iterate (7), using
$`1+|\eta_x|\le 2m_x/|x|`$. It follows that $`\widetilde f_0=1+O(\epsilon_p)`$, $`a_1/f_0=O(\lambda m_y)`$, $`b_1/f_0=O(\lambda m_x)`$, and
```math
\frac{c_1}{f_0}=\lambda^2(1-x)(1-y)
                            (1+O(\sqrt\lambda+\epsilon_p)).
```
For the last claim the $`n=1`$ term uses $`d_1(\eta)=(1-\lambda)(\eta-\lambda)`$ and $`D_1/(1-q)=1+O(\sqrt\lambda)`$. The remaining terms are bounded by a constant times $`\lambda^2|1-x||1-y|\epsilon_p`$ by geometric summation. Only large primes require these quotient bounds. At every fixed prime $`H_*`$ is nonzero by (3).

## 5. Continuation and the uniform product

For the ordinary factor put
```math
P_p=\frac{1-\lambda xy}{(1-\lambda x)(1-\lambda y)},\qquad
     P^S(a,b)=\frac{Z(1+2a)Z(1+2b)}{Z(1+2a+2b)}.
```
The product of $`P_p`$ is $`P^S(a,b)`$ in the product of right half-planes. The interior estimates and (3)–(5) give, on every compact subset, for large $`p`$
```math
K_p^0=1+O(\lambda(m_x+m_y+\sqrt\lambda)),\qquad
      K_p(v,w)=1+O(\lambda)
```
at ordinary and arbitrary split pairs respectively. At the remaining finitely many primes (3)–(6) bound $`K_p`$ uniformly in the pair. Thus, with
$`J(v,w)=|F(v,w)\Delta_1(v)\Delta_2(w)|\ge1`$, the product of the $`K_p`$'s on a fixed pair converges normally and is
$`O_\epsilon(J(v,w)^\epsilon)`$ on the given compact subset for every $`\epsilon>0`$. Indeed the exceptional factors are over primes dividing $`J`$.

A split direction is the image of a rational point under the corresponding pencil. Its logarithmic length is $`h(P)+O(1+\sqrt{h(P)})`$ by the degree-two height estimate. Consequently arbitrary positive inverse powers of the lengths sum over the split directions. The polynomial bound just proved now gives
```math
\boxed{\displaystyle
 \frac{\mathcal B^S_f(a,b,2)}{\mathcal Z^S(a,b)}
    =\sum_{v,w}^{\circ}
        \frac{f(v,w)}{L(v)^{2a}L(w)^{2b}}\prod_{p\notin S}K_p(v,w)}
                                                                    \tag{9}
```
with holomorphic right side on $`\Re a,\Re b>0`$. For the initial identification, the off-incidence sum converges directly at $`s=2`$ and $`\Re a,\Re b>1`$ by §3 of the tube note, and restriction to the split pairs preserves the absolute bounds. Then divide by (2) in that region and continue (9). Any poles from the zeta factors of (2) must be handled by this meromorphic identity before evaluation.

For real $`a,b`$ sufficiently small and positive, (3) and (8) give $`H_*/f_0=1+O(\lambda)`$ and
```math
\begin{split}
 K_p^0/P_p&=1+O\bigl(\lambda^{3/2}(1-x)(1-y)\bigr),\\
 K_p(v,w)/P_p&=1+O\bigl(\lambda(1-x)(1-y)\bigr).
 \end{split}                                                       \tag{10}
```
The inversion of $`H_*/f_0`$ follows first for all large primes, then for the remaining ones from its limit one as $`a,b\to0`$. For the first estimate use
```math
(1-\lambda(1-x)(1-y))(1-\lambda x)(1-\lambda y)
            -(1-\lambda)(1-\lambda xy)
     =\lambda^2(1-x)(1-y)(x+y-\lambda xy).
```
For the second, changing $`\lambda^D`$ to one costs $`O(\lambda(1-x)(1-y))`$ in (4). The two $`U`$ terms have the same bound by (5) and (8).

For example the product of $`K_p^0/P_p`$ over any subset of the primes is $`1+O(ab)`$, since $`1-x\le2a\log p`$ and $`1-y\le2b\log p`$. For the actual split pair, the total error obeys
```math
\left|\frac{\prod_{p\notin S}K_p(v,w)}{P^S(a,b)}-1\right|
    \le \exp\!\left(C ab
       \bigl(1+\log^2\log(3J(v,w))\bigr)\right)-1.                  \tag{11}
```
Indeed $`\sum_{p\mid J}(\log p)^2/p\ll 1+\log^2\log(3J)`$. Split the primes at $`\max(3,\log(3J))`$, using Chebyshev's estimate and partial summation below it and $`\sum_{p\mid J}\log p\le\log J`$ above. All estimates in (10)–(11) allow arbitrary enlargement of $`S`$. For $`a=b=u/2`$ and fixed $`S`$ the scalar is $`P^S(u/2,u/2)\sim 2\prod_{p\in S}(1-1/p)/u`$. For varying $`S`$ keep the exact scalar.

## 6. One positive Selmer test

Now assume $`r>0`$. Choose $`T\in E(\mathbb Q)`$ with primitive nonzero free part. Take the usual $`x`$-pencil for the first projection and $`P\mapsto x(P-T)`$ for the second. Their product gives the model above with $`D=2T\ne O`$ in the notation of §1 of [`incidence-selmer-mass.md`](incidence-selmer-mass.md). We use the same primitive height $`L(x(P))`$ in the two directions after translation.

Take even $`k\ge2`$. Write $`G_k=\operatorname{Sel}_k(E/\mathbb Q)`$, $`b_k=|\operatorname{Sha}(E/\mathbb Q)[k]|`$ and $`\kappa_k`$ for the rational Kummer map. At the witnesses of §1 of the Selmer mass note use the sign classes of the local Kummer labels at level $`n=k^2L_0`$. A projective direction modulo the witnesses qualifies if it is the $`x`$-image at every witness of a point with label $`c_p(\eta)`$ for one common $`\eta\in G_n`$. Its projected sign class $`\{\xi,-\xi\}`$ in $`G_k`$ is well defined by the sign lemma there. For $`\chi\in\widehat G_k`$ define $`g_\chi`$ to be zero on nonqualifying directions and
```math
g_\chi=\tfrac12(\chi(\xi)+\chi(-\xi))
```
on the rest. In particular $`x(P)`$ has the sign class of $`\kappa_k P`$ for every rational $`P`$. Include all witnesses in $`S`$ and put
```math
f_k(v,w)=\sum_{\chi\in\widehat G_k}
                         g_\chi(v)\overline{g_\chi(w)} .
```
This is a nonnegative angular function by orthogonality. Its value at $`x(P),x(Q)`$ for rational $`P,Q`$ is
```math
\frac{|G_k|}{2}
       \left(\mathbf1_{P-Q\in kE(\mathbb Q)}
                          +\mathbf1_{P+Q\in kE(\mathbb Q)}\right).  \tag{12}
```

One can require that $`f_k`$ vanish on every tuple incident at a particular witness. Choose an additional good witness $`p_0\nmid 2n`$ with $`T\notin2E(\mathbb F_{p_0})`$. Such primes exist by Chebotarev. The four halves of $`T`$ form a Galois set with no rational point. A transitive action on four points has a fixed-point-free element by the average fixed-point count, and for two orbits of size two the two stabilizer kernels cannot cover the group. A Frobenius in a fixed-point-free class suffices, since the halves reduce étale at such good primes. Add this witness to the test on both columns. Nonzero $`f_k`$ would force the two local point classes to agree up to sign modulo $`k`$, hence agree modulo two. Incidence would instead give their difference modulo two equal to the class of $`T`$. Thus the support is disjoint from this entire local incidence set.

Define
```math
\mathcal D_k^S(u)=
     \frac{\mathcal B^S_{f_k}(u/2,u/2,2)}
         {\mathcal Z^S(u/2,u/2) P^S(u/2,u/2)}
```
and use subscript $`0`$ for the same expression with test identically one, retaining the off-incidence condition of (1). As $`u\downarrow0`$, uniformly in the levels and permitted enlarged sets,
```math
\boxed{\begin{split}
  \mathcal D_k^S(u)&=\frac{d^2}{4R_E}\left(\frac{\pi}{u}\right)^r
       b_k\sum_{\nu\in M^*}e^{-2\pi^2\|\nu\|^2/(k^2u)}
                              \bigl(1+O_E(u+u^{r/2})\bigr),\\
  \mathcal D_0^S(u)&=\frac{d^2}{4R_E}\left(\frac{\pi}{u}\right)^r
                              \bigl(1+O_E(u+u^{r/2})\bigr).
 \end{split}}                                                      \tag{13}
```
The constants may depend on the fixed pencils. Here $`d`$ is the rational torsion order and $`M^*`$ is the dual height lattice.

Indeed the two nonbranch directions have four lifts $`(P,Q)`$ under $`x,x`$. The two terms in (12) contribute equally by negation in the second variable. No incident pair survives that test. The difference constraint alone therefore carries the multiplier $`|G_k|/4`$. With $`L(x(P))^{-u}`$ replaced by $`e^{-u h(P)}`$ in each coordinate, the constrained sum before this multiplier and before omitting branch points is
```math
\frac{d^2}{d_k}\frac{(\pi/(2u))^{r/2}}{\sqrt{R_E}}
            \sum_{v\in kM}e^{-u\|v\|^2/2}
                            (1+O_E(e^{-c/u})),
 \qquad d_k=|E(\mathbb Q)_{\rm tors}/kE(\mathbb Q)_{\rm tors}|.
```
This is completion of the square and Poisson summation on $`M`$, as in (6) of the Selmer mass note, at half the parameter. Apply Poisson summation to the remaining sum on $`kM`$ and use $`|G_k|=d_k k^r b_k`$. If $`P`$ is a branch point then $`2P=O`$, so the constrained sum over $`Q`$ costs at most $`d\sum_{v\in kM} e^{-u\|v\|^2}`$. This gives relative error $`O_E(u^{r/2})`$, and similarly for $`Q`$. Without the mask the branch omissions have the same relative bound. The incidence omissions in that case cost $`O_E(u^{-r/2})`$ in absolute terms since for each $`P`$ there are at most four $`Q`$'s from the combinations of signs and translation by $`T`$.

Finally $`\log L(x(P))=h(P)+O_E(1)`$, giving relative error $`O_E(u)`$. To justify (11) inside these sums, put $`H=h(P)+h(Q)`$. Polynomial growth in the primitive coordinates gives $`\log(3J)\ll_E 1+H`$. For $`0<u<1/2`$,
```math
1+\log^2(2+H)\ll 1+\log^2(1/u)+uH.
```
Use $`e^z-1\le z e^z`$ for $`z\ge0`$ to bound the error after multiplication by $`e^{-uH}`$ by
$`O_E(u^2(1+\log^2(1/u)))e^{-uH/2}`$ for sufficiently small $`u`$. For both unrestricted and constrained Gaussian sums the mass at $`u/2`$ is bounded by a constant times that at $`u`$, uniformly in $`k`$, by the last Gaussian formula and Poisson summation on $`kM`$. This proves (13).

## 7. What the divisor reflection preserves

For primitive rational pairs off incidence put
```math
\delta_S(v,w)=
    \frac{|F(v,w)|_\infty}{L(v)^2 L(w)^2}
           \prod_{p\in S}|F(v,w)|_p,\qquad
 N(v,w)=\prod_{p\notin S}p^{v_p(F(v,w))}.
```
The product formula gives $`N=\delta_S L(v)^2L(w)^2`$. The local divisor equation of §3 of the tube note at $`s=2`$ reads
```math
H_p(a,b,2;v,w)=p^{-v_p(F(v,w))}
                           H_p(a+1,b+1,0;v,w).
```
Thus the reflected form of (9) has exponents $`a+1,b+1,0`$, angular test $`f/\delta_S`$, and the same divisor $`\mathcal Z^S(a,b)`$. Explicitly one replaces the local $`K_p`$ by $`p^{v_p(F)} K_p`$, and the two lengths and test by the indicated shifted ones. The extra finite product is exactly $`N`$, giving equality of each summand. For the initial identity one uses $`\Re a,\Re b>1`$ and the direct off-incidence divisor equation. The right side of (9) then gives the identity on the product of right half-planes after normalization. This handles the possibly singular angular test without a boundedness assumption on $`1/\delta_S`$. It also avoids taking a raw Euler product across poles of (2).

There is an obstruction to deriving the double height residue $`T_f(s)`$ of the original family by this reflection. At fixed $`\Re s>2`$ the split series (1) itself is holomorphic near $`a=b=1`$, so its double height residue is zero. For instance take $`\Re a,\Re b>3/4`$. The terms of local depth zero in $`C`$ sum to the ordinary radial factors $`(1-p^{-2a})^{-1}(1-p^{-2b})^{-1}`$. For positive $`C`$-depth $`l`$ the bound (B) of the tube note gives $`O(p^{1-\Re s})`$ after summation, uniformly in the pair on compact subsets. To see this, bound the coefficient growth there by a polynomial times $`D_0^l`$, where $`D_0`$ is the constant in (B), and use $`|A|,|B|\le p^{-1/2}`$, $`|C|=p^{1-\Re s}`$, $`p>D_0`$. The Euler product is thus bounded absolutely and the sparse height sums converge. The zero residue continues separately as zero. In the original family $`T_{f_k}`$ is nonzero as a meromorphic function by (18) of the tube note, since the angular mean of the nonnegative test $`f_k`$ is positive. Indeed any qualifying rational direction repeated in both columns gives a nonempty open cell of positive value. The reflection on projected terms at $`s=2`$ does not identify this missing mode. Its shifted argument $`s'=0`$ would also place the double residue at $`u=0`$, outside the open domain of (9).

For precision one can combine the quantities into a single remaining comparison. Use $`J_{\rm all},V,C_E,r_a`$ and a zero-free ray of angle $`\alpha`$ as in §4 of the Selmer mass note. Set $`k=m!`$, $`u=1/(k^3(1+|G_k|))`$ and choose $`S=S_k`$ as in §6. Then
```math
\frac{4 e^{-i\alpha r}\mathcal D_0^S(u)^2}
  {V J_{\rm all}(e^{i\alpha}u/2)^2\mathcal D_k^S(u)}
    \ \sim\
 \frac{d^2 C_E}{R_E V b_k}
         \left(\frac{e^{i\alpha}u}{\pi}\right)^{r_a-r}.           \tag{14}
```
Use (13), $`k^2u\to0`$ and the half-step estimate (10) of that note. On a zero-free positive axis one can set $`\alpha=0`$. Since $`u b_k\to0`$, the limit one in (14) is equivalent to rank equality, finiteness of $`\operatorname{Sha}`$ and the strong leading-coefficient formula. The analytic factor can be written with the original three residues by (9) of the Selmer mass note. Establishing this limit independently would require a comparison with the double height residue that survived in the unprojected series.

## Finite checks

The companion script [`incidence-discriminant-check.py`](../checks/incidence-discriminant-check.py) tests 4,096 combinations of valuations in the parity calculation and 216 exact rational instances of the polynomial recursions. It also checks (3) and the ordinary approximation in (10) numerically at 84 choices of a prime, a trace within the Hasse interval and two weights. The maximum observed error in the normalized incidence identity was below $`1.4\cdot10^{-12}`$. These numerical checks use truncated sums and floating point. The bounds in the proof do not use them.
