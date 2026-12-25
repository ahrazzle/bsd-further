# Completing two arrays of point differences

**Research draft, 20 December 2026.** The finite tests cover local mark counts, displacement and completion multiplicities. The step from the finite models to the global arrays needs mathematical review. The note has no Lean verification or external review.

Fix
```math
E:y^2=x(x-10)(x-17),\quad S=\{2,5,7,17\},\quad G=E(\mathbb Q).
```
We use the rank, torsion and analytic order calculations of [`cassels-full-analytic.md`](cassels-full-analytic.md) and the two-descent of [`cassels-full-two.md`](cassels-full-two.md) §5. Thus $`G`$ has rank two and torsion group of order $`d_E=4`$ and exponent two, $`L(E,s)`$ has order two at one, the Tamagawa product is $`c=16`$, and $`\mathcal X=\operatorname{Sha}(E/\mathbb Q)`$ has no two-primary part. Put
```math
C_E=L''(E,1)/2,\qquad
  \mathcal B_E=\frac{C_E d_E^2}{\Omega_E c R_E}.
```
Here $`\Omega_E`$ is the full real period and $`R_E`$ uses the full canonical logarithmic abscissa height $`H`$. Use the same height over number fields with absolute normalization.

We give a rational statistic using number fields, arrays of algebraic points on $`E`$, their reductions and their heights. It uses no enumeration of Selmer groups, no count of Weil–Châtelet classes and no choice of a Mordell–Weil basis in its definition. Its limit in a specified order is
```math
\frac{\pi^3}{2\sqrt{17}}\,
                                    \frac{\mathcal B_E}{|\mathcal X|}, \tag{1}
```
with value zero if $`\mathcal X`$ is infinite. The independent comparison needed to obtain $`\pi^3/(2\sqrt{17})`$ is given in §7. We do not prove that comparison. The proof of (1) uses the finite rational scales of [`rational-torsor-scale.md`](rational-torsor-scale.md) and the projective section count of [`divisor-count.md`](divisor-count.md) with fixed compact local restrictions.

## 1. The finite data

Fix an odd $`m\ge3`$ and a real cutoff $`B\ge1`$. Use fields $`K`$ of degree $`m`$, totally real and split completely at every $`p\in S`$. Index their embeddings into $`\overline{\mathbb Q}`$ by $`i`$. Take arrays $`D=(D_{ij})`$ of points of $`E(\overline{\mathbb Q})`$ on these embeddings with
```math
D_{ij}+D_{jk}=D_{ik},\qquad D_{ij}\ne O\ (i\ne j),\qquad
              \sigma D_{ij}=D_{\sigma i,\sigma j}.                    \tag{2}
```
In particular $`D_{ii}=O`$. Count up to isomorphism of the fields carrying the arrays to each other.

At every completion require the existence of points $`Y_i\in E(\overline{\mathbb Q}_v)`$ with
```math
D_{ij}=Y_i-Y_j,\qquad \sigma Y_i=Y_{\sigma i}
                           \quad(\sigma\in G_{\mathbb Q_v}).
```
Use a fixed embedding of algebraic numbers into each algebraic closure for this test. Any two choices of the $`Y_i`$ differ by a common translation by $`E(\mathbb Q_v)`$. At the split places one may take $`Y_i=D_{i1}`$. At a good unramified prime of $`K`$ existence is automatic, as explained in §3.

For $`p`$ finite let $`v_p(p)=1`$ also on the algebraic closure and set
```math
e_p(U)=\max(0,-v_p(x(U))/2)\quad(U\ne O),\qquad e_p(O)=+\infty .
```
This is the formal depth in absolute valuation. Impose the following bounds.

* At $`p\in S`$ require $`e_p(D_{ij})<m`$ for all $`i\ne j`$.
* At infinity require that all $`D_{ij}`$ be on the identity component and that $`x(D_{ij})<L_m`$ for $`i\ne j`$, with
```math
L_m=1+\left\lceil\max_{O\ne T\in E(\mathbb R)^0[m]}x(T)\right\rceil .
```
* At the remaining primes use the one global bound
```math
\prod_{p\notin S}p^{\sum_{i<j}e_p(D_{ij})}\le B .   \tag{3}
```

Denote the resulting collection by $`\mathcal P_m(B)`$.

### Weights at the four bad primes

Write $`A_{p^a}=E(\mathbb Q_p)/E_a(\mathbb Q_p)`$, using the formal subgroup of depth $`a\ge1`$, and $`N_{p^a}=|A_{p^a}|`$. For $`p\in S`$ put $`A=A_{p^m}`$, and let $`R\in A`$ be the sum of the $`Y_i`$ there. Define
```math
c_{p,m}(D)=\frac{\#\{(u_1,\ldots,u_m)\in A^m:
                        \sum_i u_i=R,\ u_i\text{ pairwise distinct}\}}
                    {|A|^{m-1}},\qquad
             w(D)=\prod_{p\in S}c_{p,m}(D)^{-1}.                    \tag{4}
```
Translation shows this weight is independent of the chosen $`Y_i`$. Under uniform sampling with the sum fixed, any two coordinates are independent and uniform since $`m\ge3`$. Hence $`c_{p,m}(D)\ge1-\binom m2/|A|>0`$. Here $`N_{2^a}=4\cdot2^{a-1}`$ and $`N_{p^a}=2(p+1)p^{a-1}`$ for $`p=5,7,17`$, by the reduction types and the three nonsplit multiplicative signs in the analytic note. The finite factors in (4) compensate for the separation cutoffs at fixed $`m`$.

## 2. Local marks and global completions

For another array $`D'`$ with indices $`j`$ write $`D'_{jj'}=Y'_j-Y'_{j'}`$ locally. A **completion** $`F`$ consists of entries $`F_{ij}\in E(\overline{\mathbb Q})`$ satisfying
```math
F_{ij}-F_{i'j}=-D_{ii'},\qquad F_{ij}-F_{ij'}=D'_{jj'},
                  \qquad \sigma F_{ij}=F_{\sigma i,\sigma j}.         \tag{5}
```
The Galois action here is simultaneous on the two index sets. At each completion of the ground field there is then a single $`T_{F,v}\in E(\mathbb Q_v)`$ with
```math
F_{ij}=Y'_j-Y_i-T_{F,v}.
```
Write $`\Phi(F)=\sum_i F_{i,\pi(i)}`$ for any bijection $`\pi`$ of the two index sets. This is independent of $`\pi`$ by (5), and belongs to $`G`$ by Galois equivariance. A second completion differs by adding a common element of $`G`$ to every entry. In particular $`\Phi`$ is injective on completions since $`G[m]=0`$.

At $`p^a`$ with $`p\notin S`$ put
```math
\mathcal R_{p^a}(D)=
       \left\{U\in A_{p^a}:\ \sum_i e_p(\widetilde U-Y_i)\ge a\right\},
```
where $`\widetilde U`$ is any lift to $`E(\mathbb Q_p)`$. The test is independent of that lift. Indeed changing it by a point of depth at least $`a`$ preserves each depth truncated at $`a`$. For $`q`$ supported outside $`S`$ put
```math
\begin{aligned}
        r_q(D)&=\prod_{p^a\Vert q}|\mathcal R_{p^a}(D)|,\\
        j_q(D,D',F)&=\prod_{p^a\Vert q}
             \#\{U\in\mathcal R_{p^a}(D):
                           U+T_{F,p}\in\mathcal R_{p^a}(D')\}.
 \end{aligned}
```
Use empty products one. Changing the local $`Y_i,Y'_j`$ translates the marks compatibly and leaves these counts unchanged. The local integral interpretation below includes roots with collisions.

For the real weight put
```math
w_*(U)=\frac{x(U)^2-20x(U)+170}{|x(U)^2-170|},\qquad
 w_*(O)=1,\qquad
                W(F)=\frac1{m^2}\sum_{i,j} w_*(F_{ij}).
```
The abscissa ranges on the two components are $`x\ge17`$ and $`0\le x\le10`$. All the entries in a given $`F`$ are real, since complex conjugation fixes all indices. By the first two identities of (5) all are on one component. Thus the absolute value uses the same sign throughout, and the sum of this rational function is Galois invariant. At $`O`$ the function for the identity component has the stated limiting value. This proves $`W(F)\in\mathbb Q`$.

Use the rational height test of [`rational-torsor-mean.md`](rational-torsor-mean.md) §6. For a finite rational point let $`B_x`$ be the positive square root of its reduced abscissa denominator. Put
```math
\begin{aligned}
     h_1(P)&=B_x(2P+(10,0)),\\
     \lambda(h)&=j\sum_{i=1}^j\frac1{i2^i},
                    \qquad j=\lfloor\log_2 h\rfloor,\\
     b_t(P)&=7\big(1-\lambda(h_1(P))/(2t)\big)_+^6 .
 \end{aligned}
```
Here $`2P+(10,0)`$ is finite for all $`P\in G`$. This cutoff has finite support and $`\lambda(h_1(P))/2=H(P)+O_E(1)`$.

### The statistic

Write $`d=d_S q`$ with $`d_S`$ supported on $`S`$ and $`(q,\prod_{p\in S}p)=1`$, and set $`N_{d_S}=\prod_{p^a\Vert d_S}N_{p^a}`$. Use
```math
X=2^n,\qquad t=X^3,\qquad
   m=\text{odd part of }(\lfloor\sqrt n\rfloor+3)!,\qquad
   \kappa_n(d)=D_{n,2}(d)
```
from (1) of the rational scale note for the last kernel. Thus $`m`$ grows by divisibility, $`\log m=o(n)`$ and $`m/n\to\infty`$. Define
```math
\begin{aligned}
   M_q(B)&=\sum_{D\in\mathcal P_m(B)}w(D)r_q(D),\\
   U_q(B)&=\sum_{D,D'\in\mathcal P_m(B)}w(D)w(D')
                \sum_{F,F'} b_t(\Phi(F)) b_t(\Phi(F'))
                                  j_q(D,D',F)W(F'),\\
   Z_n(B)&=\frac{m^4}{t^2}\sum_{d\le2X}
          \frac{d\,\kappa_n(d)}{N_{d_S}}\frac{U_q(B)}{M_q(B)^2}.
 \end{aligned}                                                       \tag{6}
```
Both sums over pairs are ordered, including the diagonal. The inner sum is over two global completions (5) of the same pair. Its support is finite by injectivity of $`\Phi`$. We take $`B`$ sufficiently large for fixed $`n`$ that all required $`M_q(B)`$ are positive. This follows from §4. Every operation in (6) for integer $`B`$ gives rational data.

The assertion (1) is for $`\lim_{n\to\infty}\lim_{B\to\infty} Z_n(B)`$. We prove the stronger statement
```math
\lim_{B\to\infty} Z_n(B)=
           \frac{\pi^3}{2\sqrt{17}}
                 \frac{\mathcal B_E}{|\mathcal X[m]|}
                           +O_E(e^{-\epsilon n})                    \tag{7}
```
for some $`\epsilon>0`$. No uniform bound on the $`B`$-limit in terms of $`n`$ is assumed.

## 3. The torsor and the height

### Descent

An array (2) is precisely the data, up to equivariant isomorphism, of an $`E`$-torsor $`C`$ with an irreducible rational divisor of degree $`m`$. Indeed if its geometric points are $`P_i`$, take $`D_{ij}=P_i-P_j`$. Conversely choose $`z_i\in E(\overline{\mathbb Q})`$ with $`D_{ij}=z_i-z_j`$, for instance $`z_i=D_{i1}`$. The quantities $`a_\sigma=z_{\sigma i}-\sigma z_i`$ are independent of $`i`$ and satisfy $`a_{\sigma\tau}=a_\sigma+\sigma a_\tau`$. Descend $`E`$ with action $`z\mapsto \sigma z+a_\sigma`$. Then the $`z_i`$ give a single orbit of distinct geometric points with field $`K`$. Changing the common origin gives an equivariantly isomorphic pair, and the inverse construction recovers the data. The existence of the $`Y_i`$ in §1 is exactly local triviality of this torsor. In these terms a completion $`F`$ is the data $`P'_j-f(P_i)`$ of a rational equivariant isomorphism $`f:C\to C'`$. Indeed (5) gives a unique translation in geometric coordinates, and its equivariance descends that translation.

At a good unramified prime of $`K`$ the chosen $`z_i`$ and cocycle are defined over a finite unramified extension, since inertia fixes the embeddings. The descended torsor extends smoothly and properly by descent of the good integral model, since the translations extend over the unramified ring of integers. The special fiber has a rational point by surjectivity of Frobenius minus identity on the geometric elliptic curve. Hensel lifting gives the required local point. Thus only finitely many local solubility tests for a fixed array remain.

### Good-place depths

Write $`\Delta^S(D)`$ for the discriminant away from $`S`$ of the order obtained by closure of the divisor in the good integral model of the torsor. Then
```math
\sqrt{\Delta^S(D)}
                   =\prod_{p\notin S}p^{\sum_{i<j}e_p(D_{ij})}.     \tag{8}
```
To verify this, choose a local origin and pass to a finite extension splitting all the points. The finite flat divisor commutes with this base change. Different residue disks give disjoint factors. Within a disk with integral parameter $`z`$, the completed local equation of the divisor is a unit times $`\prod_i(z-z_i)`$, over the points in that disk. Indeed the closures are sections and their sum as Cartier divisors gives the flat closure, since the product is monic in the formal parameter. The resulting local algebra has the power basis and its trace discriminant is the square of the product of the pair differences in that parameter. For two points in the disk, $`v_p(z_i-z_j)=e_p(D_{ij})`$ by the formal parameter at the origin and translation, which changes parameters by a series with unit linear term. Different disks have depth zero. This proves (8), using the extended valuation normalized by $`v_p(p)=1`$. The same product equation evaluated at an integral $`U`$ proves that $`\mathcal R_{p^a}(D)`$ consists exactly of the zeros of the section modulo $`p^a`$. Counting just distinct roots modulo $`p`$ and requiring each to lift separately could miss this condition.

### Pair heights and finiteness

With the local Néron function $`g_v`$ normalized to have singular part $`-\log|z|_v`$ with zero constant in the minimal parameter, the right side of (8) has logarithm
```math
\frac12\sum_{i<j}H(D_{ij})
                  -\sum_{v\in S\cup\{\infty\}}\sum_{i<j}g_v(D_{ij}). \tag{9}
```
Indeed $`g_p=e_p\log p`$ at good primes, including over finite extensions with the indicated absolute values. The canonical local height formula $`H/2=\sum_v g_v`$, with local degrees divided by the extension degree, follows also by the duplication telescope of [`incidence-character-mahler.md`](incidence-character-mahler.md) §1. In the sum over all pairs the local terms at a given rational place are independent of the chosen extension of that place, by Galois equivariance and evenness of the Néron function. Thus the normalized local degrees there sum to one. The terms subtracted in (9) are bounded for fixed $`m`$, by separation on the compact split loci.

The field discriminant divides the order discriminant at every good prime, and the field splits completely at the excluded primes. Hence $`|\operatorname{disc}K|\le B^2`$, giving finitely many fields by Hermite–Minkowski. For each field all $`D_{ij}`$ are defined over its normal closure, with bounded heights by (9), (3) and nonnegativity of $`H`$. Northcott proves finiteness of $`\mathcal P_m(B)`$.

## 4. Counting the arrays

### Linear systems

Put $`x_m=|\mathcal X[m]|`$. There are $`x_m`$ choices of the isomorphism class of the underlying everywhere locally soluble torsor $`C`$. Indeed the class of $`\operatorname{Pic}^m(C)`$ is $`m[C]`$, as is immediate by applying the descended translations in §3 to a degree-$`m`$ sum. For each such $`C`$, rational divisor classes of degree $`m`$ exist and are represented by rational line bundles. The obstruction in $`\operatorname{Br}(\mathbb Q)`$ is locally zero by local solubility, hence zero by the Brauer local-to-global injection. The classes form a principal homogeneous space under $`G`$. Translation of the divisor by $`T\in G`$ changes its class by $`mT`$, so modulo rational translations there are
```math
|G/mG|=m^2
```
classes, since $`m`$ is odd. Take one representative $`L`$ in each class. Every array on this torsor has a unique representative divisor in one of these $`|L|`$, since a translation preserving the line bundle would be in $`G[m]=0`$. Thus there are exactly $`m^2 x_m`$ linear systems for this proof. The definition (6) uses none of these choices.

For a given pair of systems on isomorphic torsors, identify the torsors. Then $`\Phi(F)`$ is the rational degree-zero difference of $`L'`$ and $`f_*L`$. As $`f`$ ranges over equivariant isomorphisms the values run exactly once over the coset
```math
[L'-L]+mG .                         \tag{10}
```
The coset is independent of the identification. For nonisomorphic torsors there are no completions.

### Equal leading counts

In each chosen system the sum of weights $`w(D)`$ with (3) has asymptotic
```math
a_m B+o_m(B),\qquad a_m>0,                 \tag{11}
```
with the **same** $`a_m`$. Also the normalized limiting law is a product of the local laws described below. We give the details since dependence of the mass on $`L`$ would affect (10).

Apply the fixed compact version (7) in [`divisor-count.md`](divisor-count.md) §4 using (8). The local change of variables (4) there gives the measure on unordered split roots by taking the first $`m-1`$ roots with product Haar measure, setting the last by the sum class and dividing by $`m!`$. At a bad prime the separation restriction in §1 has probability exactly $`c_{p,m}(D)`$ for this law, using normalized Haar probabilities before restriction. The factor is constant on the entire system, since the sum class is fixed after a choice of origin. Thus the weight in (4) cancels precisely these probabilities. Each local restriction is compact and open inside the split distinct locus.

At infinity, take the same conditional Haar law on $`m`$ ordered roots with their sum fixed. The probability $`p_m`$ of the real restrictions is independent of the class since multiplication by the odd integer $`m`$ on $`E(\mathbb R)`$ is surjective. Translation by a preimage of the difference of the sum classes carries one law to the other. The probability is positive. Indeed translating the full set of $`m`$ real $`m`$-torsion points by a single point gives the required sum, since the torsion points sum to zero. This configuration meets the strict inequalities and has an open neighborhood satisfying them. The boundary has measure zero since a pair of coordinates is independently Haar distributed before restriction, and each equality $`x(D_{ij})=L_m`$ gives only finitely many possible differences. The inequalities may be closed for the compact counting result without changing (11).

In particular $`a_m=k_{m,S}V_S^{m-1}p_m`$ in the notation of the divisor count, where
```math
V_S=\Omega_E\prod_{p\in S}N_p/p,\qquad
   k_{m,S}=\frac{1}{m\,\zeta(m)(m!)^{1+|S|}}
                         \prod_{p\in S}\frac{1-p^{-1}}{1-p^{-m}}.
```
The same fixed-level count holds with finitely many additional good prime congruence conditions on primitive section vectors, multiplying by their independent local probabilities. This follows by the Chinese remainder theorem and the primitive lattice count in that proof. The sieve removing reducible divisors can use primes away from all these extra places. The counting statement for a continuous real integrand on the compact restricted locus follows by approximation with step functions on boundary-zero sets. For two independently summed systems the normalized laws therefore give the product, also when the two chosen systems are the same. All these uses of (11) take $`B\to\infty`$ for fixed $`n`$.

### Good prime root probabilities

Fix $`p^a`$ with $`p\notin S`$, and a point of the smooth integral model modulo $`p^a`$. The evaluation of sections of $`L`$ there is a surjection to a free rank-one module over $`\mathbb Z/p^a`$. Indeed a degree-$`m`$ line bundle on the genus-one special fiber is base point free by Riemann–Roch, and the integral basis of sections reduces to a basis by base change. For a uniform primitive section vector the probability of zero evaluation is therefore
```math
\rho_{p^a}=p^{-a}
                          \frac{1-p^{1-m}}{1-p^{-m}} .
```
To see the numerator, take the evaluation as the first coordinate and impose that at least one of the remaining coordinates is a unit once that coordinate vanishes. The argument includes every lift of each residue point.

Let $`N_q=\prod_{p^a\Vert q}N_{p^a}`$, $`\rho_q=\prod_{p^a\Vert q}\rho_{p^a}`$. The mean number of marks is $`N_q\rho_q`$. For any fixed isomorphism $`f`$ the mean number of matching marks of the independent divisors is $`N_q\rho_q^2`$, since the translation bijects the local point sets. The means do not depend on the systems or on the chosen isomorphism. They are also independent of the real conditions in the limiting law. In particular
```math
M_q(B)\sim m^2x_m a_m B N_q\rho_q,\qquad
          \frac{N_q\rho_q^2}{(N_q\rho_q)^2}=\frac1{N_q}.            \tag{12}
```

## 5. The real factor

For any fixed isomorphism $`f'`$ corresponding to $`F'`$ in the pair of systems, the mean over the independent real configurations satisfies
```math
\mathbb E_\infty W(F')=\frac{2\pi}{\Omega_E\sqrt{17}}
                                      +O_E(e^{-c_1m})               \tag{13}
```
for some $`c_1>0`$ independent of the systems, the cutoff $`L_m`$ and $`f'`$.

Indeed $`w_*`$ has the same Haar probability mean on each component, as in [`rational-torsor-mean.md`](rational-torsor-mean.md) §6. To check it directly, $`u=y/(x-10)`$ satisfies
```math
\frac{du}{\omega}=\frac{x^2-20x+170}{x-10},
                 \qquad u^2+17=\frac{x^2-170}{x-10},
                    \qquad \omega=\frac{dx}{2y}.
```
It has one simple pole on each component, at $`O`$ and $`(10,0)`$, respectively, and no real ramification. Thus each component maps with absolute degree one to the projective line and
$`\int w_*|\omega|=\int_{\mathbb R}du/(u^2+17)=\pi/\sqrt{17}`$ on each component. Each component has measure $`\Omega_E/2`$.

The real law on either configuration, after restriction, is invariant under translating all its roots by any member of $`E(\mathbb R)^0[m]`$. This preserves their sum and every restriction on the differences. Translating one configuration therefore averages each entry of $`F'`$ over a full $`m`$-torsion coset on its component. In a real circle coordinate the two restrictions of $`w_*`$ are real analytic, including at the origin. Their Fourier coefficients are $`O_E(e^{-c_1|k|})`$ for some $`c_1>0`$ by holomorphic extension to a strip. The average keeps only the multiples of $`m`$, proving (13) uniformly.

## 6. Summing the completions

At fixed $`n,q`$ the limiting count of (6) can now be evaluated. There are $`x_m`$ choices of a common torsor and $`m^2`$ choices of an ordered pair of systems on that torsor for each fixed difference coset in $`G/mG`$. Each system has the same mass by (11). Given the systems, (10) identifies the two completions with a pair $`P,Q`$ in that coset. By (12), (13) and the independence of finite and real data,
```math
\begin{aligned}
   \lim_{B\to\infty}\frac{U_q(B)}{M_q(B)^2}
       &=
    \frac{2\pi/(\Omega_E\sqrt{17})+O_E(e^{-c_1m})}
             {m^2 x_m N_q}
     \sum_{\substack{P,Q\in G\\ P-Q\in mG}} b_t(P)b_t(Q).            \tag{14}
 \end{aligned}
```
In particular the denominator $`m^2 x_m`$ in this formula comes from $`x_m m^2/(x_m m^2)^2`$ after collecting each difference coset. The error bound is uniform in $`q`$ because the point weights and the local mark counts are nonnegative and the real estimate is uniform. This is a statement about limiting coefficients at fixed $`n`$, without a uniform error for the height cutoff $`B`$.

For completeness the rational lattice estimate needed here is
```math
\frac{m^2}{t^2}\sum_{\substack{P,Q\in G\\P-Q\in mG}}b_t(P)b_t(Q)
        =\frac{d_E^2\pi^2}{R_E}
                       +O_E\big(t^{-1}+(m/\sqrt t)^6\big).          \tag{15}
```
Write $`\Gamma=G/G_{\rm tors}`$ with Euclidean norm $`\sqrt H`$, of covolume $`\sqrt{R_E}`$. For odd $`m`$, $`mG`$ contains the entire torsion group and projects onto $`m\Gamma`$. With the true height $`H`$ the weight on the free lattice is the dilation by $`\sqrt t`$ of $`7(1-\|v\|^2)_+^6`$. Its integral on the plane is $`\pi`$ and its Fourier transform decays as $`O((1+\|\xi\|)^{-6})`$ by six integrable weak directional derivatives. For each translate of $`m\Gamma`$ Poisson summation gives
```math
\frac{m^2}{t}\sum_{Q\equiv P\bmod mG} b_t(Q)
          =\frac{d_E\pi}{\sqrt{R_E}}
                        +O_E\big(t^{-1}+(m/\sqrt t)^6\big).
```
Indeed the nonzero dual frequencies are those of $`m^{-1}\Gamma^\vee`$, and the rational approximation to the height changes each weight by $`O_E(1/t)`$ on a disk of radius $`O_E(\sqrt t)`$ containing $`O_E(t/m^2)`$ points in each translate for $`m\le\sqrt t`$. The unconstrained sum has the same estimate with $`m=1`$. Multiplication gives (15).

Insert (14) and (15) into (6). Both errors can be summed absolutely against the rational dyadic weights. In fact
```math
\sum_{d\le2X}\frac d{N_d}|\kappa_n(d)|
                  \ll X^2(1+n)^2,
```
using $`N_d=N_q N_{d_S}\ge1`$ and the bound in §1 of the rational scale note. Since $`t=X^3,\ m=e^{o(n)}`$ and $`m/n\to\infty`$, multiplying this bound by any of $`t^{-1},(m/\sqrt t)^6,e^{-c_1m}`$ gives an exponentially small error. Therefore
```math
\lim_{B\to\infty}Z_n(B)=
       \frac{2\pi}{\Omega_E\sqrt{17}}\frac{d_E^2\pi^2}{R_E x_m}
                    \sum_{d\le2X}\frac d{N_d}\kappa_n(d)
                          +O_E(e^{-\epsilon n}).
```
The sum equals $`C_E/(4c)+O_E(e^{-\epsilon' n})`$ by (2) of the rational scale note in analytic order two, proving (7) after reducing $`\epsilon`$ if necessary. The odd levels exhaust the entire Weil–Châtelet subgroup $`\mathcal X`$, since it is torsion and the two-primary part vanishes. This gives (1), including the zero limit if the group is infinite.

## 7. The first missing estimate

There is an explicit single-entry test for each completion. Fix one index in each field and denote both by 1. Given the proposed total displacement $`P\in G`$, solve
```math
\begin{aligned}
             mZ&=P-\sum_j D'_{j1}+\sum_i D_{i1},\\
       \sigma Z-Z&=D'_{\sigma1,1}-D_{\sigma1,1}.
 \end{aligned}                                                       \tag{16}
```
The first line has $`m^2`$ geometric solutions. The second tests them in a finite normal extension containing these solutions and both normal closures. Exactly the solutions of both lines give completions with that displacement, by $`F_{ij}=Z+D'_{j1}-D_{i1}`$. In particular there is at most one. The bound on $`b_t`$ permits direct enumeration of the candidate rational $`P`$ by bounded abscissa size, so (16) does not require a rational point search on the unknown torsor of isomorphisms.

For a fixed displacement $`P`$, the limiting probability for (16) to have a solution on two independently sampled arrays with the weights (4) is **exactly** $`1/(m^2x_m)`$. Indeed the count of pairs of systems immediately before (14) applies to the individual coset of $`P`$. For two displacements this probability is unchanged if their difference belongs to $`mG`$ and is zero otherwise. This describes the global condition left after the local marks have been counted. Exchanging global solvability in (16) for local solvability of (5) would lose this condition. The latter local completions always exist by the definition of the arrays.

To state the needed estimate in field data alone, put
```math
V_n(a)=\frac{m^4}{t^2}
         \lim_{B\to\infty}
          \sum_{d\le2X}\frac{d}{N_{d_S}} K_{n,2}(d/a)
                                  \frac{U_q(B)}{M_q(B)^2},
                    \qquad a=1,2 ,
```
with $`K_{n,2}`$ the positive rational kernel of the rational scale note. These limits exist by (12)–(14) and all summands are nonnegative. The missing arithmetic estimate is
```math
V_n(2)-2V_n(1)=\frac{\pi^3}{\sqrt{17}}+o(1).
                                                                       \tag{17}
```
This would imply both finiteness and the real leading formula by (7), and conversely those two assertions imply (17). It asks for the **absolute difference** in the weighted count of the simultaneous solutions (16). Knowing the marginal field counts, the local coincidence probabilities and the height distribution within each soluble pair gives (14) with the unknown factor $`x_m`$ still present. An independent argument would need to compare the global completions to the local marks before that factorization, or evaluate the resulting scalar by another method.

The [companion program](../checks/incidence-character-pencil-modular-divisors-check.py) checks the bad reduction separation probabilities on finite groups, good-place root coincidence factors on the actual cubic modulo 3, 9, 27 and 11, torsion and coset multiplicities for two completions, and the displacement equations in a finite model. These checks do not estimate (17).

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
