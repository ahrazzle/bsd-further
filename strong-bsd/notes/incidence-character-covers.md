# Averaging hyperplanes over all locally soluble coverings

Let $`E/\mathbb Q`$ be an elliptic curve. Write $`r`$ for its rational rank, $`b`$ for the order of vanishing of its uncompleted $`L`$-function at 1 and $`C_E=L^{(b)}(E,1)/b!`$. Write $`d_E`$ for its rational torsion order, $`R_E`$ for the regulator using the full canonical abscissa height $`H`$, $`c`$ for the product of rational component orders and $`\Omega_E`$ for the integral of the absolute minimal differential over all real components. Set $`\mathcal X=\mathrm{Ш}(E/\mathbb Q)`$, without a finiteness assumption.

The plane cubic count of [`incidence-character-geometric.md`](incidence-character-geometric.md) picks out completely split lines. A plane cubic torsor can only see periods dividing three. We use hyperplanes in **every degree $`m\ge5`$**. Imposing contact of order $`m-2`$ leaves a two-dimensional family of divisors even as $`m`$ grows. The residual quadratic is detected by an average over ordinary integers. We can therefore average over the whole finite Selmer group without identifying the classes of rational points.

The calculation gives a congruence test for the full formula. It does not prove that the test has the required limit.

## 1. Models and local weights

Fix $`m\ge5`$ and $`a=m-2`$. For each $`\xi\in\operatorname{Sel}_m(E)`$, take its genus-one covering $`C_\xi`$ and its degree-$`m`$ line bundle $`L_\xi`$. Concretely, twist the pair $`E,\mathcal O(m[O])`$ by the translation action of a cocycle in $`E[m]`$, initially retaining the divisor **class**. Its image in $`H^1(\mathbb Q,E)`$ is represented by the curve. The class is represented by a rational line bundle. Indeed locally the cocycle is Kummer, the curve has a point, and the Brauer obstruction vanishes there. Global vanishing follows from the Brauer local-to-global injection. One can equally use a chosen degree-$`m`$ bundle on each resulting curve. Choose a rational basis of sections for each, giving an embedding in $`\mathbb P^{m-1}`$.

Fix a finite set $`S`$ of primes including those through $`m`$ and large enough for all these finitely many models to have smooth proper genus-one reduction, with the chosen bases giving the complete linear systems, off $`S`$. This is possible by spreading out and base change, or by smooth integral models and Riemann–Roch. For a primitive integral section vector $`s`$, taken once up to sign, its reduction is nonzero at each such prime. Let $`D_p`$ be its zero divisor on the reduced $`C_\xi`$.

If $`D_p`$ has no point of multiplicity at least $`a`$, set $`\lambda_p(s)=\tau_p(s)=0`$. Otherwise that point $`P`$ is unique since $`2a>m`$. It is rational over $`\mathbb F_p`$ by uniqueness. Write $`D_p=a[P]+B`$, counting any extra multiplicity at $`P`$ in the effective divisor $`B`$ of degree two. Set

| $`B`$ | $`\lambda_p(s)`$ | $`\tau_p(s)`$ |
|---|---:|---:|
| two distinct rational points | 1 | 0 |
| conjugate pair of degree two | −1 | 0 |
| one point counted twice | 1 | 1 |

For an integer $`q`$ prime to $`S`$ write
```math
\lambda_q(s)=\prod_{p^e\parallel q}\lambda_p(s)^e,\qquad
      \tau_q(s)=\prod_{p\mid q}\tau_p(s),
```
taking empty products to be one. For $`X\ge1`$ let $`\mathbb E_X`$ be the ordinary average over $`1\le q\le X`$ prime to $`S`$. With $`X_j=2^{j^2}`$ use
```math
W_{\xi,j}=
      \sum_{\substack{s\ {\rm primitive}/\{\pm1\}\\
                                 \|s\|_\infty\le 2^j}}
           \mathbb E_{X_j}
                 \big[\lambda_q(s)-\tfrac12\tau_q(s)\big],
  \qquad
  W_{m,j}=\frac1{\#\operatorname{Sel}_m(E)}
                          \sum_\xi W_{\xi,j}.                       \tag{1}
```
The power on $`\lambda_p`$ is important. The half correction uses one product over all primes of the modulus. Multiplying the already corrected local weights would give the wrong answer for a double root.

**Claim.** Put
```math
A_m=\frac{2\pi\log 2}{\sqrt{m(m-2)}} .
```
Then for fixed $`m`$ and the indicated choices
```math
\boxed{\displaystyle
      W_{m,j}=
          \frac{d_E^2}{2R_E\,\#\mathcal X[m]}
                  \frac{(A_m j)^r}{r!}(1+O_{E,m}(j^{-1/2})).
         }                                                         \tag{2}
```
Here and below the error constants may depend on the chosen models and $`S`$. Formula (1) does not require as input $`\#\mathcal X[m]`$, the ranks, a basis of the free group or any global solubility test on a covering. In particular (2) works when $`r=0`$.

## 2. Extracting the rational sections

For each fixed $`\xi`$, define $`w(s)`$ using the characteristic-zero divisor. If it has a point of multiplicity at least $`a`$, that point is rational. Give weight one for a remaining pair of distinct rational points and weight $`1/2`$ for a double point. Give weight zero in all other cases.

We prove
```math
W_{\xi,j}=\sum_{\substack{s\ {\rm primitive}/\{\pm1\}\\
                              \|s\|_\infty\le2^j}}w(s)
                              + O_{E,m}(2^{-j^2/3}).               \tag{3}
```
Here are the needed uniformity details. Write $`H_0=\max(2,\|s\|_\infty)`$. Outside primes dividing an integer $`D_s\ne0`$ of absolute value $`O_{E,m}(H_0^{C})`$, the multiplicities of the geometric points of the divisor are unchanged by reduction and the action on the reduced support is by arithmetic Frobenius. If the residual factor is an irreducible quadratic, its field discriminant is also $`O_{E,m}(H_0^C)`$ and can be included in $`D_s`$.

For one justification use the universal divisor of sections on $`C_\xi`$ times its complete linear system. It is finite flat of degree $`m`$ over the latter since the fibers have constant length and it is a relative effective Cartier divisor on a smooth proper curve. On a finite affine cover of the parameter space the algebra is free with multiplication matrices of regular functions. Refine the cover by principal opens and work in the finitely many coordinate charts of the section vector. The entries at a rational vector are rational functions of bounded degree in its coordinates with denominators nonzero on the chosen open. After clearing a fixed finite set of primes these tables, with their bases, hold over the corresponding integral opens. This follows by extending the bases and their inverse matrices, using finite presentation. Primes making the chosen coordinates or denominators invalid have product bounded by a fixed power of $`H_0`$.

Choose an integral linear combination of the basis elements separating the geometric support of the fiber algebra. One can choose the coefficients from $`0,\ldots,\binom m2`$. Indeed, avoiding equality of any two evaluations amounts to avoiding at most $`\binom m2`$ proper linear hyperplanes, and the product of their equations cannot vanish on that entire grid. The characteristic polynomial of multiplication by the chosen element records all those values with their multiplicities, since each local algebra has that single eigenvalue. Clear denominators and take the primitive square-free part. Its height is bounded by a fixed power of $`H_0`$, for example by the polynomial factor bound in fixed degree. Include its leading coefficient, discriminant and the cleared denominators in $`D_s`$. Away from those primes the values reduce distinctly, remain roots with the same multiplicities, and commute with Frobenius. More explicitly, after extending the residue field, each original point specializes by properness and its value specializes with it. Their multiplicities cannot decrease in the divisor, and already add to $`m`$, so no new point occurs. The quadratic field bound follows by taking the corresponding degree-two factor. This proves the assertions about $`D_s`$ including the case of a nonreduced divisor.

Now consider the three possibilities.

* If there is no point of multiplicity at least $`a`$ in characteristic zero, both products in (1) vanish unless $`q`$ is supported on primes dividing $`D_s`$.
* In the split case with contact, reduction preserves contact at the rational point and the residual divisor specializes as a pair of rational sections, possibly meeting. This holds at **all** primes outside $`S`$. Indeed the closure of the horizontal divisor is the divisor of the integral section, since the latter has no vertical component. Thus $`\lambda_q=1`$. For a double point also $`\tau_q=1`$ always. For distinct points the product $`\tau_q`$ vanishes unless $`q`$ is supported on primes dividing $`D_s`$.
* In the nonsplit quadratic case $`\lambda_p`$ agrees off $`S D_s`$ with the nonprincipal quadratic character $`\chi`$ of the residual field. Here $`S D_s`$ denotes the union of $`S`$ and the primes dividing $`D_s`$. Again $`\tau_q`$ is supported on integers with prime factors in this finite union.

For any finite set of primes $`B`$ write $`q_B`$ for the part of $`q`$ supported there. For $`B=S D_s`$,
```math
\#\{q\le X:q_B=q\}
               \le X^{1/2}\prod_{p\in B}(1-p^{-1/2})^{-1}
               \ll_{E,m} X^{1/2}H_0^{C'}
```
since each factor is below four. In the character case group by $`q_B`$. The sum on the remaining part prime to $`B`$ is bounded by the product of the character conductor and $`\prod_{p\in B}p`$, by periodicity and zero sum over a period. The zero sum follows from the nontrivial character on the units of this common modulus, which surject onto the units at its conductor. This bound is again polynomial in $`H_0`$. Consequently the average for each $`s`$ is $`w(s)+O_{E,m}(X^{-1/2}H_0^{C''})`$, since the normalizing count is $`\gg_S X`$. Summing at most $`O_m(2^{mj})`$ errors proves (3). In particular **all nonsoluble coverings** have $`W_{\xi,j}=O_{E,m}(2^{-j^2/3})`$, where nonsoluble means having no rational point.

## 3. Height of the sections with rational support

On a soluble $`C_\xi`$ choose an origin and identify it with $`E`$. Write $`T\in E(\mathbb Q)`$ for the sum class of the line bundle in $`\operatorname{Pic}^m(E)`$. The map
```math
f:E^2\longrightarrow |L_\xi|,\qquad
     (P,Y)\longmapsto a[P]+[Y]+[T-aP-Y]                           \tag{4}
```
is a morphism by the description of the complete linear system as a fiber of the addition map on the symmetric power. A section occurs exactly $`2w(s)`$ times on rational pairs. The large multiplicity singles out $`P`$, even if one or both remaining points equal $`P`$.

For a primitive integral representative $`s`$ of (4),
```math
\log\|s\|_\infty=
          \tfrac12\big(aH(P)+H(Y)+H(T-aP-Y)\big)+O_{E,m}(1).        \tag{5}
```
Indeed the hyperplane of sections vanishing at the identity pulls back to $`a\{P=O\}+\{Y=O\}+\{T-aP-Y=O\}`$, with multiplicities, by pulling back the universal divisor. This also works at collisions by the product of local equations. The height for $`[O]`$ is $`H/2+O_E(1)`$, since the abscissa gives the system $`|2[O]|`$. The height machine now gives (5).

In Euclidean coordinates for the free lattice with squared norm $`H`$, the homogeneous quadratic part in each pair of coordinates has matrix
```math
G=\tfrac12\begin{pmatrix} a(a+1)&a\\a&2\end{pmatrix},
               \qquad \det G=\tfrac14m(m-2).
```
Completing the square translates the center to the pair $`(T/m,T/m)`$ in the real vector space and leaves the constant $`H(T)/(2m)`$. The lattice in $`2r`$ dimensions has covolume $`R_E`$. The volume at threshold $`j\log 2`$ for the homogeneous form is
```math
\frac{\pi^r(j\log 2)^r}{r!(\det G)^{r/2}}.
```
For $`r>0`$, counting by bounded fundamental cells costs $`O_{E,m}(j^{r-1/2})`$, since only a bounded thickness at the boundary in the norm of the form is in question. This absorbs both the constant and the bounded error in (5). For $`r=0`$ every pair occurs eventually. There are $`d_E^2`$ choices of the torsion coordinates. Thus every soluble class contributes the right side of (2) without the factor $`1/\#\mathcal X[m]`$.

Finally the exact sequence
```math
0\longrightarrow E(\mathbb Q)/mE(\mathbb Q)
          \longrightarrow\operatorname{Sel}_m(E)
          \longrightarrow\mathcal X[m]\longrightarrow0
```
shows that precisely the fraction $`1/\#\mathcal X[m]`$ of the classes are soluble. This proves (2). It is essential to count classes with multiplicity when several give isomorphic plane or space models.

## 4. A period test using every covering

Use the rational numbers $`B_k`$ of (1)–(2) of [`incidence-character-reciprocal.md`](incidence-character-reciprocal.md) for the same $`E`$. There it is shown using modularity that
```math
B_k=\frac{C_E}{c\,k^b}(1+O_E(1/k)).          \tag{6}
```
Define
```math
\begin{aligned}
 u_k&=\sum_{h=1}^k\frac1{h2^h},&
 v_k&=6\sum_{h=0}^{k-1}\left(\frac1{3h+1}-\frac1{3h+2}\right),\\
 A_{m,k}&=u_k v_k 2^{-k}
                 \left\lfloor\sqrt{\frac{3\cdot 2^{2k}}{m(m-2)}}\right\rfloor,&
 x_{m,k}&=1-A_{m,k}/k .
 \end{aligned}
```
Only integer square roots are needed for the floor. Since $`u_k=\log2+O(2^{-k})`$ and $`v_k=2\pi/\sqrt3+O(1/k)`$, we have $`A_{m,k}=A_m+O_m(1/k)`$. For the second identity integrate $`6/(1+t+t^2)`$ over $`[0,1]`$ after multiplying numerator and denominator by $`1-t`$ and expanding in $`t^3`$.

For fixed $`m`$ and sufficiently large $`k`$, put
```math
\begin{aligned}
    F_{m,k}&=2(1-x_{m,k})\sum_{j=1}^{k^2}x_{m,k}^{\,j}W_{m,j},\\
    D_{m,k}&=B_k F_{m,k}.
 \end{aligned}
```
Then
```math
F_{m,k}=\frac{d_E^2 k^r}{R_E\,\#\mathcal X[m]}
                          (1+O_{E,m}(k^{-1/2})),\qquad
    D_{m,k}=\frac{C_E d_E^2 k^{r-b}}{c R_E\,\#\mathcal X[m]}
                          (1+O_{E,m}(k^{-1/2})).                    \tag{7}
```
Indeed $`(1-x)\sum_{j\ge1}x^j j^r=r!(1-x)^{-r}(1+O_r(1-x))`$ as $`x\uparrow1`$, by differentiating the geometric series. At the indicated $`x`$ the discarded tail is exponentially small, and summing $`j^{r-1/2}`$ against the same weights costs $`O_{E,m}(k^{r-1/2})`$ by comparison on blocks of length $`k`$. This also works for $`r=0`$, using the sum of $`j^{-1/2}`$ on the first block. Equations (2) and (6) give (7).

In particular the assertion
```math
\boxed{\displaystyle
     \lim_{n\to\infty}\lim_{k\to\infty} D_{n!,k}=\Omega_E}          \tag{8}
```
is equivalent to rank equality, finiteness of $`\mathcal X`$ and the full leading formula together. If $`r<b`$ the inner limits are zero. If $`r>b`$ their magnitudes diverge. With equal ranks, the increasing groups $`\mathcal X[n!]`$ exhaust $`\mathcal X`$, since every torsor splits over a finite extension and restriction followed by corestriction multiplies by its degree. An infinite group would give zero. In the remaining case (8) says exactly $`C_E=\Omega_E c R_E\,\#\mathcal X/d_E^2`$. No estimate uniform in the choice of models as $`m`$ varies was used.

## 5. One sequence on a fixed elliptic normal quintic

There is a way to remove the iterated limit. Use only $`E`$ with $`|5[O]|`$ and the basis $`1,x,y,x^2,xy`$ on its minimal Weierstrass model. Let $`W_{*,j}`$ be (1) for this single covering and $`F_{*,t}`$ the sum defining $`F_{5,t}`$ **before** averaging over coverings, using $`x_{5,t}`$ and the upper limit $`t^2`$ in its defining sum. Thus
```math
F_{*,t}=\frac{d_E^2 t^r}{R_E}(1+O_E(t^{-1/2})).
```
The same sections supply the good-prime data for (6). In fact at every good prime put $`\lambda_p(0)=\tau_p(0)=0`$. Sum over *all* section vectors modulo $`p`$ and set
```math
b_p=-\frac{p+1}{p}\,
            \frac{\sum_s (\lambda_p(s)-\tau_p(s))}
                 {\sum_s \lambda_p(s)^2} .                         \tag{9}
```
This formula uses the table of §1 at small good primes too. The basis has distinct pole orders $`0,2,3,4,5`$ in every good fiber. For a fixed contact point the residual degree-two system is a pencil with $`p+1`$ members. The difference $`\lambda_p-\tau_p`$ on it counts distinct rational residual points minus one. Each of the $`n_p=\#E(\mathbb F_p)`$ rational points is on one member by Riemann–Roch. Thus the ratio in (9) is $`(n_p-p-1)/(p+1)`$, so $`b_p=a_p(E)/p`$. The denominator is positive. Use multiplicativity and $`b_{p^{e+1}}=b_p b_{p^e}-b_{p^{e-1}}/p`$ for $`e\ge1`$, with $`b_1=1`$. Set the coefficients to zero at integers with a bad prime factor. This gives exactly the coefficients for $`B_k`$, with the bad factors still accounted for by the projective counts in that construction.

For $`n\ge3`$, take
```math
m=n!,\qquad h_m=\#\operatorname{Sel}_m(E),\qquad
      d_m=\#E(\mathbb Q)[m],\qquad k=m h_m .
```
Here the finite Selmer groups are inputs from descent. The finite expression
```math
\boxed{\displaystyle
          Z_n=\frac{d_m}{h_m} B_k F_{*,mk}}                         \tag{10}
```
uses only rational arithmetic once those finite data are supplied. The two counts at good primes in (9) and the weights in $`F_{*,mk}`$ use the same table. All implied constants in the following formula are now independent of $`m`$, since the only model for the height estimate is fixed.
```math
Z_n=\frac{C_E d_E^2}{c R_E}
                 \frac{k^{r-b}}{\#\mathcal X[m]}
                  (1+O_E(k^{-1/2})).                               \tag{11}
```
Indeed $`h_m=m^r d_m\#\mathcal X[m]`$ by the exact sequence. The factor $`m^r`$ is supplied by the scale $`mk`$ without using the rank in (10). If $`r>b`$, then $`k^{r-b}/\#\mathcal X[m]\ge m`$ by the choice of $`k`$. This excludes accidental cancellation by an increasing group even without any growth estimate on its torsion. The other cases are as in (8). Consequently $`\lim_{n\to\infty} Z_n=\Omega_E`$ is again equivalent to all three assertions.

## 6. An exact sieve in place of the average

For $`s`$ in (1), let $`Q_j`$ be the product of all primes outside $`S`$ through $`2^{j^2}`$. The assertion (2), both period tests and (11) remain true with the summand in (1) replaced by
```math
\prod_{p\mid Q_j}\frac{\lambda_p(s)^2+\lambda_p(s)}2
                          -\tfrac12\tau_{Q_j}(s).                 \tag{12}
```
Indeed for every sufficiently large $`j`$ this equals $`w(s)`$ for **every** vector in the box. In the first and second cases of §2, choose any prime dividing $`1+\prod_{p\in B}p`$ to test the generic multiplicities. For a nonsplit pair choose a unit with character $`-1`$ modulo the product of the conductor and $`\prod_{p\in B}p`$, taking the least positive representative. One prime factor is outside $`B`$ with character $`-1`$. In each case the prime used is bounded by a fixed power of $`2^j`$ times a fixed constant, hence occurs in $`Q_j`$. At split distinct rational pairs every first factor is one and some prime has $`\tau_p=0`$. At double pairs all factors are one. This proves the claim. Changing finitely many initial $`j`$'s changes $`F`$ by $`O(1/k)`$ at fixed degree and scaling parameter $`k`$.

The finite calculations in [`incidence-character-covers.py`](../checks/incidence-character-covers.py) check the quadratic selection, the lattice constants and the scales in (10). The complete local sums and their transforms are treated in [`incidence-character-contact.md`](incidence-character-contact.md). None of these arguments evaluates (8) or (10) independently. The unresolved equality is between a count involving rational points and descent and a real period after the multiplication by $`B_k`$.
