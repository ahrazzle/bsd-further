# A prime average for global completions and torsors supported at one prime

**Research draft, 20 December 2026.** The program tests finite orbit averages and character sums. The proposed prime average needs the distribution argument below. The note has no Lean verification or external review.

Let $`E:y^2=x(x-10)(x-17)`$, $`G=E(\mathbb Q)`$, $`\mathcal X=\operatorname{Sha}(E/\mathbb Q)`$. Fix an **odd** $`m\ge3`$ and put
```math
V=E[m](\overline{\mathbb Q}),\qquad
    S_m=\operatorname{Sel}_m(E),\qquad
    x_m=|\mathcal X[m]|,\qquad s_m=|S_m|=m^2 x_m.
```
The last equality follows from the rational rank two, torsion group of exponent two and Kummer exactness. The rational and representation inputs are recorded in [`incidence-character-pencil-modular-selectors.md`](incidence-character-pencil-modular-selectors.md) §§1–2. The results here are at fixed $`m`$, without an effective Chebotarev error or a finiteness hypothesis on $`\mathcal X`$.

For a good prime $`p\nmid m`$ define the finite set
```math
\mathcal C_{m,p}=\{\xi\in H^1(\mathbb Q,E)[m]:
          \operatorname{loc}_v\xi=0\ (v\ne p),\
           \operatorname{ord}(\operatorname{loc}_p\xi)=m\}.
```
Here $`v`$ includes the real place. Write $`g_{m,p}`$ for the number of **distinct localizations** at $`p`$ of its elements, so $`|\mathcal C_{m,p}|=x_m g_{m,p}`$. Finiteness follows from local duality and finiteness of $`\mathcal X[m]`$.

Denote by $`\operatorname{Av}_p`$ the limit of the ordinary mean over good primes $`p\le Y,\ p\nmid m`$ as $`Y\to\infty`$. Use $`\operatorname{Av}_{p,\mathrm{split}}`$ for the corresponding conditional mean over primes splitting completely in $`\mathbb Q(E[m])`$.

**Prime averages.** One has
```math
\boxed{\begin{aligned}
       \operatorname{Av}_p|\mathcal C_{m,p}|&=\frac1{m^2},
       &\operatorname{Av}_p g_{m,p}&=\frac1{m^2 x_m},\\
       \operatorname{Av}_{p,\mathrm{split}}|\mathcal C_{m,p}|
                   &=\prod_{\ell\mid m}(1-\ell^{-2}),
       &\operatorname{Av}_{p,\mathrm{split}}g_{m,p}
                   &=\frac{\prod_{\ell\mid m}(1-\ell^{-2})}{x_m}.
 \end{aligned}}                                                     \tag{1}
```
In particular the global multiplicity cancels exactly in the first column. Sections 4–5 give a local criterion for the global arrays of [`incidence-character-pencil-modular-divisors.md`](incidence-character-pencil-modular-divisors.md), called the divisor note below, and a nonnegative expression for $`g_{m,p}`$ in terms of their reductions.

## 1. Simultaneous localization of all Selmer classes

Choose a basis of $`V\simeq(\mathbb Z/m)^2`$ and write $`\Gamma`$ for the image of the absolute Galois group $`G_{\mathbb Q}`$ on $`V`$. We have
```math
\Gamma=\operatorname{GL}_2(\mathbb Z/m).
```
In fact (3) of the selectors note gives independently all the odd special linear groups at the prime powers in $`m`$, and determinant is the full cyclotomic character by the Weil pairing. Thus $`-I\in\Gamma`$ is central and acts by negation on $`V`$.

Let $`H=\ker(G_{\mathbb Q}\to\Gamma)`$. For $`\sigma\in H`$ the simultaneous evaluation
```math
e_\sigma:S_m\longrightarrow V,\qquad
                        e_\sigma(\alpha)=a_\alpha(\sigma)           \tag{2}
```
is independent of the representative $`a_\alpha`$ of the class $`\alpha\in H^1(\mathbb Q,V)`$, since coboundaries vanish on $`H`$. It is additive in $`\alpha`$, and $`\sigma\mapsto e_\sigma`$ is a continuous homomorphism on $`H`$.

**Claim.** The image of (2) is all of $`\operatorname{Hom}(S_m,V)`$. To prove this, first restriction to $`H`$ has zero kernel on $`H^1(\mathbb Q,V)`$. Indeed a cocycle vanishing on $`H`$ factors through $`\Gamma`$. For a cocycle $`a`$ on $`\Gamma`$, comparing $`a(g(-I))`$ and $`a((-I)g)`$ gives
```math
2a(g)=(1-g)a(-I).
```
Since two is invertible modulo $`m`$, the cocycle is a coboundary.

The simultaneous image is an additive subgroup of $`\operatorname{Hom}(S_m,\mathbb Z/m)^2`$. It is stable under left multiplication by $`\Gamma`$, by conjugation of $`H`$ and the cocycle identity. Subtraction of the identity from elementary unipotents and multiplication of the resulting maps give all four matrix units. Hence the image is $`W^2`$ for one subgroup $`W\subseteq\operatorname{Hom}(S_m,\mathbb Z/m)`$. The common annihilator of $`W`$ in $`S_m`$ is zero by the restriction injectivity just proved. Since $`mS_m=0`$, pairing with $`\mathbb Z/m`$ gives the full finite character dual, so $`W`$ equals the entire dual. This proves the claim for composite levels as well. No freeness of $`S_m`$ as a module is needed.

To apply Chebotarev, take a finite normal extension over which the torsion action and representatives of the finitely many Selmer cocycles factor. Such an extension exists by continuity and compactness, or by taking the combined finite affine representations. For a fixed linear action $`F\in\Gamma`$, evaluation of the cocycles of an element above $`F`$, modulo $`(F-I)V`$, is a homomorphism on $`S_m`$. As we multiply a lift on the left by the kernel $`H`$, its values are shifted by the full uniformly distributed group in (2) reduced modulo $`(F-I)V`$. In particular the splitting condition $`F=I`$ leaves all these translations available.

We will average functions invariant under simultaneous conjugacy, by ordinary Chebotarev in this finite extension. In the counting of group elements one may first fix $`F`$, then average over its lifts. This use of $`F`$ as a matrix does not assign a distinguished basis to the Frobenius at a rational prime. Also, for $`F\ne I`$ we do not claim that every homomorphism $`S_m\to V/(F-I)V`$ lifts to a homomorphism into $`V`$.

## 2. A local character test

At a good prime $`p\nmid m`$ let
```math
A_{m,p}=E(\mathbb Q_p)/mE(\mathbb Q_p)
         \simeq E(\mathbb F_p)/mE(\mathbb F_p)
         \simeq V/(F-I)V,
```
where $`F`$ denotes arithmetic Frobenius on $`V`$. The formal subgroup is uniquely $`m`$-divisible. For the last identification, the map from the reduced quotient is given by the difference of a division point and its Frobenius translate, taken in the order $`FQ-Q`$. The kernel is zero since a fixed division point exists exactly for a divisible point. The orders agree since the kernel and cokernel of $`F-I`$ on $`V`$ have the same size. This is also the unramified Kummer description of $`\operatorname{loc}_p\alpha`$ for $`\alpha\in S_m`$. Indeed $`m`$-division of an integral point on the good model is finite étale, so its division points are defined over an unramified extension, and the cocycle evaluates as stated.

Write $`A^\vee=\operatorname{Hom}(A,\mathbb Q/\mathbb Z)`$. Call a character primitive at level $`m`$ if its exact order is $`m`$. Define
```math
D_{m,p}(\alpha)=\sum_{\substack{\lambda\in A_{m,p}^\vee\\
                               \operatorname{ord}\lambda=m}}
                 e^{2\pi i\lambda(\operatorname{loc}_p\alpha)}.
```
This is an integer. In fact for $`A=A_{m,p}`$, $`z=\operatorname{loc}_p\alpha`$,
```math
D_{m,p}(\alpha)=\sum_{d\mid m}\mu(m/d)\,|A/dA|\,
                                             \mathbf1_{z\in dA}.     \tag{3}
```
The sum over characters of order dividing $`d`$ is the ordinary orthogonality sum on $`A/dA`$, then use Möbius inversion. Away from split primes the test really is membership in $`dA`$. For example when $`m=\ell^2,\ d=\ell,\ A=\mathbb Z/\ell`$, every element is killed by $`m/d`$, but $`dA`$ is zero.

**Orthogonality over primes.** For every $`\alpha\in S_m`$,
```math
\begin{aligned}
       \operatorname{Av}_p D_{m,p}(\alpha)&=\mathbf1_{\alpha=0},\\
       \operatorname{Av}_{p,\mathrm{split}}D_{m,p}(\alpha)&=
                    J_2(m)\mathbf1_{\alpha=0},\qquad
            J_2(m)=m^2\prod_{\ell\mid m}(1-\ell^{-2}).
  \end{aligned}                                                     \tag{4}
```

For a proof fix $`F`$ as in §1. Characters in the sum correspond to primitive rows $`\lambda:V\to\mathbb Z/m`$ with $`\lambda F=\lambda`$, using $`j\mapsto j/m\bmod1`$ to identify the values with $`m`$-torsion in $`\mathbb Q/\mathbb Z`$. Such a row is surjective and admits a right inverse, even when $`m`$ is composite. Consequently composition with $`\lambda`$ maps the shift group $`\operatorname{Hom}(S_m,V)`$ onto the whole dual of $`S_m`$. Conditional on $`F`$ the character $`\lambda\circ\operatorname{loc}_p`$ is therefore uniform on this dual. Its exponential on $`\alpha`$ averages to $`\mathbf1_{\alpha=0}`$. The sum over fixed rows is conjugacy invariant, since conjugation changes a cocycle value by the corresponding linear action plus a term in the new $`(F-I)V`$.

For $`F=I`$ all $`J_2(m)`$ primitive rows occur. Averaging over all $`F`$, their mean fixed count is one by the orbit-counting lemma. Indeed the full linear group acts transitively on primitive rows. A row whose entries generate the unit ideal can be extended to an invertible matrix by Bézout. This proves (4).

### Conditioning on splitting

If $`\alpha`$ has exact order $`d\mid m`$, then conditional on splitting, the probability that $`t\operatorname{loc}_p\alpha=0`$ is
```math
\left(\frac{\gcd(d,t)}d\right)^2.    \tag{5}
```
In fact (2) gives two independent uniform characters of $`S_m`$. Restriction of the full dual to $`\langle\alpha\rangle`$ is onto by finite abelian duality, so their individual evaluations are uniform in the subgroup of order $`d`$. On split primes $`A\simeq(\mathbb Z/m)^2`$, hence $`z\in (m/t)A`$ is equivalent to $`tz=0`$ for $`t\mid m`$. Dividing (3) by $`J_2(m)`$ and averaging thus gives
```math
\frac{\displaystyle\sum_{t\mid\operatorname{rad}m}
            \mu(t)t^{-2}\big(\gcd(d,t)/d\big)^2}
       {\displaystyle\prod_{\ell\mid m}(1-\ell^{-2})}
                                      =\mathbf1_{d=1}.
```
For $`d>1`$ any $`\ell\mid d`$ gives a zero factor after removing $`d^{-2}`$. This checks all repeated prime powers in $`m`$. Splitting in the full Kummer extension of the Selmer classes would instead force every cocycle value on Frobenius to be zero and lose this test.

## 3. Localizations of global torsors

Let $`J_{m,p}=\operatorname{im}(S_m\to A_{m,p})`$. The distinct localizations counted by $`g_{m,p}`$ correspond precisely to primitive characters annihilating $`J_{m,p}`$. For clarity, use the self-dual Kummer local conditions on $`E[m]`$ and relax only at $`p`$ to full local cohomology. The local quotient is $`H^1(\mathbb Q_p,E)[m]\simeq A_{m,p}^\vee`$ by the Kummer sequence and local Tate duality. The finite Poitou–Tate comparison gives exactness of
```math
S_m\longrightarrow S_m^{\mathrm{rel},p}
                 \longrightarrow A_{m,p}^\vee
                 \longrightarrow S_m^\vee
```
at the two middle groups, with the last map dual to localization. This is the same comparison as in [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md) §2, here with the full local relaxation. Quotienting the global groups by $`G/mG`$ gives $`\mathcal X[m]`$ and all the classes killed by $`m`$ locally trivial off $`p`$. Thus the image consists of exactly the desired annihilator, and each localization has $`x_m`$ lifts.

Consequently
```math
g_{m,p}=\frac1{s_m}\sum_{\alpha\in S_m}D_{m,p}(\alpha).
                                                                        \tag{6}
```
Equations (4) and (6) give (1), since $`s_m=m^2x_m`$. Averaging in (6) only over $`G/mG`$ counts instead the primitive local characters annihilating rational points. Their all-prime mean is $`1/m^2`$, the same as the mean of the **global** count $`|\mathcal C_{m,p}|`$. This is a mean identity, without an assertion of equality prime by prime.

For example with $`m=\ell`$ an odd prime, put $`s_\ell=\ell^h`$. The only possible values of $`g_{\ell,p}`$ are $`0,\ell-1,\ell^2-1`$. The last occurs exactly when $`F=I`$ and the entire Selmer image is zero. Thus
```math
\begin{aligned}
    \operatorname{dens}(g_{\ell,p}=\ell^2-1)
                   &=\ell^{-2h}/|\operatorname{GL}_2(\mathbb F_\ell)|,\\
    \operatorname{dens}(g_{\ell,p}>0)
                   &=\frac{\ell^{-h}}{\ell-1}-
                         \frac{\ell^{1-2h}}{|\operatorname{GL}_2(\mathbb F_\ell)|}.
 \end{aligned}
```
The first formula follows from (2), the second from the mean in (1). Here the densities are natural densities among primes and exist by finite Chebotarev.

A further consequence is the iterated sum
```math
\lim_{M\to\infty}
      \operatorname{Av}_p\!
      \sum_{\substack{1\le m\le M\\m\ {\rm odd}}}|\mathcal C_{m,p}|
                           =\sum_{m\ {\rm odd}}\frac1{m^2}
                           =\frac{\pi^2}8,                          \tag{7}
```
where $`\mathcal C_{1,p}`$ consists of the zero class and primes dividing any tested level may be omitted for fixed $`M`$. This does not assert the analogous limit with $`M`$ growing with $`p`$.

## 4. The class of a completion

Use the arrays $`D,D'`$ and the systems $`(C,L),(C',L')`$ of the divisor note. Choose geometric origins $`O_C,O_{C'}`$ with $`m[O_C]\sim L,\ m[O_{C'}]\sim L'`$. The cocycle $`\sigma O_C-O_C`$ has values in $`V`$, with class denoted by $`\xi_D`$. It belongs to $`S_m`$, since the underlying torsor has local points at every place. It depends only on the system up to translation. As the systems run over the $`m^2x_m`$ choices of the divisor note they give precisely the elements of $`S_m`$, each once. Indeed for a fixed torsor replacing the degree-$`m`$ class by its translate in the Picard variety by $`R\in G`$ changes this cocycle class by the Kummer class $`\delta_m(R)`$. These classes run once through the kernel $`G/mG`$ of $`S_m\to\mathcal X[m]`$. The same assertions hold for $`D'`$.

For the total displacement $`P\in G`$ define
```math
\alpha(D,D',P)=\xi_{D'}-\xi_D-\delta_m(P).
```
Then the global completion of that displacement exists exactly when $`\alpha=0`$. To verify the signs, write the geometric points in the coordinates centered at the chosen origins. Both sums of coordinates are zero. An equivariant isomorphism in these coordinates is translation by $`T`$, and its displacement as in (5) of the divisor note is $`-mT`$. The Galois action on such translations is
```math
T\longmapsto \sigma T+
                      (\sigma O_{C'}-O_{C'})-(\sigma O_C-O_C).
```
Taking $`T`$ to be the negative of a division point of $`P`$ gives exactly the indicated cocycle. A trivial torsor of choices has a fixed translation and conversely. Such a fixed translation is unique since $`G[m]=0`$.

At a good prime $`p\nmid m`$ take the local coordinates $`Y_i,Y'_j`$ of the divisor note, now relative to local rational origins. Let
```math
R_p(D)=\sum_iY_i\bmod mE(\mathbb Q_p)
                                         \quad\in A_{m,p}.
```
This is independent of the local origin and of the ordering. In these coordinates the displacement condition is $`mT=\sum_j Y'_j-\sum_iY_i-P`$, hence
```math
\operatorname{loc}_p\alpha
                         =R_p(D')-R_p(D)-P\quad\text{in }A_{m,p}.
```
In particular (3)–(4) express the indicator of a rational solution of the displacement equations by a prime average using only local sums. For a pair of proposed displacements $`P,Q`$, the indicator for two completions is the same average for $`P`$ times $`\mathbf1_{P-Q\in mG}`$, by (10) of the divisor note.

## 5. Nonnegative local sums and the leading coefficient

At fixed $`m`$ put $`\nu_B(D)=w(D)/\sum_{D'}w(D')`$ on the arrays $`\mathcal P_m(B)`$ of the divisor note for all large $`B`$. Use the local sum
```math
\mathcal E_{m,p}(B)=
          \sum_{\substack{\lambda\in A_{m,p}^\vee\\
                              \operatorname{ord}\lambda=m}}
          \left|\sum_D\nu_B(D)e^{2\pi i\lambda(R_p(D))}\right|^2.      \tag{8}
```
This nonnegative number is rational by expanding the squares and using (3). Thus (8) can be computed with integer divisibility tests and rational weights, without constructing characters. If $`v_B(\xi)=\sum_{\xi_D=\xi}\nu_B(D)`$, then
```math
\begin{aligned}
      \operatorname{Av}_p\mathcal E_{m,p}(B)
                            &=\sum_{\xi\in S_m}v_B(\xi)^2,\\
      \lim_{B\to\infty}\mathcal E_{m,p}(B)&=g_{m,p},\\
      \lim_{B\to\infty}\operatorname{Av}_p \mathcal E_{m,p}(B)
                            &=\operatorname{Av}_p g_{m,p}
                              =1/(m^2 x_m).                         \tag{9}
 \end{aligned}
```
For the first identity expand (8) and apply (4) to the difference of the two Selmer classes. For the second, (11) of the divisor note gives $`v_B(\xi)\to1/s_m`$. The inner average then tends to one for characters annihilating $`J_{m,p}`$ and zero otherwise. This convergence after summing the squares is uniform in $`p`$ at fixed $`m`$, with error at most $`2m^2\sum_\xi |v_B(\xi)-1/s_m|`$. This proves the interchange. The same argument applies to weights proportional to $`w(D)r_q(D)`$ for any fixed good modulus $`q`$, by the system-independent mean in (12) of the divisor note.

For comparison put
```math
h_{m,p}=\#\{\lambda\in A_{m,p}^\vee:
           \operatorname{ord}\lambda=m,\quad\lambda(G)=0\}.
```
Here $`\lambda(G)`$ means evaluation on the rational reduction image. Then $`0\le g_{m,p}\le h_{m,p}`$ and
```math
\operatorname{Av}_p(h_{m,p}-g_{m,p})
                             =\frac{1-x_m^{-1}}{m^2}.               \tag{10}
```
Thus when $`x_m>1`$, a positive density of primes has a primitive character trivial on the rational reduction image that is absent among the localizations of the global classes killed by $`m`$. Positivity follows also directly from boundedness and finite Chebotarev. The mean deficit is zero exactly when $`x_m=1`$.

### A substitution in the rational statistic

Here is a version with all global completions replaced by (8). Take the level $`m`$, height parameter $`t`$, cutoff $`b_t`$, weight $`w_*`$, local orders $`N_d`$ and rational kernel $`\kappa_n`$ of the divisor note, and put
```math
A_n=\frac1{t^2}\sum_{P,Q\in G}b_t(P)b_t(Q)w_*(Q)
                       \sum_{d\le2^{n+1}}\frac d{N_d}\kappa_n(d).
```
It is a finite sum. Equations (5)–(6) and §6 of [`rational-torsor-mean.md`](rational-torsor-mean.md) for the unrestricted point sums, with (2) of [`rational-torsor-scale.md`](rational-torsor-scale.md), give
```math
A_n=\frac{\pi^3}{2\sqrt{17}}\mathcal B_E
                              +O_E(e^{-\epsilon n}).
```
Indeed the two normalized point sums tend to $`d_E\pi/\sqrt{R_E}`$ and $`2d_E\pi^2/(\sqrt{R_E}\Omega_E\sqrt{17})`$, and the last sum tends to $`C_E/(4c)`$. By (9) this gives
```math
\lim_{B\to\infty}\operatorname{Av}_p
                   m^2 A_n\mathcal E_{m,p}(B)
       =\frac{\pi^3}{2\sqrt{17}}\frac{\mathcal B_E}{x_m}
                              +O_E(e^{-\epsilon n}).               \tag{11}
```
The order of the two inner limits may be reversed. In particular the difference from the limiting completion sum (7) of the divisor note is exponentially small in $`n`$, after the indicated limits. Equality at finite cutoffs is not claimed.

For $`m`$ increasing as in that note, showing that the left side of (11) tends to $`\pi^3/(2\sqrt{17})`$ is equivalent to strong BSD for this curve under the stated rank and two-descent inputs. Formula (7) also writes this target as $`4\pi/\sqrt{17}`$ times the iterated mean of all odd-order global counts there. The obstacle is to compare the distinct local images in (8) with the real and height factors in $`A_n`$. Using the global counts of the first column in (1), or just the rational-point characters $`h_{m,p}`$, instead of the distinct localizations replaces the mean factor $`m^2\operatorname{Av}_p g_{m,p}=1/x_m`$ by one. The identity for the mean number of lifts alone cannot establish the required comparison.

## 6. Finite checks

The [companion program](../checks/incidence-character-pencil-modular-completions-check.py) verifies the primitive row orbit means at $`m=3,5,9,15`$, checks the character sum (3) by exact cyclotomic reduction on every two-generator quotient type at those levels, and checks (5) for each divisor order. In finite level-three models of Selmer dimensions two and four the mean numbers of distinct local images are $`1/9,1/81`$, respectively, while both global counts have mean $`1/9`$. These dimensions serve as test data. The check also computes $`h_{3,p}`$ on the actual curve through prime 500, finding 86 zeros and four values two among the good primes other than three. This small sample tests only the rational reduction side and does not estimate $`x_3`$.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
