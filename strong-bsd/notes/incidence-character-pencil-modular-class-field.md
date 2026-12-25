# Odd prime-power Selmer groups from a dual-row field

**Research draft, 20 December 2026.** The program tests a degree-eight point field and local primitivity through 5,000. The general description of the Selmer groups and the local arguments still need review. The note has no Lean verification or external review.

Take $`E:y^2=x(x-10)(x-17)`$, $`G=E(\mathbb Q)`$ and $`\mathcal X=\operatorname{Sha}(E/\mathbb Q)`$. Use the free generators $`P_1=(1,12),P_2=(8,12)`$, torsion group of order four and reduction data of [`cassels-full-analytic.md`](cassels-full-analytic.md). Let $`\ell`$ be **any odd prime**, $`q=\ell^a,\ a\ge1`$, $`R=\mathbb Z/q`$, $`V=E[q]`$ and $`F=\mathbb Q(E[q])`$. The full linear image is $`\Gamma=\operatorname{GL}_2(R)`$ by §1 of [`incidence-character-pencil-modular-completions.md`](incidence-character-pencil-modular-completions.md). Choose a basis of $`V`$. A row is an $`R`$-linear functional on $`V`$ with values in $`R`$ with trivial Galois action on the values. A primitive row is onto. Fix one such row $`\lambda_0`$ and let $`K\subset F`$ be its field of definition. Then
```math
[K:\mathbb Q]=q^2(1-\ell^{-2}).
```
Write $`\iota`$ for the involution induced by the central element $`-I`$ on $`K`$. Let $`\operatorname{Cl}(K)^-`$ denote the minus part of its ordinary ideal class group at $`\ell`$.

We give an explicit quotient $`B_q`$ of $`\operatorname{Cl}(K)/q`$ in §4 and prove
```math
\boxed{\begin{aligned}
        \operatorname{Hom}(B_q,R)&\simeq
          \ker\big(\operatorname{Sel}_q(E)\to H^1(\mathbb Q_\ell,V)\big),\\
        q|\mathcal X[q]|&\le |B_q|
                    \le|\operatorname{Cl}(K)^-[q]|.
 \end{aligned}}                                                     \tag{1}
```
Equality in the lower bound holds whenever some rational point generates $`E(\mathbb Q_\ell)/\ell E(\mathbb Q_\ell)`$. A ray class variant in §5 computes the full Selmer group without this local hypothesis. The proof treats additive reduction at two and multiplicative reduction at $`5,7,17`$, also when one of the latter is $`\ell`$.

For $`q=3`$ the strict group in (1) already has a presentation by an incidence correspondence in [`cassels-lines.md`](cassels-lines.md). We use a different description by norm relations valid at all odd powers. Throughout, unramified means trivial on inertia as a cohomology class, and the strict condition at $`\ell`$ means zero in finite-coefficient cohomology.

## 1. Contraction on primitive rows

For a cocycle $`z`$ on $`G_{\mathbb Q}`$ with values in $`V`$, the contraction
```math
\theta(\sigma)=\lambda_0 z(\sigma),
                           \qquad \sigma\in G_K                     \tag{2}
```
is a character $`G_K\to R`$ depending only on its cohomology class. For $`\lambda=\tau\lambda_0=\lambda_0\rho(\tau)^{-1}`$ let $`K_\lambda=\tau K`$, and let
```math
\theta_\lambda(\sigma)=\theta(\tau^{-1}\sigma\tau),
                               \qquad\sigma\in G_{K_\lambda}.
```
This is independent of the choice of $`\tau`$ since a character is conjugation invariant on its domain. For (2) the conjugate is exactly $`\lambda z(\sigma)`$, by the cocycle formula and the stabilizer property.

**Image criterion.** Map (2) is injective on $`H^1(\mathbb Q,V)`$. Its image is exactly the continuous characters satisfying both conditions below.

* $`\theta_{-\lambda_0}=-\theta`$ on $`G_K`$.
* For every $`\sigma\in G_F`$ there is a vector $`v_\sigma\in V`$ such that $`\theta_\lambda(\sigma)=\lambda v_\sigma`$ for every primitive row $`\lambda`$.

Indeed the conditions hold for contractions. Conversely the coordinate rows determine $`v_\sigma`$ uniquely, so $`\sigma\mapsto v_\sigma`$ is a continuous homomorphism on $`G_F`$. Conjugating the row identities shows it is $`\Gamma`$-equivariant. The restriction map
```math
H^1(\mathbb Q,V)
                  \longrightarrow \operatorname{Hom}(G_F,V)^\Gamma
```
is an isomorphism by inflation-restriction, since $`H^i(\Gamma,V)=0`$ for $`i=1,2`$. For this vanishing use the central subgroup $`\{I,-I\}`$. Its positive cohomology vanishes by averaging and its invariants vanish by oddness of $`q`$, so the Hochschild–Serre spectral sequence has zero terms. This also proves the required injectivity using all conjugates of (2).

Take the class restricting to $`v_\sigma`$. The difference between its contraction and $`\theta`$ factors through $`\operatorname{Gal}(F/K)`$. Conjugation by $`-I`$ acts trivially on this group and negates the difference by the first condition. Hence that difference is zero. This last step avoids assuming the row stabilizer has no characters of $`\ell`$-power order.

## 2. Inertia away from $`\ell`$

For a subgroup $`D\subset G_{\mathbb Q}`$, vanishing of every contraction $`\lambda z`$ on the corresponding $`D\cap G_{K_\lambda}`$ implies vanishing of the cocycle on $`D\cap G_F`$, since the coordinate rows already separate $`V`$. Thus $`z|_D`$ descends to a cocycle on $`\rho(D)`$. If $`\rho(D)`$ contains a scalar $`uI`$ with $`u-1`$ invertible in $`R`$, that cocycle is a coboundary. Comparing its values at $`g(uI)`$ and $`(uI)g`$ gives this directly. In the other direction a coboundary is killed by every stabilizing row. These tests on the conjugate characters amount to testing at every place of $`K`$ above the underlying rational prime, by conjugation of decomposition and inertia groups.

We check that at every $`p\ne\ell`$ a contraction is unramified at all places over $`p`$ if and only if the original class is unramified at $`p`$.

* At good reduction the linear inertia action is trivial, so the vanishing on the kernel alone suffices.
* At a multiplicative prime $`p=5,7,17`$ different from $`\ell`$, after the unramified quadratic extension the Tate parameter has valuation two. The inertia image in a suitable basis is generated by
```math
U=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
```
Indeed the roots of unity of order $`q`$ and the $`q`$-th roots of any unit are unramified here and the valuation two is prime to $`\ell`$. The primitive row $`(0,1)`$ is fixed by $`U`$. The vanishing of its contraction means that the descended cocycle evaluated on $`U`$ belongs to $`R(1,0)^{\mathsf t}=(U-I)V`$. Subtracting a coboundary kills the generator and hence the cocycle.
* At two the conductor exponent is five. In the conductor formula the codimension of inertia invariants is at most two, so wild inertia acts nontrivially on the $`\ell`$-adic Tate module. Its image modulo $`\ell`$ remains nontrivial since it is pro-two and the reduction kernel is pro-$`\ell`$. Its image modulo $`q`$ is therefore a nontrivial finite two-group. The determinant is trivial on inertia since $`\ell\ne2`$. Any involution in this subgroup is $`-I`$. Indeed the two eigensummands for an involution split by the projectors $`(1\pm g)/2`$ over $`R`$, and determinant one excludes the two different signs. A nonidentity involution must then act as $`-I`$. Apply the scalar argument. This includes $`\ell=3`$.

At $`p\ne\ell`$ the local Kummer condition here equals the unramified one. The geometric component groups have orders one or two. Over the maximal unramified extension, multiplication by $`q`$ is onto the group of points, by divisibility on the connected smooth special fiber over the algebraic closure, invertibility on components and Hensel lifting. Thus the local Kummer image is unramified. Its size is $`|V^{G_{\mathbb Q_p}}|`$ by the kernel-cokernel formula on the finite quotient by the uniquely $`q`$-divisible formal subgroup. Unramified classes have the same size by the kernel-cokernel formula for Frobenius minus one on $`V^{I_p}`$, proving equality. At infinity odd-order cohomology in degree one vanishes.

## 3. The places over $`\ell`$

The decomposition image on $`V`$ contains a scalar $`uI`$ with $`u-1`$ invertible. It suffices to find a nonidentity scalar modulo $`\ell`$. Indeed a lift $`g`$ of such a scalar $`\bar u I`$ can be written $`u_0(I+\ell A)`$. The power $`g^{\ell^{a-1}}`$ is scalar modulo $`q`$ by the binomial theorem and its scalar is still $`\bar u`$ modulo $`\ell`$.

### Good ordinary or nonsplit multiplicative reduction

At a good prime write $`N_\ell=|E(\mathbb F_\ell)|`$. It is divisible by four by rational two-torsion and is strictly less than $`4\ell`$ by Hasse. Hence $`\ell\nmid N_\ell`$. In the ordinary case reduction of $`E[\ell]`$ onto the étale quotient gives a one-dimensional unramified quotient. Its Frobenius eigenvalue $`b`$ is not one, since otherwise the reduced curve would have a rational point of order $`\ell`$. For nonsplit multiplicative reduction the Tate sequence twisted by the unramified quadratic character likewise gives an unramified quotient with $`b=-1`$. All three odd bad primes of this curve are nonsplit.

In the triangular representation modulo $`\ell`$, choose a lift of arithmetic Frobenius with determinant $`b^2`$. This is possible since the determinant is cyclotomic and cyclotomic inertia at $`\ell`$ surjects onto $`\mathbb F_\ell^\times`$. The two diagonal entries are now $`b,b`$. Raising to the $`\ell`$-th power kills any unipotent part and gives $`bI`$.

### Good supersingular reduction

All nonzero $`\ell`$-torsion specializes to the origin. In the formal parameter the multiplication series has linear term $`\ell T`$, all coefficients of degrees $`2,\ldots,\ell^2-1`$ divisible by $`\ell`$, and a unit coefficient at degree $`\ell^2`$, by height two of the supersingular formal group. Thus every nonzero torsion parameter has valuation $`1/(\ell^2-1)`$, by comparing the least valuations in its equation. The ramification index of its field is divisible by $`\ell^2-1`$. Accordingly the inertia orbit has at least $`\ell^2-1`$ elements, so it is the entire set of nonzero vectors. The inertia image has order divisible by $`\ell^2-1`$, whereas its determinant image has order dividing $`\ell-1`$. Its determinant kernel has even order and contains an involution, necessarily $`-I`$ modulo $`\ell`$. This finishes the scalar proof.

### Local detection and the point condition

By the first paragraph of §2 and the scalar proof, the map
```math
H^1(\mathbb Q_\ell,V)\longrightarrow
                   \prod_{w\mid\ell} H^1(K_w,R)
```
given by contraction at all places is injective. Thus the strict condition is exactly that the row character be trivial on the local Galois groups at **all** primes over $`\ell`$.

For the usual Kummer condition take $`N_\ell=|E(\mathbb Q_\ell)/E_1(\mathbb Q_\ell)|`$, agreeing with the good-prime notation and equal to $`2(\ell+1)`$ in the nonsplit multiplicative cases here. It is prime to $`\ell`$ in every case. The formal subgroup identifies by its logarithm with $`\ell\mathbb Z_\ell`$. On this disk the logarithm has leading term the parameter $`z=-x/y`$ and higher terms of degree $`i`$ with denominators dividing $`i`$, by integrating the integral invariant differential. For odd $`\ell`$, the higher terms raise valuation, also on differences, giving the isomorphism by successive lifting. Consequently
```math
E(\mathbb Q_\ell)/qE(\mathbb Q_\ell)
                  \simeq \ell\mathbb Z_\ell/q\ell\mathbb Z_\ell
                  \simeq R .
```
Choose $`U_\ell`$ in the formal group with parameter $`\ell`$. The contraction of its Kummer class gives a tuple $`\kappa`$ of local characters at $`w\mid\ell`$, using the same row embeddings as the displayed local map. The ordinary condition on the tuple of restrictions is membership in $`R\kappa`$, with a **single common multiplier**. This follows from injectivity and the cyclic description of the Kummer image.

## 4. The ordinary ideal class quotient

Let $`C(M)`$ for $`M=K,F`$ denote the ordinary ideal class group, modulo the classes of all primes over $`\ell`$, and then modulo $`q`$. Use additive notation. For a primitive row $`\lambda=\tau\lambda_0`$ define
```math
N_\lambda:C(F)\longrightarrow C(K),
             \qquad N_\lambda=\tau^{-1}\circ N_{F/K_\lambda}.
```
The transport of the norm is independent of $`\tau`$, since any two such choices differ on the right by an automorphism fixing $`K`$. Norms send the classes of primes over $`\ell`$ into the indicated subgroup. Let $`e_1,e_2`$ be the coordinate rows, and form
```math
B_q=\frac{C(K)}
       {(1+\iota)C(K)+
          \displaystyle\sum_{\lambda=(u,v)\ {\rm primitive}}
               (N_\lambda-uN_{e_1}-vN_{e_2})C(F)} .                 \tag{3}
```
The sum denotes the subgroup generated by the images of the displayed maps.

By global class field theory the characters of $`C(K)`$ with values in $`R`$ are the exponent-dividing-$`q`$ everywhere unramified characters of $`G_K`$ trivial at the primes over $`\ell`$. The archimedean condition is automatic. Restriction of $`\theta_\lambda`$ to $`G_F`$ corresponds to precomposition of $`\theta`$ by $`N_\lambda`$, by reciprocity and compatibility with norms. Hence the two sets of relations in (3) give precisely the two conditions in §1. Applying §§2–3 now proves the first assertion of (1). In particular $`B_q`$ is a quotient of the minus part of $`\operatorname{Cl}(K)/q`$, whose order is $`|\operatorname{Cl}(K)^-[q]|`$ by the kernel-cokernel formula on the finite minus group.

Write $`y_q`$ for the order of the image of $`\operatorname{Sel}_q(E)`$ in $`E(\mathbb Q_\ell)/qE(\mathbb Q_\ell)`$. The Kummer exact sequence gives $`|\operatorname{Sel}_q(E)|=q^2|\mathcal X[q]|`$. Thus
```math
|B_q|=\frac{q^2|\mathcal X[q]|}{y_q},
                           \qquad y_q\le q,                         \tag{4}
```
which completes (1). For a measure of the possible defect define
```math
b_\ell=\min_{i=1,2}v_\ell\big(z([N_\ell]P_i)\big)-1,\qquad
                         b_{\ell,a}=\min(a,b_\ell).
```
The two parameters are nonzero and formal. Since $`N_\ell`$ is a unit at $`\ell`$, the image of $`G/qG`$ in the local quotient has order exactly $`q/\ell^{b_{\ell,a}}`$, by the formal logarithm calculation. Therefore
```math
q|\mathcal X[q]|\ \le\ |B_q|\
                    \le q\ell^{b_{\ell,a}}|\mathcal X[q]|.          \tag{5}
```
For $`b_\ell=0`$ both bounds are equal at every power. When $`b_\ell>0`$ the upper and lower bounds may differ. Using the rational point image in place of the full Selmer image in (4) would require an additional argument.

## 5. The full ray class version

Write $`e_w`$ for the absolute ramification index at $`w\mid\ell`$ in a number field $`M`$. Use the modulus
```math
\mathfrak m_M=\prod_{w\mid\ell}
                       \mathfrak p_w^{\,a e_w+\lfloor e_w/(\ell-1)\rfloor+1}
```
and let $`C^{\rm ray}(M)`$ be its ray class group modulo $`q`$. This captures every character of exponent dividing $`q`$ unramified outside $`\ell`$. Indeed $`\log`$ and $`\exp`$ identify the principal units of depth $`j=\lfloor e_w/(\ell-1)\rfloor+1`$ with the additive ideal of that depth. Units of depth $`j+a e_w`$ are $`q`$-th powers by this identification, so the specified conductor bound suffices. There is no real-place contribution for odd $`q`$.

Use the norm maps of (3) on these groups modulo $`q`$. They are well defined since the deep units in the extension are $`q`$-th powers and their norms are then $`q`$-th powers downstairs. This also follows by restricting the characters, using the conductor bound just proved. Put
```math
U=\prod_{w\mid\ell}K_w^\times/(K_w^\times)^q,\qquad
                   j:U\longrightarrow C^{\rm ray}(K)
```
using ideles supported over $`\ell`$. By local reciprocity the tuple $`\kappa`$ of §3 is one character of $`U`$, with values in $`R`$. Let $`B_q^{\rm ray}`$ be (3) with $`C^{\rm ray}`$ in place of $`C`$, adding $`j(\ker\kappa)`$ to the denominator. A character of the resulting quotient restricts on $`U`$ to a multiple of $`\kappa`$. Conversely every such multiple kills $`\ker\kappa`$, since $`U/\ker\kappa`$ is cyclic and the character on it is determined by its value on a generator. Thus
```math
\operatorname{Hom}(B_q^{\rm ray},R)\simeq
                 \operatorname{Sel}_q(E),\qquad
                      |B_q^{\rm ray}|=q^2|\mathcal X[q]|.           \tag{6}
```
This version works without any test on the rational points at $`\ell`$. It uses the local point $`U_\ell`$, a formal group generator, and its Kummer division data.

## 6. An unramified extension and the prime test

Inside the abelian extension of $`K`$ corresponding by reciprocity to $`B_q^{\rm ray}`$, denote by $`L_{\rm all},L_{\rm rat},L_{\rm str}`$ the fields cut out by the contracted characters from the full Selmer group, its rational point subgroup and its strict subgroup, respectively. The last two fields lie in the first. Finite character duality gives
```math
[L_{\rm all}:K]=q^2|\mathcal X[q]|,\qquad
   [L_{\rm rat}:K]=q^2,\qquad
   \operatorname{Gal}(L_{\rm all}/L_{\rm rat})
                          \simeq\operatorname{Hom}(\mathcal X[q],R). \tag{7}
```
Use $`j/q\bmod1`$ to identify $`R`$ with the subgroup of order $`q`$ of $`\mathbb Q/\mathbb Z`$. In particular $`L_{\rm rat}`$ can be constructed from the affine $`q`$-division actions on just the two rational generators by taking (2).

The compositum $`L_{\rm str}L_{\rm rat}`$ is unramified over $`L_{\rm rat}`$ and split at its primes above $`\ell`$, by base change of the corresponding properties of $`L_{\rm str}/K`$. Moreover
```math
[L_{\rm all}:L_{\rm str}L_{\rm rat}]
                  =\frac{y_q}{q/\ell^{b_{\ell,a}}}
                      \ \mid\ \ell^{b_{\ell,a}}.                   \tag{8}
```
Indeed the dual of this remaining Galois group is the full Selmer group modulo the sum of the strict and rational subgroups, which is the quotient of their local images, full by rational. It is cyclic, with the order in (8). In particular $`b_\ell=0`$ implies that **the entire extension** in (7) over $`L_{\rm rat}`$ is unramified and split above $`\ell`$.

There is a direct interpretation of the primitive local counts of the completion note. For good $`p\nmid q`$ let $`g_{q,p}`$ count distinct order-$`q`$ localizations of the global classes killed by $`q`$ and trivial away from $`p`$, and $`h_{q,p}`$ count primitive local characters trivial on the rational image. Then
```math
\begin{aligned}
    g_{q,p}&=\#\{\mathfrak p\mid p\text{ of }K:
              f(\mathfrak p/p)=1,\ \mathfrak p\text{ splits completely in }
                                                      L_{\rm all}/K\},\\
    h_{q,p}&=\#\{\mathfrak p\mid p\text{ of }K:
              f(\mathfrak p/p)=1,\ \mathfrak p\text{ splits completely in }
                                                      L_{\rm rat}/K\}.
 \end{aligned}                                                       \tag{9}
```
To see this, a degree-one prime of the row field above $`p`$ is a Frobenius-fixed primitive row. The contracted Frobenius values are the evaluations of this primitive character on the Kummer images in $`E(\mathbb F_p)/qE(\mathbb F_p)`$. Vanishing on every Selmer class is exactly the first splitting condition by reciprocity, and the local character then lifts by Poitou–Tate duality as in §3 of the completion note. The same proof with rational points alone gives the second equality. In particular (7) identifies the extension degree whose reciprocal is the quotient of the two prime means.

## 7. Tests on the curve and a criterion at every prime

At $`\ell=3`$, the dual representation is $`E^{(-3)}[3]`$ by the Weil pairing and the cyclotomic quadratic character. A check of the field description uses
```math
\begin{aligned}
                 h(t)&=t^8-12t^6-1260t^4-132300,\\
                    X&=t^2-30,\qquad Y=t^7/420-t^5/35-5t^3/2 .
 \end{aligned}
```
Modulo $`h`$ one has $`Y^2=X(X+30)(X+51)`$ and $`3X^4+324X^3+9180X^2-1530^2=0`$, the latter being the three-division polynomial. Thus any root gives a nonzero three-torsion point of the twist, whose orbit has size eight by the full linear action. Its field is precisely the octic field of $`h`$. The certified quotient bound for that field reported in [`cassels-base-three.md`](cassels-base-three.md) §1 gives class number dividing 48. Using that input, (1) forces $`|B_3|=3`$ and $`\mathcal X[3]=0`$. This recovers the same conclusion without repeating that class-number certification.

The [companion program](../checks/incidence-character-pencil-modular-class-field-check.py) checks $`b_\ell=0`$ at every odd prime through 5000. The first generator fails to generate locally modulo $`\ell`$ at 13 and 41 and the second at 7 and 223 in this range. Here are details of the finite test. Use $`X=x-9`$, so the equation becomes $`Y^2=X^3-73X+72`$ and the generator abscissas are $`-8,-1`$. For $`\ell\ge5`$ compute the division polynomials at these points modulo $`\ell^2`$ by the ordinary recursions, with $`2Y=24`$ invertible. At $`j=N_\ell`$ the check verifies directly that $`\ell\mid\psi_j`$ and
```math
X\psi_j^2-\psi_{j-1}\psi_{j+1}
                                      \not\equiv0\bmod\ell .
```
Thus $`v_\ell(z([j]P_i))=v_\ell(\psi_j)`$ from the abscissa formula, also at the odd bad primes in this test. The exceptional primes listed above are exactly the individual cases $`\ell^2\mid\psi_j`$. The calculation at three uses the rational group law and the same direct calculation checks the recursion results through 31. No assertion that $`b_\ell=0`$ for all primes follows from this finite range.

For an unrestricted odd prime a sufficient criterion for trivial $`\ell`$-primary $`\mathcal X`$ is
```math
|\operatorname{Cl}(K_\ell)^-[\ell]|\le\ell
```
where $`K_\ell`$ is the primitive dual-row field at level $`\ell`$. More generally $`|B_\ell|\le\ell`$ suffices and is equivalent to triviality if $`b_\ell=0`$. With no local test, (6) gives the necessary and sufficient criterion $`|B_\ell^{\rm ray}|=\ell^2`$. These are assertions about finite ideal class quotients. The field sizes grow with $`\ell`$. No uniform upper bound on those quotients or independent evaluation of the analytic leading coefficient is proved here.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
