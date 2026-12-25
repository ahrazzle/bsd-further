# Simultaneous nonvanishing at every character of a tame quotient

Take $`E:y^2=x(x-10)(x-17)`$, $`p=11`$, $`T=T_pE`$, and the rational free basis $`P_1=(1,12),P_2=(8,12)`$ modulo torsion. Write $`\omega_E`$ for the connected real period. Use the local and point facts in [`tame-height.md`](tame-height.md) and [`tame-transfer.md`](tame-transfer.md), in particular full $`p`$-adic image, prime-to-$`p`$ geometric component orders, good nonanomalous ordinary reduction at $`p`$, and
$`\mathrm{Ш}(E/\mathbb Q)[p^\infty]=0`$. The analytic comparison below uses the **proposed** compact-complex and characterwise ideal comparisons of [`tame-transfer.md`](tame-transfer.md) and [`tame-weierstrass.md`](tame-weierstrass.md). The prime selection and the computation of the residual transverse conditions are independent of the analytic comparison.

## 1. Statement

Fix $`a,n\ge1`$. There exist infinitely many systems of $`n`$ disjoint pairs of good primes
```math
(q_{i1},q_{i2})\quad (1\le i\le n),\qquad
                       q_{ih}\equiv1\bmod p^a,
```
and an abelian extension $`L/\mathbb Q`$ with group $`G=(\mathbb Z/p^a)^n`$. Both primes of pair $`i`$ have inertia and decomposition group the $`i`$-th coordinate subgroup. These are all the ramified primes, and $`p`$ splits completely. One can avoid any fixed finite set.

For **every** nontrivial character $`\chi`$ of $`G`$ let $`p^e`$ be its order, and $`p^{e_i}`$ the order on coordinate $`i`$. Write $`\pi=\zeta_{p^e}-1`$, $`v_\pi(\pi)=1`$, and use the primitive conductor and Gauss sum in
```math
\Theta_\chi=\frac{\tau(\bar\chi)L(E,\chi,1)}{\omega_E}.
```
Then
```math
\boxed{\quad v_\pi(\Theta_\chi)
                     =2\sum_{i:e_i>0}p^{e-e_i}.\quad}                 \tag{1}
```
In particular all these central values are nonzero, including characters with different local orders.

For **every** intermediate field $`F`$, write $`\Gamma=\operatorname{Gal}(F/\mathbb Q)`$, $`d=|\Gamma|=p^m`$, and denote the image of the $`i`$-th coordinate by $`I_i`$, of order $`p^{m_i}`$. Then
```math
\begin{aligned}
       \operatorname{rank}E(F)&=2,\\
       v_p\#\mathrm{Ш}(E/F)[p^\infty]
                    &=2\sum_i m_i\,d/p^{m_i}-2m.                    \tag{2}
 \end{aligned}
```
The primary group in (2) is finite. With the leading-factor conventions of [`tame-towers.md`](tame-towers.md) the same expression gives $`v_p(\mathcal B_F/\mathcal B_{\mathbb Q})`$, using the rational analytic rank input for the rank-two statement. For $`F=L`$ the exponent is $`2na(p^{a(n-1)}-1)`$. For a cyclic quotient of degree $`p^e`$ whose nontrivial local restrictions all have order $`p^e`$, it is $`2e(s-1)`$ if $`s`$ pairs occur.

## 2. Local coordinates and prime selection

Fix $`b\ge a`$, $`B=\mathbb Z/p^b`$, $`T_b=T/p^b T`$. Impose on all selected primes, including two auxiliary primes $`l_1,l_2`$ outside the pairs, arithmetic Frobenius
```math
U=\begin{pmatrix}1&1\\0&1\end{pmatrix}
                               \quad\text{on } T_b
```
in chosen coordinates. In particular they are $`1\bmod p^b`$. At a selected prime $`q`$ the unramified local line in $`H^1(\mathbb Q_q,T_b)`$ is $`T_b/(U-1)T_b\simeq B`$. It is the Kummer condition, identified with $`E(\mathbb F_q)/p^b`$. The transverse line consists of the multiples of a surjective tame additive character into $`B`$ times a generator of $`T_b^U`$. Its class is independent up to unit of the choice of character, since an unramified change takes values in $`T_b^U=(U-1)T_b`$. The two lines are complementary by inertia restriction and the unramified quotient. More explicitly the singular quotient is $`H^1(\text{inertia},T_b)^{\mathrm{Frob}}=T_b^{U=q}`$, a free line by $`q\equiv1\bmod p^b`$, and the transverse class generates it.

Both lines are isotropic for the local degree-one cup pairing via the Weil pairing. This uses unramifiedness for one line and the alternating pairing of an invariant vector with itself for the other. The local pairing is symmetric and perfect. Normalize transverse coordinates to be dual to unramified ones, identifying $`p^{-b}\mathbb Z/\mathbb Z`$ with $`B`$.

Choose the primes with the following conditions.

* At $`l_h`$ and at every $`q_{ih}`$ the unramified coordinate of $`\kappa_{p^b}(P_j)`$ is $`\delta_{hj}`$.
* At every $`q_{ih}`$, $`p`$ is a $`p^a`$-th power modulo $`q_{ih}`$. Distinct primes in the pairs are mutual $`p^a`$-th powers in each other's residue fields.
* Index the $`2n`$ primes in order by $`\alpha=(i,h)`$. Choose a class $`c_\alpha\in H^1(\mathbb Q,T_b)`$ with transverse entries $`1`$ at $`q_{ih}`$, $`-1`$ at $`l_h`$, ordinary Kummer elsewhere, and zero unramified coordinates at **both** $`l_1,l_2`$. Let $`M_{\alpha\beta}`$ read the unramified coordinate of $`c_\beta`$ at $`q_\alpha`$. Prescribe the $`2\times2`$ blocks
```math
M_{ii}=0,\qquad M_{ij}=C\ (i<j),\qquad M_{ij}=-C^t\ (i>j),
                  \qquad C=\begin{pmatrix}0&1\\0&0\end{pmatrix}.       \tag{3}
```

Here is the simultaneous construction. Once $`q_{ih}`$ is chosen, the required singular tuple for $`c_\alpha`$ annihilates the rational points modulo $`p^b`$. These exhaust the base $`\operatorname{Sel}_{p^b}`$, so Poitou–Tate supplies a class with those entries, as in [`tame-alternating.md`](tame-alternating.md) §2. Subtraction of rational point classes kills the two auxiliary unramified coordinates uniquely. Global reciprocity for the cups of any two classes gives $`M_{\alpha\beta}+M_{\beta\alpha}=0`$, because the auxiliary terms vanish and the other Kummer conditions are self-orthogonal. This also gives the zero diagonal since $`2`$ is a unit.

For the next prime, independently prescribe its point coordinates and the unramified coordinates there of all previously chosen classes. On the subgroup fixing $`T_b`$ the joint homomorphism of the point Kummer classes and all old classes surjects onto $`T_b^{\,2+\#\{\mathrm{old}\}}`$. Indeed their reductions modulo $`p`$ are independent, using the distinct singular entries at the old primes and then the two rational point classes. Restriction stays injective on their span by the central $`-I`$ argument. The joint image modulo $`p`$ is the whole module by simplicity and scalar endomorphisms of $`E[p]`$, as in [`tame-alternating.md`](tame-alternating.md) §4. Nakayama gives the statement at $`p^b`$.

One may simultaneously require this Frobenius to act trivially on the compositum $`D`$ of $`\mathbb Q(\mu_{p^b})`$, the $`p^a`$-th radicals of $`p`$ and the previous paired primes, and the cyclic degree-$`p^a`$ fields at those previous primes. In fact $`D/\mathbb Q`$ is solvable and
$`\mathbb Q(T_b)\cap D=\mathbb Q(\mu_{p^b})`$. The determinant kernel $`\mathrm{SL}_2(B)`$ is perfect by the transvection argument of [`tame-transfer.md`](tame-transfer.md) §7, valid at all $`b`$. Thus $`U`$ and the prescribed identity agree on the intersection. The joint homomorphism remains surjective on the subgroup fixing $`T_b`$ and $`D`$. Any quotient of its image lost on that subgroup would have action both by $`-1`$ and by $`+1`$ under a lift of $`(-I,1)`$ on the compositum. This is impossible for a nonzero $`p`$-group. Now adjust a lift of $`(U,1)`$ by this subgroup and apply Chebotarev, excluding all old primes and the fixed finite list. This imposes the lower triangular entries in (3). Reciprocity gives the others. The two auxiliary primes are first chosen using just the point classes.

For each pair take the product of any two primitive characters of order $`p^a`$ at its primes. Take $`L`$ to be the compositum of the fields of these products. The disjoint ramification gives the asserted group, and the mutual power conditions give the asserted decomposition groups and splitting at $`p`$.

## 3. Every union of pairs has zero transverse Selmer group

Take a nonempty set $`S`$ of pairs and impose the transverse conditions at their primes, with the usual Kummer condition everywhere else, including the two auxiliary primes. We prove vanishing even over $`B`$. Write $`z_i\in B^2`$ for the two transverse entries at pair $`i\in S`$. Reciprocity with the rational points requires
```math
\sum_{i\in S}z_i=0.                   \tag{4}
```
Conversely $`\sum_{i,h}z_{ih}c_{ih}`$ realizes these singular entries, since (4) kills all auxiliary entries. Every other lift differs by the two point classes. Therefore the zero unramified conditions on the support amount to
```math
(M_S z)_i+t=0\qquad (i\in S)
```
for a common $`t\in B^2`$, where $`M_S`$ is the principal block submatrix. For consecutive elements $`i,j`$ in the ordering of $`S`$, subtraction gives
```math
C^t z_i+C z_j=0 .
```
This kills the first coordinate of $`z_i`$ and the second coordinate of $`z_j`$. The two possible endpoint coordinates vanish by (4), which also treats a singleton. Hence $`z=t=0`$. The proof applies unchanged after reduction modulo any $`p^k`$ with $`1\le k\le b`$, since the point and cup coordinates are compatible under reduction.

## 4. Different local orders in a single character

Use the primitive compact complex $`C_\chi`$ of [`tame-transfer.md`](tame-transfer.md) at $`X=0`$ for $`\chi\ne1`$, with $`O=\mathbb Z_p[\zeta_{p^e}]`$ and $`S=\{i:e_i>0\}`$. Write $`D_\chi`$ here for a two-term differential over $`O`$. The residual kernel has dimension $`2|S|`$. Its basis is the local invariant vector at each of the $`2|S|`$ punctures, in the strict fiber description of (11) of that note. Indeed the strict residual group vanishes since each pair detects the two point classes. The residual cokernel has the same dimension.

For $`q=q_{ih}`$ put $`s_q=p^{e-e_i}`$. On the decomposition group at $`q`$, $`\chi-1`$ takes values in $`\pi^{s_q}O`$, with exact order $`s_q`$ on a generator of tame inertia. This uses equality of decomposition and inertia images. We have $`s_q+1\le \varphi(p^e)`$, so all coefficients modulo $`\pi^{s_q+1}`$ have characteristic $`p`$. The local invariant $`v_q\in E[p]^U`$ gives a canonical lift of the corresponding kernel vector modulo $`\pi^{s_q}`$, represented by global cochain zero and local trivialization $`v_q`$ at that puncture, zero at the others. The obstruction to one more step belongs to the common residual cokernel. It is the image of the local class
```math
w_q v_q,\qquad
        w_q=\left.(\chi-1)/\pi^{s_q}\bmod\pi\right|_{G_{\mathbb Q_q}}
```
under the strict localization connecting map, up to the common cone sign. Indeed the local coboundary of the lifted trivialization is precisely $`(\chi-1)v_q`$. This computation uses the strict complex, whose puncture stalk stays zero under reduction, as in [`tame-transfer.md`](tame-transfer.md) §6.

These obstruction classes are independent. A relation would give a global residual class, finite away from the punctures, whose indicated local classes are that linear combination. This is the exact sequence of the strict fiber. Each local class lies on the transverse line and is nonzero for a nonzero coefficient by inertia. Section 3 rules out such a relation.

Lift the indicated kernel vectors with their respective precisions to columns of the degree-one free module and complete to a basis using residual independence. The differential applied to each such column is divisible by $`\pi^{s_q}`$. Divide those image columns individually by $`\pi^{s_q}`$. Modulo $`\pi`$ their classes in the residual cokernel are exactly the independent obstructions just computed, by the connecting map for
$`0\to O/\pi\to O/\pi^{s_q+1}\to O/\pi^{s_q}\to0`$.
The other columns already span the residual image. The divided matrix is therefore invertible. This proves more precisely that the positive Smith exponents are the $`s_q`$, with multiplicities. Now use (12) of [`tame-transfer.md`](tame-transfer.md) at $`X=0`$. The ordinary multiplier there is a unit since $`a_p=-4`$ and $`\chi(p)=1`$. This proves (1).

## 5. Counting the primary group by the strict complex

Use the full set of $`2n`$ primes, including those unramified in the quotient under consideration. Specialize the strict complex of [`tame-weierstrass.md`](tame-weierstrass.md) to $`R=\mathbb Z_p[\Gamma]`$ and $`X=0`$. Call it $`C_F`$, and call its augmentation $`C_{\mathbb Q}`$. By Shapiro, over $`\mathbb Z_p`$ the former is the strict complex for $`F`$ at all places over these primes. The augmentation map is corestriction. At $`p`$ the field splits. At other unramified places Shapiro identifies the ordinary conditions, and the zero condition at every puncture is preserved. We spell out the counting to keep track of the integral point lattice.

Rationally the nontrivial character components are acyclic. Indeed their primitive determinants are nonzero by §4, and at each omitted prime $`q`$ the extra local determinant is
$`h_q=\#E(\mathbb F_q)`$ up to a unit, since the character is trivial on the decomposition group there. The augmentation component has degree-one and degree-two ranks two. Adding back the unramified local conditions does not change these ranks, since each local complex is rationally acyclic. In particular the ordinary compact degree-one group has rank two, so the point rank is two and the primary Sha is finite. Here we use the ordinary compact Kummer description, which gives degree one as an extension of the Tate module of Sha by the completed point lattice, and the cofiniteness of Selmer. There is no $`p`$-torsion over $`F`$ by full image and abelianity. The completed free point lattice over $`F`$ equals
$`P=E(\mathbb Q)\otimes\mathbb Z_p`$ by saturation. Indeed if $`pQ`$ is rational then all Galois differences of $`Q`$ are $`p`$-torsion, hence zero. The same holds modulo torsion since multiplication by $`p`$ is invertible on the torsion.

Let $`A_F`$ be the image of $`P`$ in
```math
B_F=\bigoplus_{i,h} E(\mathbb F_{q_{ih}})[p^\infty]^{
                                                         \ d/p^{m_i}}.
```
These are the unramified local degree-one groups, since all residue degrees are one. There are no local degree-zero groups for the compact Tate lattice. Each rational point reduces diagonally in the copies at each prime. Thus $`A_F\simeq A_{\mathbb Q}`$, and the strict degree-one groups over $`F,\mathbb Q`$ are the same sublattice $`P_0\subset P`$. Corestriction is multiplication by $`d`$ there.

By the local triangle, $`H^2(C_F)`$ is an extension of ordinary degree two by $`B_F/A_F`$. The ordinary degree-two group is dual to the ordinary discrete Selmer group by Poitou–Tate. Its torsion has the order of the primary Sha, and its free quotient is $`P^\vee=\operatorname{Hom}(P,\mathbb Z_p)`$. On these free quotients corestriction is dual to restriction of point lattices, an isomorphism. The same descriptions apply to $`\mathbb Q`$.

Let $`J`$ be the augmentation ideal and $`C_J`$ the kernel of the augmentation on two-term free complexes. It is rationally acyclic, so $`H^1(C_J)=0`$. The long exact sequence, with $`\ell`$ denoting $`\mathbb Z_p`$-length, gives
```math
\begin{aligned}
      \ell H^2(C_J)
        &=2m+\ell H^2(C_F)_{\rm tors}
                          -\ell H^2(C_{\mathbb Q})_{\rm tors}\\
        &=2m+v_p\#\mathrm{Ш}(E/F)[p^\infty]
                    +\sum_{i,h}(d/p^{m_i}-1)v_p(h_{q_{ih}}).          \tag{5}
 \end{aligned}
```
The first term is the index of $`dP_0`$ in $`P_0`$. The torsion difference uses $`A_F\simeq A_{\mathbb Q}`$ and base primary vanishing.

On the other hand the left hand side is the valuation of the determinant of the differential on $`J`$ in each free coordinate, computed using the same basis of $`J`$ on both sides. Over a splitting field this determinant is the product of the nontrivial character determinants. At each $`q_{ih}`$ exactly $`d/p^{m_i}-1`$ nontrivial characters omit it. Hence all the local terms in (5) cancel. For a given $`i`$, an individual character of local order $`p^j>1`$ contributes $`2/\varphi(p^j)`$ to the remaining $`p`$-valuation by (1), since $`v_p(\pi)=1/\varphi(p^e)`$. There are $`(d/p^{m_i})\varphi(p^j)`$ such characters for each $`1\le j\le m_i`$. This proves (2).

In Artin factorization the nonconstant orbit products of $`\Theta_\chi`$ are rational. Pairing inverse characters gives Gauss products supported at the ramified primes. The discriminant, torsion and component corrections are $`p`$-units, and the connected rather than full real period changes only powers of two. Minimal differentials stay minimal by good reduction at the ramified primes and unramifiedness elsewhere. Finally the regulator contributes $`2m`$ to the relative valuation by the point index calculation. This proves the stated relative analytic comparison.

## 6. The principal unit as a finite determinant

Keep the bases of [`tame-weierstrass.md`](tame-weierstrass.md) §4 and [`tame-border.md`](tame-border.md) §2, so the trivial character complex has the cone orientation with the point basis and its dual. Write $`D(\chi)`$ for the determinant of this based complex at $`X=0`$ and at the character $`\chi`$ of $`\Gamma`$, including the extra local conditions. Set
```math
\mathcal A_F=\prod_{\chi\ne1}\Theta_\chi,\qquad
   \mathcal D_F=
       \frac{\prod_{\chi\ne1}D(\chi)}
            {\prod_{i,h}h_{q_{ih}}^{\,d/p^{m_i}-1}}.
```
Both valuations equal $`2\sum_i m_i d/p^{m_i}`$. For $`F\ne\mathbb Q`$ let $`p^f`$ be the exponent of $`\Gamma`$ and $`\rho=m-f+1`$. If $`\omega(k)`$ now denotes the Teichmüller lift of the residue of a $`p`$-adic unit $`k`$, then
```math
\boxed{\quad \frac{\mathcal D_F}{\mathcal A_F}
                     \equiv\frac{c_{11}}{\omega(c_{11})}
                        \pmod {p^\rho} .\quad}                      \tag{6}
```
In particular the precision for $`F=L`$ is $`a(n-1)+1`$.

To prove this, put $`e_p=(1-\alpha^{-1})^2`$ for the ordinary unit root $`\alpha`$. The unit $`U_M(0)/e_p`$ of [`tame-weierstrass.md`](tame-weierstrass.md) projects to a unit $`u\in\mathbb Z_p[\Gamma]`$ with augmentation $`c_{11}`$. There are $`2n`$ primes, $`p`$ splits, and every omitted pair contributes two minus signs and the two local $`h_q`$ by (4) there. Thus
```math
\prod_{\chi\ne1}u(\chi)
                                         =\mathcal A_F/\mathcal D_F.
```
For any such group-ring unit with augmentation $`k`$, put $`v=u/\omega(k)`$. The group has exponent $`p^f`$, so $`v^{p^f}\in1+p\mathbb Z_p[\Gamma]`$ by Frobenius modulo $`p`$. Hence $`p^{-f}\log(v^{p^f})`$ belongs to $`p^{1-f}\mathbb Z_p[\Gamma]`$. Summing its character values gives $`d`$ times its identity coefficient, in $`p^\rho\mathbb Z_p`$. The product of the values of $`v`$ belongs to $`1+p\mathbb Z_p`$ by residual triviality and rationality over $`\mathbb Q_p`$. Its logarithm is the preceding sum. Consequently
```math
\prod_{\chi\in\widehat\Gamma}u(\chi)
                     \equiv\omega(k)^d=\omega(k)\pmod{p^\rho},
```
which proves (6).

There is a finite interpretation of the numerator in $`\mathcal D_F`$. Take the determinant of the based differential on the augmentation ideal in §5, keeping the same ordered basis of $`J`$ on both sides. This equals $`\prod_{\chi\ne1}D(\chi)`$ exactly. If $`K`$ denotes the known length in (5), reduction of this matrix modulo $`p^{K+\rho}`$ suffices in (6). Changing the free bases by a determinant ratio of augmentation one multiplies the numerator by $`1\bmod p^\rho`$, by the same unit computation. Thus one needs the determinant with its trivial-character orientation only. Replacing that determinant by the order of its cokernel loses precisely the unit information sought here.

## 7. An exact comparison target using the calibrated rank-zero twist

One can require additionally that $`793`$ be a nonsquare modulo each paired prime. Exclude 13 and 61 throughout §2. The fields used there, including the point and old-cocycle extensions, are unramified at 13 and 61. Indeed these are good primes for $`E`$ away from $`p`$ and the old Kummer conditions are unramified there. Thus $`\mathbb Q(\sqrt{793})`$ is disjoint and the extra prescription is independent.

Take $`A=E^{793}`$, with the connected period from [`tame-transfer.md`](tame-transfer.md) §3. Write
```math
r_q=a_q(A)-2,\qquad
          \Theta^A_\chi=\tau(\bar\chi)L(A,\chi,1)/\omega_A.
```
Now $`r_q\equiv-4\bmod p`$. The raw modular element for $`A`$ at the product of the paired primes, normalized by $`\omega_A`$ and projected to $`\Gamma`$, has augmentation $`128\prod_q r_q`$. This uses the integral twist sum and the calculation $`L(A,1)/\omega_A=128`$ of that section. The raw Hecke projection suffices here because every omitted prime has trivial Frobenius on the surviving character. Dividing by $`64\prod_q r_q`$ gives a group-ring unit of augmentation exactly two, whose nontrivial evaluation at $`\chi`$ is
```math
\frac{\Theta^A_\chi}{64\prod_{q\mid\operatorname{cond}\chi}
                                                             r_q}.
```
In particular all these values are units. This calibration uses neither an inferred order of Sha nor a choice of determinant basis.

Since $`c_{11}\equiv2\bmod11`$ by the witness of [`tame-border.md`](tame-border.md), applying the unit computation to this calibrated unit and (6) gives
```math
\boxed{\quad
       \frac{c_{11}}{2}\equiv
       \frac{\mathcal D_F}{\mathcal A_F}
             \prod_{\chi\ne1}
                  \frac{\Theta^A_\chi}
                       {64\prod_{q\mid\operatorname{cond}\chi}r_q}
                        \pmod{p^\rho}.\quad}                        \tag{7}
```
For instance one may fix just **two pairs** and vary $`a`$, obtaining precision $`a+1`$ for their full fields. It would suffice to prove that these finite products are one to the displayed precisions for an unbounded sequence. All analytic factors of (7) are nonzero primitive rank-zero twist values. Its remaining algebraic input is the single oriented determinant of §6, after division by known local orders. The equality of determinant ideals and the exact primary orders in (2) give no equality of that oriented determinant with the calibrated product. Thus (7) supplies a finite comparison at growing precision and leaves the exact scalar and the absolute real leading formula open.

## 8. An additive formula without an unknown determinant

There is a second comparison in which the algebraic normalization can be computed explicitly. We give it for an arbitrary nonempty set $`\Sigma`$ of $`d`$ good primes $`q\ne p`$ as in §2 with $`b=a`$, so arithmetic Frobenius is conjugate to $`U`$ on $`T_a`$. For the next two sections the mutual power conditions are unnecessary. Put
```math
B=\mathbb Z/p^a,\quad M_0=\prod_{q\in\Sigma}q,\qquad
       G_*=\prod_{q\in\Sigma}\langle g_q\rangle,\quad |g_q|=p^a.
```
Choose surjections $`w_q:(\mathbb Z/q)^\times\to B`$, so the $`q`$-th quotient map sends $`u`$ to $`g_q^{w_q(u)}`$. Use also $`w_q`$ for the corresponding Galois character, with $`w_q(\mathrm{Frob}_l)=w_q(l)`$ at $`l\ne q`$ for arithmetic Frobenius.

At $`q`$ choose $`t_q\in T_a`$ generating the unramified quotient and put $`e_q=(\Phi_q-1)t_q`$ for $`\Phi_q`$ arithmetic Frobenius. Write $`u_q`$ for the unramified class with Frobenius value $`t_q`$, and put
```math
\lambda_q=\operatorname{inv}_q
                                (u_q\cup w_q e_q)\in B^\times ,
                   \qquad z_q=\lambda_q^{-1}w_q e_q .                \tag{8}
```
Here and below the Weil pairing is used with the invariant in $`B`$ as in §2. Each $`\lambda_q`$ is a unit since $`w_q e_q`$ generates the transverse line. One may choose the generator $`w_q`$ so that $`\lambda_q=1`$.

Write $`A\in B^{d\times2}`$ for the point matrix in the unramified coordinates $`u_q`$. This letter denotes a matrix in §§8–10. Choose two auxiliary detectors outside $`\Sigma`$ as in §2, using the point classes only. The $`\alpha`$-th global class $`c_\alpha`$ now has normalized transverse coordinate $`1`$ at prime $`\alpha`$ of $`\Sigma`$, transverse coordinates $`-A_{\alpha h}`$ at the two detectors, Kummer elsewhere and zero unramified coordinates at both detectors. Use dual transverse coordinates at the detectors as in §2. The same argument gives these classes, and their unramified entries on $`\Sigma`$ form a skew matrix $`M`$ with $`M_{q\alpha}`$ read from $`c_\alpha`$.

In this notation our formula is
```math
\begin{aligned}
     &\sum_{\substack{\chi\in\widehat G_*\\
                              \chi(g_q)\ne1\ \forall q}}
                 \frac{\Theta_\chi}{\prod_q(\chi(g_q)-1)}
           \ \equiv\
       \sum_{u\bmod M_0}^{*}
                 \frac{\Re F_E(u/M_0)}{\omega_E}\prod_q w_q(u)\\
     &\hspace{25mm}\equiv\
       c_{11}\left(\prod_q\lambda_q\right)
                  \det\begin{pmatrix}0&A^t\\ A&M\end{pmatrix}
                                            \pmod {p^a}.             \tag{9}
 \end{aligned}
```
Here $`F_E`$ is the modular primitive of [`tame-transfer.md`](tame-transfer.md). The first sum is a rational number integral at $`p`$, even if some individual quotients have denominators. Every character in that sum has primitive conductor $`M_0`$. No hypothesis of full point detection on $`\Sigma`$ is needed. For $`d`$ odd the determinant is zero since negating its first two rows makes it skew. At two detectors the determinant is the square of the point determinant.

## 9. Computing the squarefree coefficient

Put $`X_q=[g_q]-1`$. Work in
```math
B[G_*]/(X_q^2:q\in\Sigma)
                       =B[X_q:q\in\Sigma]/(X_q^2:q\in\Sigma).
```
Use the based complex of [`tame-weierstrass.md`](tame-weierstrass.md), projected to this quotient at cyclotomic $`X=0`$. At the augmentation its differential is the cone of the ordinary two-point complex with zero differential and the local maps $`\Phi_q-1`$. On both sides order the first two coordinates by the point and dual point bases. For each prime choose $`(e_q,t_q)`$ in both local terms, lifting to the full lattice if needed. The use of the same changes of bases on both sides leaves the determinant unchanged. In block order $`(P,e,t)`$ on the source and $`(P^\vee,e,t)`$ on the target the constant matrix is
```math
\begin{pmatrix}
                             0&0&0\\
                             *&0&-I_d\\
                             A&0&0
                          \end{pmatrix}.                            \tag{10}
```
In particular the $`d`$ columns of the middle block vanish at the augmentation. Thus only their linear terms can contribute to the determinant in the squarefree quotient. Their linear terms may be taken modulo the constant image, since the other columns of (10) already occur in the determinant.

The linear term of the column $`e_q`$, in that cokernel, is the local connecting class of $`X_q w_q e_q`$ up to a common sign. Indeed at the augmentation this kernel vector is represented by the zero global cochain and the local trivialization $`e_q`$ at $`q`$. Lifting to first order gives its local coboundary. For a different variable $`X_l`$, the scalar $`w_l`$ is unramified at $`q`$ and its product with $`e_q=(\Phi_q-1)t_q`$ is a local coboundary. These derivative computations agree with the lifted cone matrix by naturality of the connecting map. No assumption that the whole kernel is generated by the local $`e_q`$ is used.

Here is the determinant of the resulting columns. To record the global relations, relax the strict condition at $`\Sigma`$ and the finite condition at the auxiliary detectors to full local conditions. The local-to-global connecting map into strict degree two takes as input full local degree one on $`\Sigma`$ and degree one modulo the finite condition at the detectors. This is the long exact sequence of the fiber comparing the two complexes. Its projection to ordinary degree two is the sum of the point pairings by Poitou–Tate, up to a common sign. On unramified coordinates at $`\Sigma`$ it is the lower block of (10) modulo the point image, up to the fixed connecting sign. In detail the target cokernel of (10) is
```math
B^2\oplus B^d/A B^2,
```
the lower summand being the local unramified quotient. A local unramified cocycle with coordinate $`u_q`$ maps to the corresponding coordinate vector in that quotient, by the strict cone.

After removing the factor $`X_q\lambda_q`$ in each middle column, the upper block is therefore $`\pm A^t`$. For the lower block, the exact sequence kills the full tuple of each global $`c_\alpha`$. Hence the column from $`z_\alpha`$ equals the negative of the column from its unramified entries $`M_{\cdot\alpha}`$, plus the two auxiliary columns multiplied by $`A_{\alpha h}`$. This gives a lower block
```math
\pm M + H A^t + A K
```
for some matrices $`H,K`$, where $`A K`$ allows for choices of representatives. The two errors are removed by row and column additions using $`\pm A^t`$ and $`A`$. In particular there is no division by a point minor.

Expanding on the last column block of (10) leaves the bordered determinant in (9). Moving the $`e`$-rows past the $`t`$-rows contributes $`(-1)^{d^2}`$, cancelled by $`\det(-I_d)`$. The upper sign on $`A^t`$ is immaterial because it affects two rows. Changing $`M`$ to $`-M`$ changes the remaining determinant by $`(-1)^{d-2}`$ when $`d\ge2`$, since each term uses $`d-2`$ entries there. In odd dimension both versions vanish, including $`d=1`$. This checks the signs for either uniform connecting convention.

On the analytic side, the correction terms in (3) of [`tame-weierstrass.md`](tame-weierstrass.md) vanish here. Each contains at least one local sum $`\sum_{j=0}^{p^a-1}(1+X_q)^j`$, zero since both the constant and linear coefficients are divisible by $`p^a`$. The ordinary multiplier has constant $`e_p`$, a unit. By (6)–(7) there and [`tame-border.md`](tame-border.md) (8), we obtain the identity in the squarefree quotient
```math
\theta_{M_0}=(-1)^d c_{11}
           \left(\prod_q\lambda_q X_q\right)
                   \det\begin{pmatrix}0&A^t\\ A&M\end{pmatrix}.       \tag{11}
```
Here $`\theta_{M_0}`$ is the raw element with inverse group labels. The coefficient of $`\prod X_q`$ in this element is exactly $`(-1)^d`$ times the middle sum of (9). This proves its second congruence.

For the first congruence use the linear functional on $`\mathbb Z_p[\langle g\rangle]`$, with $`g`$ of order $`p^a`$,
```math
f\longmapsto
              \sum_{\substack{\zeta^{p^a}=1\\\zeta\ne1}}
                                  \frac{f(\zeta)}{\zeta-1}.
```
It is integral. On $`1`$ it is $`-(p^a-1)/2`$ by inverse pairing and on $`g-1`$ it is $`p^a-1`$. On $`(g-1)^2 f`$ it takes values divisible by $`p^a`$, since the sum is the full character sum of $`(g-1)f`$. This proves both integrality and factorization modulo $`p^a`$ through the squarefree quotient. Take its tensor product over the $`d`$ coordinates. Evaluation of $`\theta_{M_0}`$ at every full-support character is $`\Theta_\chi`$, and the functional takes $`\prod X_q`$ to $`(-1)^d\bmod p^a`$. This proves (9).

## 10. Two versions for the paired primes

For the primes of §2 take $`b=a`$. In (9), $`A`$ is the vertical stack of $`n`$ identity matrices and $`M`$ is (3). The bordered determinant is exactly one over $`B`$. To see this, use the first coordinate pair as a section of $`A^t`$ and the successive pair differences as a basis of its kernel. The change of basis is unimodular of determinant one. Apply it to the lower rows and columns by congruence. Expanding on the section leaves the determinant on the differences, with sign $`(-1)^2`$. This matrix has diagonal blocks $`C^t-C`$, upper adjacent blocks $`C`$, lower adjacent blocks $`-C^t`$ and zero elsewhere. Each diagonal block has determinant one, and
$`C^t(C^t-C)^{-1} C=0`$.
Successive elimination gives determinant one, including the empty case. This proves in particular that the primitive trace of (9), after dividing by $`\prod_q\lambda_q`$, recovers $`c_{11}\bmod p^a`$ using $`2n`$ independent coordinates.

There is also a version on the original $`n`$-coordinate field $`L`$. Use generators $`g_i`$ there and take the $`w_{ih}`$ of (8) from the maps of the individual primes to this generator, so that $`g_{ih}\mapsto g_i`$. Then
```math
\boxed{\quad
       \sum_{\substack{\chi\in\widehat G\\
                               \chi(g_i)\ne1\ \forall i}}
                  \frac{\Theta_\chi}{\prod_i(\chi(g_i)-1)^2}
             \equiv(-1)^n c_{11}\prod_{i,h}\lambda_{ih}
                                            \pmod{p^a}.\quad}        \tag{12}
```
To prove this, first in the independent group ring over $`B`$ project the raw $`\theta_{M_0}`$ off any prime $`q`$. The projection vanishes because the Hecke factor is $`a_q-2=0`$ in $`B`$, using mutual power conditions. Hence $`\theta_{M_0}`$ belongs to the product of all the individual augmentation ideals. Indeed the group ring is a tensor product and each factor splits as constants plus its augmentation ideal over $`B`$. Thus after identifying the two coordinates per pair the raw element belongs to $`\prod_i(g_i-1)^2`$ times the ring, and the constant of the multiplier is $`c_{11}\prod_{i,h}\lambda_{ih}`$ by (11). This assertion uses the original squarefree coefficient before identifying any variables.

Now use the functional with denominator $`(\zeta-1)^2`$ in each coordinate. Again it is integral. With $`D=p^a`$, its values on $`1,g-1,(g-1)^2`$ are
```math
(D-1)(5-D)/12,\qquad -(D-1)/2,\qquad D-1,
```
respectively. For the first identity take the two logarithmic derivatives of $`(z^D-1)/(z-1)`$ at $`z=1`$. The denominator 12 is a unit at 11. The functional kills $`(g-1)^3`$ times the group ring modulo $`p^a`$, by the full character sum as above. Taking the tensor product gives (12). Every summand here is itself a unit by (1).

Formulas (9) and (12) eliminate the based determinant of (7) at precision $`a`$. In particular choosing just one pair at each depth and normalizing $`\lambda_{11}=\lambda_{12}=1`$ reduces $`c_{11}=2`$ to the assertion that the traces in (12) are $`-2\bmod 11^a`$ at unbounded depths. This is an explicit analytic target. None of the valuation calculations proves those exact congruences.

## 11. Independent evaluation at two detectors by the finite Tate pairing

Let $`N=p^a`$, $`h_q=\#E(\mathbb F_q)`$. For $`Z\in E(\mathbb F_q)[N]`$ denote by $`[Z,P]_q\in\mathbb F_q^\times/\mathbb F_q^{\times N}`$ the finite Tate pairing in the convention with $`Z`$ in the first position. Consider the two-by-two matrix
```math
G_{ij,q}=w_q\left(\left[(h_q/N)P_j,P_i\right]_q\right).
```
It equals $`\lambda_q A_{qi} A_{qj}`$ entrywise up to one uniform sign depending on the pairing conventions. Thus at $`d=2`$, with primes $`q,r`$, the factor multiplying $`c_{11}`$ in (9) equals
```math
G_{11,q}G_{22,r}+G_{22,q}G_{11,r}
                               -2G_{12,q}G_{12,r}.                 \tag{13}
```
The sign cancels in this formula.

Indeed take $`N\widetilde P_j=P_j`$ over the algebraic closure of the residue field and write $`t_j=(\Phi_q-1)\widetilde P_j`$. The characteristic equation of $`\Phi_q`$ gives
```math
(\Phi_q-1)t_j=(a_q-2)t_j-h_q\widetilde P_j
                       =-(h_q/N)P_j=A_{qj}e_q ,
```
since $`a_q\equiv2\bmod N`$. The unramified class $`u_q`$ scaled by $`A_{qi}`$ has Frobenius value $`t_i`$ modulo $`(\Phi_q-1)T_a`$, and that ambiguity pairs trivially with $`e_q`$.

For the finite Tate pairing, raising its representative to $`(q-1)/N`$ gives the Weil pairing of $`Z`$ with $`t_i`$, up to inversion. One verification uses a function $`f`$ of divisor $`N((Z)-(O))`$ and a function $`g`$ with $`g^N`$ equal to $`f\circ[N]`$ up to a constant. The latter exists over the residue field since the pullback of the divisor class of $`(Z)-(O)`$ is zero. Evaluate $`f`$ on the difference of $`P_i+R`$ and $`R`$ avoiding the divisor. A root of the resulting quotient is the quotient of the corresponding $`g`$-values on $`\widetilde P_i+\widetilde R,\widetilde R`$. Its Frobenius ratio is the translation character of $`g`$ at $`t_i`$, the Weil pairing with $`Z`$.

Finally, if the value of a Weil pairing of an unramified Frobenius value with an invariant vector is $`z^{(q-1)/N}`$, cupping the unramified class with the vector times $`w_q`$ has invariant $`\pm w_q(z)`$. To see this, identify the scalar unramified cocycle with the unit Kummer class of a lift of $`z`$. Its Frobenius ratio is $`z^{(q-1)/N}`$. Local reciprocity pairs that unit with the character $`w_q`$ through its reduction, with a common sign from the cup order and the reciprocity convention. Together these identities give (13).

For the two primes in the last pair of [`tame-border.py`](../checks/tame-border.py), take $`w_q`$ sending 6 and 10 respectively to $`1`$. The finite calculation gives matrices
```math
\begin{pmatrix}5&8\\8&4\end{pmatrix},\qquad
           \begin{pmatrix}7&2\\2&10\end{pmatrix}\pmod{11}.
```
Each prime has $`v_{11}(h_q)=1`$, so the Frobenius is nonidentity unipotent modulo 11. Formula (13) is $`2`$, giving $`4`$ with $`c_{11}\equiv2`$, in agreement with that mixed coefficient. The program [`tame-blocks.py`](../checks/tame-blocks.py) uses cypari2 and evaluates only the finite Tate side.
