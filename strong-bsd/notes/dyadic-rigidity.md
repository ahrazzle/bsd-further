# A simultaneous derivative criterion for the relative index

Use the curve $`E:y^2+y=x^3+x^2-2x`$ of conductor $`N=389`$, $`K=\mathbb Q(i)`$, and the dyadic ring class fields $`H_a`$ of [`dyadic-tower.md`](dyadic-tower.md). Write $`D_a=2^{a-1}`$ and $`\Gamma_a=\langle\sigma_a\rangle=\operatorname{Gal}(H_a/K)`$. At each step $`a\ge3`$, [`dyadic-reflection.md`](dyadic-reflection.md) gives $`s_a\mid J_a`$ and the relative correction $`(J_a/s_a)^2`$. We give a criterion for equality that works for all residue degrees. It uses the arithmetic argument of the appendix of that note.

One can test the complete $`\ell`$-part **at every layer** by a single finite problem for each $`\ell`$. For a prescribed finite list of candidate primes one can even use the same auxiliary conductor and the same reduction prime. The criterion does not supply the required nonvanishing for every $`\ell`$.

## 1. Statement of the finite test

Take $`A\ge6`$ and a finite set $`\mathcal P`$ of primes $`\ell>47,\ \ell\equiv\pm1\bmod16`$. This includes all possible divisors of the indices by [`dyadic-fricke.md`](dyadic-fricke.md) and the small-layer calculations of [`dyadic-quartic.md`](dyadic-quartic.md), [`dyadic-octic.md`](dyadic-octic.md) and [`dyadic-sixteen.md`](dyadic-sixteen.md) with [`dyadic-saturation.md`](dyadic-saturation.md). In particular $`\ell\ne389`$. Let $`n_\ell\ge1`$ and $`b_\ell=\ell^{n_\ell}`$. Call a prime $`r`$ admissible if it lies outside $`2N\prod_{\ell\in\mathcal P}\ell`$ and one can choose its rational Frobenius to act as complex conjugation $`c`$ on
```math
H_A\big(E[b_\ell]:\ell\in\mathcal P\big).
```
In particular $`r`$ is inert in $`K`$ and $`a_r\equiv r+1\equiv0\bmod b_\ell`$ for every $`\ell`$.

Let $`L`$ run over squarefree products of admissible primes, including $`1`$. For $`a\ge2`$ put $`H_a(L)`$ equal to the ring class field of conductor $`2^a L`$. Write $`\sigma_{a,L}`$ for the compatible inverse level ideal class and $`\gamma_r`$ for a generator of the added factor of order $`r+1`$, chosen compatibly in $`a`$. As in the reflection appendix set
```math
\begin{split}
       Y_{a,L}&=\phi(2^a L\tau),\qquad \tau=(115+i)/389,\\
       B_{a,L}&=\left(\prod_{r\mid L}\sum_{j=0}^{r}j\gamma_r^j\right)
                                       (1-\sigma_{a,L})Y_{a,L},\\
       C_L&=B_{A,L}+2B_{A-1,L}.
 \end{split}                                                       \tag{1}
```
Take a rational prime $`q\nmid 2NL\prod_\ell\ell`$ split completely in $`H_A(L)(E[b_\ell]:\ell\in\mathcal P)`$, and choose a prime above it. For each $`\ell`$ choose any homomorphism
$`\lambda_\ell:E(\mathbb F_q)\to\mathbb Z/b_\ell`$ and form
```math
P_\ell(X)=\sum_{j=0}^{D_A-1}
        \lambda_\ell\big(\operatorname{red}_q(\sigma_{A,L}^j C_L)\big)X^j .
                                                                    \tag{2}
```

**Criterion.** The equalities
```math
v_\ell(J_a)=v_\ell(s_a)
          \qquad(3\le a\le A,\ \ell\in\mathcal P)
```
hold if and only if there exist $`L,q,\lambda_\ell`$ as above with
```math
\gcd\left(P_\ell(X)\bmod\ell,\frac{X^{D_A}-1}{X^2-1}\right)=1
                       \quad\text{for every }\ell\in\mathcal P.     \tag{3}
```
For this test one can take every $`n_\ell=1`$. Any successful reduction gives a proof of the displayed equalities without computing the Selmer groups. Failure at an arbitrarily chosen $`L`$ or $`q`$ alone has no converse implication.

For $`b_\ell>\max_{3\le a\le A} J_a`$ there is the more precise formula, with a simultaneous minimum at all indicated primes and levels,
```math
\min_{L,q,\lambda_\ell}
      \operatorname{length}_{\mathbb Z_\ell}
         \frac{(\mathbb Z/b_\ell)[X]}{(\Phi_{D_a}(X),P_\ell(X))}
                   = 2v_\ell(J_a/s_a).
                                                                    \tag{4}
```
Here $`\Phi_{D_a}(X)=X^{D_a/2}+1`$. The minimum can be realized with $`\omega(L)`$ equal to the largest number of nonzero Cassels pairs on any of the primitive local factors involved. Section 7 gives finite bounds and explains how to choose a conductor for an exact test even without knowing the $`s_a`$.

## 2. Simultaneous evaluation

We record the disjointness needed for choosing primes. Let $`M=H_A`$ or $`H_A(L)`$. It is Galois over $`\mathbb Q`$, abelian over $`K`$, and unramified at $`389`$. Put $`V_\ell=E[b_\ell]`$ and $`M'=M(V_\ell:\ell\in\mathcal P)`$. The image over $`M`$ contains the product
```math
\prod_{\ell\in\mathcal P}\mathrm{SL}_2(\mathbb Z/b_\ell).
                                                                    \tag{5}
```
Indeed at 389 the reduction is split multiplicative of type $`I_1`$ by the base inputs of [`dyadic-tower.md`](dyadic-tower.md). On the prime-to-389 torsion, roots of unity are unramified locally and the Tate parameter has valuation one. Thus tame inertia gives all upper unipotents independently for the different $`\ell`$, by its cyclic quotients of the indicated coprime orders. These elements fix $`M`$. For each $`\ell`$, conjugate the subgroup supported at that prime by a rational Galois element moving its fixed residual line. Such an element exists since $`E`$ has no rational prime-degree isogeny. The new subgroup still fixes $`M`$ by normality. In the basis of the two transverse fixed lines over $`\mathbb Z/b_\ell`$ they give both elementary unipotent groups, proving (5). The same argument over $`K`$ implies $`E(M)[\ell]=0`$. No assertion about disjoint determinant characters is needed.

Suppose $`\mathcal T_\ell\subset H^1(M,V_\ell)`$ are finite submodules stable under $`\operatorname{Gal}(M/\mathbb Q)`$. Restriction to $`M'`$ embeds them in $`\operatorname{Hom}(G_{M'},V_\ell)`$. Indeed the inflation kernel vanishes by the central simultaneous scalar $`-1`$ of (5), acting as $`-1`$ on coefficients. The joint evaluation image of $`G_{M'}`$ is
```math
\prod_{\ell\in\mathcal P}
          \operatorname{Hom}_{\mathbb Z/b_\ell}(\mathcal T_\ell,V_\ell).
                                                                    \tag{6}
```
For one $`\ell`$, conjugation makes the image stable under the coefficient matrices of (5). Their span contains the matrix units by the elementary matrices and their products. Hence the image is two copies of one subgroup of the scalar dual. Its annihilator is zero by the injectivity just proved, so this subgroup is the full dual by finite character duality. The joint image surjects onto each such group and is a subgroup of their product. The orders are powers of distinct primes, so it is the whole product. This proves (6), including when the Kummer modules have several elementary divisors.

By stability, the simultaneous kernels cut out a finite Galois extension over $`\mathbb Q`$. For $`M=H_A`$, any collection of $`c`$-equivariant evaluation maps is realized at a further admissible $`r`$, at arithmetic Frobenius over $`H_A`$. Realize half the prescribed maps by $`h\in G_{M'}`$, and choose rational Frobenius $`ch`$ by Chebotarev, making a compatible choice of prime. Its square evaluates to the required maps. For $`M=H_A(L)`$, arbitrary maps without the $`c`$-condition can instead be realized at a rational prime $`q`$ split in $`M'`$, by choosing Frobenius already in $`G_{M'}`$. Either selection avoids any finite list. The assertion about a split prime refers to splitting in $`M'`$, with the desired action in the further extension cut out by the evaluations.

We explain carefully the choice of several localizations at once. For $`3\le a\le A`$, a primitive trace factor at $`\ell`$ means one Frobenius orbit of unordered pairs $`\{\chi,\chi^{-1}\}`$ of order $`D_a`$. Use the notation of the reflection appendix,
```math
e_0\in\mathbb Z_\ell[\Gamma_a],\quad
 O=\mathbb Z_\ell[\chi(\sigma_a)+\chi(\sigma_a)^{-1}],\quad
 k=O/\ell O,\qquad \delta=e_0(\sigma_a-\sigma_a^{-1}).
```
Here $`e_0`$ selects the factor, $`O`$ is unramified and the projected group ring is $`O\oplus\delta O`$, with $`\delta^2\in O^\times`$ and $`c\delta c=-\delta`$. The two characters can be in different Frobenius orbits or in the same orbit.

For a finite $`O`$-submodule $`T`$ of the $`e_0`$-part of the cohomology over $`H_a`$ fixed by $`c`$, the module $`T+\delta T`$ is stable and the sum is direct. Restricting to $`H_A`$ is injective by the prime-to-$`\ell`$ degree. The images of such modules at different primitive factors, including different $`a`$, form a direct sum by the disjoint character idempotents of $`\Gamma_A`$. Residual coefficients embed in precision $`n_\ell`$ by the absence of global $`\ell`$-torsion. On each summand the two trace coordinates of the reflection appendix allow any prescribed $`O`$-linear localization of $`T`$ into $`(O/b_\ell O)^2`$. Explicitly, take the traces of the prescribed coordinates on $`T`$ and $`\delta T`$ into generators of $`V_\ell^+`$ and $`V_\ell^-`$, respectively. The trace form is perfect and the resulting evaluation is $`c`$-equivariant. On residual subspaces the values are in $`V_\ell[\ell]`$. Formula (6) now realizes all these prescriptions simultaneously. The residue degree over $`\mathbb Q`$ of the chosen place is two at every $`H_a`$, so the same squared Frobenius works for all the restrictions.

## 3. The residual graph

Fix a single factor as in §2. We use the Selmer groups $`S_n(L)`$ of the reflection appendix over $`R=O/\ell^nO`$, projected to $`e_0`$ and fixed by $`c`$. At the primes of $`L`$ use the transverse conditions, and use Kummer elsewhere. Here $`n=n_\ell`$, and the graph of conductors may use the simultaneous admissibility restrictions of §1 throughout. Put $`V(L)=S_1(L)`$. At any auxiliary prime the two complementary local conditions are free of rank two over $`R`$, paired perfectly with one another by a symmetric local form on their sum. At residual precision they are complementary isotropic planes over $`k`$. These are the finite and transverse conditions $`F_r,T_r`$ of the appendix.

For an edge between $`L`$ and $`Lr`$, use the globally relaxed Selmer group at $`r`$, with the other conditions unchanged. Its localization image $`W\subset F_r\oplus T_r`$ is its own annihilator by Poitou–Tate, with the self-adjoint projection and trace pairing of the appendix. Its intersections with the two planes give the two Selmer images, and the localization kernel is the same on both sides.

At residual precision, if the image on one side has dimension $`f`$, that on the other side has dimension
```math
0\ \ (f=2),\qquad 1\ \ (f=1),\qquad 0\text{ or }2\ \ (f=0).
                                                                    \tag{7}
```
Indeed $`W`$ projects onto the annihilator of its intersection with the first plane. Modulo that intersection the remaining graph into the dual of the annihilator is alternating. In dimension one it vanishes, and in dimension two it has rank zero or two. This proves (7) symmetrically for both directions.

Call a vertex a core when $`\dim_k V(L)=1`$. The Kummer sequence and Cassels pairs at $`L=1`$ give dimension $`1+2r_0`$, where $`r_0`$ is the number of nonzero pairs. Equation (7) shows that all dimensions are odd, and adjacent dimensions differ by at most two. At a new admissible prime we may impose localization of rank two whenever the dimension is greater than one, or rank one on a core, by §2. The dimension then drops by two or stays one, respectively.

**Connectivity.** All cores are connected by paths through cores on which every edge has nonzero residual localization at both ends.

First connect two cores by an unrestricted finite path of squarefree conductors. If the maximum dimension on it exceeds one, take a vertex $`L`$ of maximum dimension with neighbors $`L_-,L_+`$. Choose a fresh admissible prime $`r`$ with maximal possible localization rank on all three spaces. To see that this simultaneous choice is possible even for overlapping spaces, take the sum of the three as $`T`$ in §2. A random linear map to $`k^2`$ has probability at most $`2/|k|`$ of failing maximal rank on a prescribed nonzero subspace. This follows by testing one vector in dimension one, or two independent vectors otherwise. The union bound suffices since $`\ell>47`$. Replace $`L`$ by
```math
L_-r,\quad Lr,\quad L_+r .
```
All three new dimensions are strictly below the former maximum. The new edges are indeed single-prime changes since $`r`$ is fresh. Repeating first decreases the number of maxima and then the maximum, eventually leaving only cores.

Now suppose adjacent cores at $`L,Lp`$ have zero localization at the changed prime $`p`$. Their common residual line $`U`$ is the group strict at $`p`$, and the relaxed group $`W'`$ at $`p`$ has dimension three since its local image has dimension two. Choose a fresh $`r`$ with localization injective on $`U`$ and surjective on $`W'`$, by §2. Then $`Lr,Lpr`$ are cores. A class strict at $`p`$ and transverse at $`r`$ pairs to zero at $`r`$ with the entire finite image of $`W'`$ by global reciprocity, since all other contributions vanish. Thus its localization at $`r`$ vanishes. It lies in $`U`$, hence is zero. This proves that the edge between $`Lr,Lpr`$ has nonzero localization at $`p`$, giving a detour of three nonzero edges. This proves connectivity.

## 4. Depth of a derivative

The point $`B_{a,L}`$ has invariant class modulo $`\ell^n`$ under the kernel of $`H_a(L)/H_a`$. As in the appendix its descended Kummer class $`z_L`$, after multiplication by $`e_0`$ and by $`1`$ or $`\delta`$ according as $`\omega(L)`$ is even or odd, gives
$`\kappa_{n,L}\in S_n(L)`$. Along an edge the two localizations correspond by an isomorphism by (10) of that appendix. For $`n=1`$ the entire construction uses only the residual admissibility requirements.

Define $`\nu_n(L)`$ by
```math
\operatorname{ord}(\kappa_{n,L})=\ell^{n-\nu_n(L)} .
```
This is also the truncated valuation of $`e_0 B_{a,L}`$ in the ambient point lattice modulo $`\ell^n`$. Indeed multiplication by $`\delta`$ is invertible, restriction to $`H_a(L)`$ is injective by absence of $`\ell`$-torsion, and Kummer is injective on the quotient of points. For the projector one uses the $`\Gamma_a`$-action on invariant classes, with any lifts to the larger field. Since $`E(H_a(L))`$ has no $`\ell`$-torsion by §2, order in this quotient gives precisely the valuation truncated at $`n`$.

At each vertex $`S_n(L)[\ell]`$ identifies with $`V(L)`$ compatibly with localization at auxiliary primes. These are the smaller-precision identifications in the appendix, using the Kummer conditions away from $`L`$, absence of global torsion and the two local character coordinates. Therefore an edge with nonzero residual localization on both core lines has injective localization on both entire finite Selmer modules. Indeed any nonzero kernel would have nonzero elements killed by $`\ell`$. The local isomorphism for the derivatives shows that $`\nu_n`$ is unchanged along such an edge. By connectivity it is constant on all cores.

At a noncore with $`\kappa_{n,L}\ne0`$, choose a new prime $`r`$ with residual localization of rank two and nonzero on the order-$`\ell`$ multiple of $`\kappa_{n,L}`$. By (7) the new dimension drops by two and the new residual localization at $`r`$ is zero. The order of the old localization equals the full order of the old derivative. This is also the order of the new localization, so the new derivative must have **strictly larger** order. Otherwise its order-$`\ell`$ multiple would have nonzero localization, a contradiction. Thus the minimum valuation occurs on the cores, and away from them every step of such a descent from a nonzero derivative saves at least one in valuation.

Write $`t`$ for the exponent of $`e_0(1-\sigma_a)Y_a`$ in the free plus point line over $`O`$, and $`d_i,d_i`$ for the nonzero paired exponents of the finite plus part of Sha on this factor. Define the defect
```math
d=t-\sum_i d_i\ \ge0 .
```
We claim the exact formula
```math
\boxed{\quad
   \nu_n(L)=\min(n,d)\quad\text{on cores},\qquad
   \nu_n(L)\ge
      \min\left(n,d+\frac{\dim_k V(L)-1}{2}\right)
                                   \quad\text{on every vertex}.\quad} \tag{8}
```
For $`n>2\max(t,1)`$, apply the pair removal of the reflection appendix to $`S_n(1)`$. At a new prime it sends the free generator to $`(1,0)`$, a generator of a longest pair of length $`d'`$ to $`(0,\ell^{n-d'})`$ and the other torsion generators to zero. Section 2 allows these prescriptions with the current admissibility conditions. The Poitou–Tate graph calculation of the appendix removes one pair, and the free coefficient of the new derivative has valuation lower by $`d'`$. Iteration ends at a core with free coefficient of valuation $`d`$. For arbitrary $`n`$, carry out this auxiliary construction at a higher precision, retaining all the other admissibility restrictions. Those higher-precision primes are also allowed at precision $`n`$, the residual core condition is unchanged, and reduction of the point gives valuation $`\min(n,d)`$. Connectivity at precision $`n`$ and the preceding strict drops prove (8).

In particular $`d=0`$ exactly when **some** residual auxiliary derivative on this factor is nonzero. In that case precisely the cores have nonzero residual derivative. The least number of auxiliary primes giving nonvanishing is $`r_0`$, by (7) and the descent with rank-two localizations.

## 5. A common conductor and a single point

At a given $`L`$, use §2 to prescribe, on every factor and at every prime in $`\mathcal P`$, a localization of rank two on noncores and rank one on cores. The modules at different factors are independent in the sense of §2. Iterating with fresh primes gives one simultaneous core, with $`\omega(L)=\max r_0`$, by (7). This remains true for the chosen higher precisions. The construction of this $`L`$ requires only residual Selmer spaces and their localizations.

To pass to the single point of (1), the ring class unit description identifies
$`\operatorname{Gal}(H_a(L)/H_a)`$ with the product of the cyclic groups of orders $`r+1`$ for $`r\mid L`$. Its generators can be chosen from the local factors at the individual $`r`$, so they restrict compatibly in $`a`$. The kernel of $`H_A(L)/H_a(L)`$ maps isomorphically onto the kernel of $`H_A/H_a`$, by the same description. These facts use that the units of $`\mathcal O_a`$ are already $`\{\pm1\}`$. At each $`j\ge3`$, the two descending neighbors at two are conjugate over $`H_{j-1}(L)`$, and the ascending neighbor is at $`j-2`$, with the level line of the same orientation. Indeed their Tate lattices at two are those of [`dyadic-tower.md`](dyadic-tower.md) §1 after multiplication of the imaginary generator by the odd unit $`L`$, and all odd parts are unchanged. The eigenvalue $`a_2=-2`$ gives
```math
\operatorname{Tr}_{H_j(L)/H_{j-1}(L)} B_{j,L}
                       =-2 B_{j-1,L}- B_{j-2,L}\quad(j\ge4).       \tag{9}
```
The operators of (1) commute with this trace and restrict to the corresponding lower ones.

For $`a\ge3`$ project the trace from $`A`$ to $`a`$ to a primitive factor of order $`D_a`$ in the invariant point quotient. A term at $`a-1`$ is killed by the projector. Thus for $`B_{A,L}`$ the multiplier of $`e_0 B_{a,L}`$ is $`u_{A-a}`$ with
```math
u_0=1,\quad u_1=-2,\qquad
               u_j=-2u_{j-1}-2u_{j-2}\quad(j\ge2).
```
The second coefficient $`-2`$ arises because the term two levels below in (9) is already defined one step lower when applying the next trace. For $`C_L`$ the multiplier at $`j=A-a\ge1`$ is $`u_j+4u_{j-1}`$, since the first trace doubles $`2B_{A-1,L}`$. At $`j=0`$ the added point is killed by the primitive projector. Explicitly,
```math
\begin{array}{c|rrrr}
                         j & 0 & 1 & 2 & 3\\\hline
                       u_j & 1 & -2 & 2 & 0\\
       \text{multiplier for }C_L & 1 & 2 & -6 & 8
 \end{array}
```
and each row is multiplied by $`-4`$ after four steps by the recurrence. Every multiplier for $`C_L`$ is a unit at the indicated primes. In particular the next-to-top layer survives, and so do the layers killed by tracing $`B_{A,L}`$ alone.

On the projected component the unnormalized trace to $`H_a(L)`$, followed by inclusion back into the top field, acts as the degree $`2^{A-a}`$. Inclusion preserves the order of point classes by this same prime-to-$`\ell`$ trace. Therefore the component of $`C_L`$ at each primitive factor has exactly the order $`\ell^{n_\ell-\nu_{n_\ell}(L)}`$ from §4.

## 6. Simultaneous reduction

Fix $`\ell`$, put $`R_0=\mathbb Z/b_\ell`$, and take the $`R_0[\Gamma_A]`$-module generated by $`C_L`$ in $`E(H_A(L))/b_\ell`$. This action makes sense by auxiliary invariance. It is Galois stable, since $`cC_L=(-1)^{\omega(L)}C_L`$ in this quotient by inversion of the derivative operators, as in the reflection appendix.

For a primitive trace factor at $`a`$, let $`f=[k:\mathbb F_\ell]`$. Its full character algebra consists either of two unramified factors of residue degree $`f`$ or one of degree $`2f`$. In the first case the two orders of the projected point coincide since $`c`$ exchanges the factors. In either case the order on each full character factor is $`\ell^{n_\ell-\nu_{n_\ell}(L)}`$. In particular all values of (2) at the corresponding roots are multiples of $`\ell^{\nu_{n_\ell}(L)}`$, by Fourier projection. This holds for any reduction and homomorphism as in §1.

These orders can be detected exactly and simultaneously. On each full factor let $`R'`$ be the corresponding unramified coefficient ring modulo $`b_\ell`$, $`z'`$ the projection of $`C_L`$, and $`\nu=\nu_{n_\ell}(L)`$. The rule
```math
u z'\ \longmapsto\
                 \ell^\nu \operatorname{Tr}_{R'/R_0}(u)
```
defines a linear functional on its cyclic submodule because the annihilator of $`z'`$ is $`\ell^{n_\ell-\nu}R'`$. Take the sum of these functionals and set it to zero on orders one and two. For the resulting functional $`\lambda`$ the polynomial $`\sum_j\lambda(\sigma_A^j C_L)X^j`$ at a primitive root $`\alpha`$ on this factor equals $`D_A\ell^\nu`$ on the inverse orbit. This follows by expanding the trace as the sum over residue conjugates and using geometric summation over $`j`$. Inversion does not change $`\nu`$.

Apply the split-prime assertion of §2 to the Kummer images of these point modules over $`M=H_A(L)`$. Prescribe evaluation to be the chosen scalar functional times a fixed basis vector of $`V_\ell`$. One $`q`$ realizes all such evaluations. At a good split prime as in §1 the Kummer value is the finite-field Kummer map at Frobenius applied to the reduction, by good reduction and the finite étale division torsor. Composing this map with the corresponding coordinate on $`V_\ell`$ gives the required $`\lambda_\ell`$ in (2). This proves simultaneous attainability.

The character factors modulo $`\ell^{n_\ell}`$ are étale since $`\ell\nmid D_A`$. A value of valuation $`\nu`$ truncated at $`n_\ell`$ contributes its residue degree times $`\nu`$ to the length in (4). Thus the minimum contribution of the trace factor equals $`2f\min(n_\ell,d)`$ by (8). Its contribution to $`v_\ell(J_a/s_a)`$ is $`fd`$ by the definition of $`t,d_i`$ in [`dyadic-reflection.md`](dyadic-reflection.md). This proves (4) for the stated precision. The vanishing of all such contributions at precision one is exactly the coprimality in (3), proving the criterion.

## 7. Bounds and use

For a fixed candidate $`\ell`$, take
```math
A_\ell=\max\{a\ge6:2^a\le156a^2(\ell+1)^5\}.
```
This contains all possible layers for that prime by (2) of [`dyadic-deformations.md`](dyadic-deformations.md), together with the lower layers. The set has a last element since $`2^a/a^2`$ increases to infinity in this range. Take $`A=\max_{\ell\in\mathcal P} A_\ell`$ for a nonempty fixed list. Thus (3) covers the entire tower for those primes, even though it uses just one top field. For example by (1) of [`dyadic-forward.md`](dyadic-forward.md) a list consisting of primes $`15\bmod32`$ needs only $`A=42`$, and by [`dyadic-combined.md`](dyadic-combined.md) for $`17\bmod32`$ one can take $`A=32`$. More sharply, (2) of [`dyadic-forward.md`](dyadic-forward.md) and the same height bound at $`29\le a<43`$, with the small height estimate of [`dyadic-combined.md`](dyadic-combined.md) below 29, show that the whole pair of classes needs only primes below $`(164/1.477)^2<12330`$.

Conversely at fixed $`A`$ a finite prime list suffices. Here is an intentionally coarse bound. For $`6\le a\le A`$, $`m=2^{a-3}`$, set $`U=2A+164`$. The relative lattice of [`dyadic-minimum.md`](dyadic-minimum.md) has minimum squared length greater than $`1/2`$ by [`dyadic-green.md`](dyadic-green.md). Its covolume is at least $`(2m)^{-m/2}`$ by packing cubes with side $`1/\sqrt{2m}`$, whose diameter is $`1/\sqrt2`$. The orbit sublattice generated over the full trace order by $`R`$ has odd index $`J_a`$. The basis formed by $`R`$ and $`(\sigma^j+\sigma^{-j})R`$, $`1\le j<m`$, is triangular with respect to the trace power basis. Each squared length is at most $`4H(R)<4U`$, by Galois invariance and [`dyadic-combined.md`](dyadic-combined.md). Thus
```math
J_a\le (8mU)^{m/2}.
```
The lower layers have $`J_a=1`$. This gives both a prime cutoff and a sufficient precision for (4) without a point basis. It bounds $`\max r_0`$ too, since $`r_0\le\sum_i d_i\le t\le v_\ell(J_a)`$.

There are two ways to use the criterion. A successful (3) needs only the specified finite-field reductions and local tests. To determine a defect even when the equality fails, one can instead form the residual Selmer spaces with the explicitly specified local conditions, then choose primes of maximal residual localization rank as in §5. After the common core is reached, the valuations in (8) are exact. One can compute them by division tests on the projected points over $`H_A(L)`$ at the sufficient precision above, without finding an optimal $`q`$. These are finite tests since the idempotents can be lifted to integral combinations modulo that precision and division fibers are finite. The residual Selmer computations are the usual finite cohomology computations, unramified outside the finite support. After adjoining the torsion, cocycles restrict to homomorphisms into the finite torsion group, with bounded-degree extensions unramified outside that support. Class field theory computes this abelian quotient of bounded exponent, and the finite-group conditions and local restrictions retain the descents. The search for each new prime terminates by §2. This is a finiteness argument, with no claim of practical sizes.

The uniform comparison still needs nonzero derivatives on these cores. In particular this result neither proves $`J_a=s_a`$ at every layer nor determines the rational rank-two leading coefficient, which cancels from the relative comparison.

## 8. The whole pair of classes $`15,17\bmod32`$ with two primes

Here one can make the nonvanishing test substantially smaller in the number of auxiliary primes. Use $`J_6=1`$ from [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md) as well as the earlier layers. Take
```math
\begin{split}
 A&=42,\qquad n_\ell=1,\\
 \mathcal P&=\{\ell:\ell\ \text{prime},\ 239\le\ell<12330,\
                                             \ell\equiv15,17\bmod32\}.
 \end{split}
```
By §7 and the class exclusions, this covers every potentially nontrivial contribution of these two classes in the whole tower. There are 176 primes. On each $`7\le a\le42`$ there are four trace factors per prime, of residue degree $`f_a=2^{a-5}`$, by [`dyadic-marked.md`](dyadic-marked.md) §1. Dyadic-combined.md gives
```math
\left(\prod_{\ell\in\mathcal P}\ell^{v_\ell(J_a)}\right)^{1/f_a}
                     \quad\text{equal to one or a prime}.
```
Thus all the $`t`$ at a given layer are zero except possibly one equal to one. Every $`d`$ is zero or one. Every residual Selmer space at conductor one on these factors has dimension one or three.

Consequently a **single admissible prime** $`r`$ giving maximal possible residual localization ranks works for every factor. We may take $`L=r`$ even if all the starting spaces have dimension one. At the reduction prime $`q`$, use the two coordinate maps from $`E(\mathbb F_q)/\ell`$ to $`\mathbb F_\ell`$ in any basis. This quotient has dimension two since $`q`$ splits in $`H_A(r)(E[\ell])`$. Write $`P_{\ell,1},P_{\ell,2}`$ for the two polynomials of (2), and put
```math
g_{\ell,a}=\gcd(\Phi_{D_a},P_{\ell,1},P_{\ell,2})
                              \quad\text{over }\mathbb F_\ell .
```
This gcd is independent of the basis. The proof of (4) now gives
```math
\deg g_{\ell,a}\ \ge\ 2v_\ell(J_a/s_a),
           \qquad \min_{r,q}\deg g_{\ell,a}=2v_\ell(J_a/s_a),        \tag{10}
```
simultaneously. No higher precision is needed because $`d\le1`$ factor by factor. In particular it suffices to find one $`r,q`$ for which the two polynomials together are coprime to $`(X^{2^{41}}-1)/(X^{32}-1)`$ at every $`\ell\in\mathcal P`$. The simultaneous coprimality is also necessary in the sense of existence.

The minima in (10) have large **relative** prime densities. This does not assert a large absolute density or a small least prime. First restrict to admissible rational $`r`$. The relative proportion failing to reach all the indicated cores is at most
```math
4\sum_{\ell\in\mathcal P}
                \left(\frac1{\ell^8-1}+\frac1{\ell^{12}-1}\right)
                                      <10^{-18}.                    \tag{11}
```
For any $`r`$ reaching these cores, restrict $`q`$ to the completely split primes in §1. The relative proportion failing to attain all of (10) is at most
```math
8\sum_{\ell\in\mathcal P}\frac1{\ell^8-1}
                                      <2\cdot10^{-18}.              \tag{12}
```
These are successive Chebotarev density bounds, with a choice of place above each rational prime.

For (11), in the joint evaluation extension of §2 take the coset above $`c`$. The squared Frobenius evaluations on this coset are uniformly distributed on the $`c`$-equivariant maps. Indeed on the full evaluation group the map is $`u\mapsto u+cuc`$, surjective onto that subspace since two is invertible. Perfect trace duality then makes the two localization coordinates uniform on the full space of $`k`$-linear maps to $`k^2`$. For a line, failure has proportion $`|k|^{-2}`$, and for a three-dimensional domain it has proportion $`1-(1-|k|^{-3})(1-|k|^{-2})`$. Sum the upper bounds over the four factors and all levels, using $`f_a=4,8,16,\ldots`$ and a geometric series. Chebotarev gives the asserted rational-prime bound. After allowing the choice of place, the good conjugacy-stable subset meets the coset above $`c`$ in at least the calculated proportion, and hence meets every conjugate coset in at least that proportion.

For (12), on one full character factor whose derivative is nonzero, its orbit span has dimension the full residue degree, at least $`f_a`$. At a completely split $`q`$, failure at this factor means that the entire span maps to zero in $`E(\mathbb F_q)/\ell`$. The finite-field Kummer map at Frobenius identifies the quotient with $`V_\ell`$, by injectivity and equal sizes. The full uniform distribution of (6) gives failure proportion at most $`\ell^{-2f_a}`$. There are at most eight full factors per layer. If the derivative vanishes on a factor it already contributes the required entire factor in (10). Sum over the others, again using the geometric series. This proves (12).

The two numerical inequalities can be checked using only integer arithmetic.

```python
from fractions import Fraction as Q
from math import isqrt
primes = [p for p in range(239,12330) if p % 32 in (15,17)
          and all(p % d for d in range(2,isqrt(p)+1))]
assert len(primes) == 176
s8 = sum(Q(1,p**8-1) for p in primes)
s12 = sum(Q(1,p**12-1) for p in primes)
assert 4*(s8+s12)*10**18 < 1 and 8*s8*10**18 < 2
```

Thus (10) often attains its true minimum in the specified relative sense. Proving that the minimum is zero still requires a nonvanishing argument or an actual coprimality certificate.

The companion calculation is in [`dyadic-rigidity.py`](../checks/dyadic-rigidity.py).
