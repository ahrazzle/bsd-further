# Integral comparison of the two Cartan quotients in positive depth

The permutation identity in [`marked-cartan.md`](marked-cartan.md) has an integral refinement for $`d\ge2`$. It compares the part added at depth $`d`$ on the nonsplit side with a simultaneous kernel of two traces on the split side. We use ordered lines throughout. In particular there is no quotient by an involution of order two.

Let $`p`$ be a prime, $`R_j=\mathbb Z/p^j`$, $`G=\operatorname{PGL}_2(R_d)`$, and $`\Lambda=\mathbb Z[1/p]`$. Use the groups $`H_j`$ of [`marked-cartan.md`](marked-cartan.md), viewed in $`G`$. Let $`X_j=G/H_j`$ for $`1\le j\le d`$, and let $`Y_{ij}`$ be the set of pairs of lines of lengths $`i,j`$ in $`R_i^2,R_j^2`$ with distinct reductions modulo $`p`$. Thus $`Y_{dd}`$ has stabilizer the split diagonal torus. For a finite set use its permutation module with the elements as an orthonormal basis. A map of sets induces a trace by sending basis elements to their images.

Define $`M_X`$ to be the kernel of the trace from $`X_d`$ to $`X_{d-1}`$, and $`M_Y`$ the common kernel of the two traces from $`Y_{dd}`$ to $`Y_{d-1,d}`$ and $`Y_{d,d-1}`$, over $`\Lambda`$. These are orthogonal direct summands. Subtract the fiber average for $`X`$, and take the product of the two commuting complementary projections for $`Y`$. The fiber sizes are $`p^2`$ and $`p,p`$, respectively.

**Theorem.** Put $`q=p^{d-2}`$ and $`a=(p-1)q`$.

* Both $`M_X,M_Y`$ are projective $`\Lambda[G]`$-modules. There is a $`G`$-isomorphism $`M_X^a\simeq M_Y^a`$ over $`\Lambda`$. It is an isometry when on each of the $`q`$ groups of $`p-1`$ copies the form on the copies is the matrix with entries $`p\delta_{ij}-1`$.
* For every $`\ell\ne p`$ there is a **single-copy** isomorphism over $`\mathbb Z_\ell[G]`$. This assertion makes no choice of a polarization.
* In the quotient-curve setting of §4, the corresponding new Jacobian factors have isogenous $`a`$-th powers by an isogeny of $`p`$-power degree. Their regulators for the restricted ambient height pairings satisfy (7) below. At a fixed $`\ell\ne p`$ even single copies can be compared by an isogeny of degree prime to $`\ell`$.

The denominators in the construction matter when $`\ell\mid p-1`$ or $`\ell\mid p+1`$. An averaging projection onto the whole split or nonsplit torus generally has such denominators.

## 1. The last congruence subgroup

Write $`\Pi=\ker(G\to\operatorname{PGL}_2(\mathbb F_p))`$ and $`K=\ker(G\to\operatorname{PGL}_2(R_{d-1}))`$. These are $`p`$-groups, and $`K`$ is central in $`\Pi`$. Under $`1+p^{d-1}A\leftrightarrow A`$ the latter group is $`M_2(\mathbb F_p)/\mathbb F_p I`$ additively. Work first over $`S=\Lambda[\zeta_p]`$ for a primitive $`p`$-th root of unity. The characters of $`K`$ are
```math
\lambda_T(1+p^{d-1}A)=\zeta_p^{\operatorname{tr}(TA)},
                     \qquad T\in M_2(\mathbb F_p),\quad
                                \operatorname{tr}T=0 .
```
Indeed the trace pairing on the full matrix algebra is perfect, including in characteristic two. Let $`e_T\in S[K]`$ be the orthogonal character projector $`|K|^{-1}\sum_{k\in K}\lambda_T(k)^{-1}k`$. Use the involution given by group inversion and conjugation on coefficients.

On $`X_d`$ the $`K`$-orbits are the fibers at depth $`d-1`$, affine planes of size $`p^2`$. This follows by intersecting $`K`$ with the multiplication units of the unramified quadratic algebra, giving its additive subspace modulo scalars. A nontrivial character occurs on this fiber exactly when $`T`$ annihilates the multiplication algebra under trace. In the two conjugate eigenlines over $`\mathbb F_{p^2}`$ such $`T`$ is off diagonal, and its two entries are conjugate. Thus it is invertible, nonscalar, and interchanges the two lines. The converse follows in this same basis.

On $`Y_{dd}`$ the two affine directions in the fiber are the two off-diagonal entries of $`A`$ in the residual line basis. The simultaneous kernel requires nontriviality in both directions, as well as triviality on the diagonal intersection with $`K`$. Thus $`T`$ must be off diagonal with both entries nonzero, equivalently it interchanges the two lines. In both modules the allowed $`T`$'s are therefore
```math
\mathcal D=\{T:\operatorname{tr}T=0,\ \det T\ne0,
                                     \ T\text{ nonscalar}\}.       \tag{1}
```

Here are the precise multiplicities at the residual level. Fix $`T\in\mathcal D`$ and let $`k`$ be its number of rational eigenlines. Its square is scalar. The split choices consist of any rational noneigenline $`L`$ and its image $`TL`$, so there are $`p+1-k`$. A nonsplit choice is a nonrational line $`L`$ with $`TL=L^{(p)}`$. Indeed $`X_1`$ identifies with the nonrational lines in $`\mathbb P^1(\mathbb F_{p^2})`$ by choosing an eigenline of the fixed multiplication algebra and taking its translates. The equation $`TL=L^{(p)}`$ has $`p+1`$ simple roots over the algebraic closure. Its homogeneous equation has degree $`p+1`$, and the two maps have respectively nonzero and zero differential at an intersection. Each root is defined over $`\mathbb F_{p^2}`$ since $`T^2`$ is scalar. Removing the $`k`$ rational solutions gives the same number of choices.

The stabilizer $`G_T`$ of the character has quotient by $`\Pi`$ equal to the ordinary matrix centralizer modulo scalars
$`\mathbb F_p[T]^\times/\mathbb F_p^\times`$. The centralizer assertion follows by taking a cyclic vector for the nonscalar matrix. It has order $`p+1-k`$ in the split, irreducible and repeated-root cases, by counting units in the quadratic algebra. It acts freely on either set of choices. Indeed a nonscalar $`a+bT`$ fixing the chosen line would force $`T`$ to fix it. Hence both actions are simply transitive, also for $`p=2`$.

## 2. Orthogonal copies over a p-group

Fix one compatible residual choice on either side, a lift $`x`$ of it to depth $`d`$, and $`T`$ as above. The group $`\Pi`$ is transitive on these lifts because the stabilizer of $`x`$ surjects onto the corresponding residual torus. Write $`L`$ for the stabilizer in $`\Pi`$, so
```math
|L|=p^{d-1},\qquad |L\cap K|=p,\qquad
                    [LK:K]=q .
```
For the split torus use the ratio of its two diagonal entries. For the nonsplit torus use the quotient of multiplication units by scalar units. Each successive reduction has kernel of order $`p`$.

Put $`e_L=|L|^{-1}\sum_{l\in L}l`$ and $`u=e_L e_T`$. The character is trivial on $`L\cap K`$, so $`u`$ is a self-adjoint idempotent with coefficient $`1/(q|K|)`$ at the identity. On these lifts the character component identifies with $`S[\Pi]u`$ by
```math
g e_T[x]\longmapsto g u.                   \tag{2}
```
Indeed representatives of $`\Pi/LK`$ give orthogonal bases on both sides, and changes of representative multiply both vectors by the same character. The squared norms on the two sides are $`1/p^2`$ and $`1/(q|K|)`$. This common rescaling for $`X`$ and $`Y`$ will cancel.

We prove
```math
(S[\Pi]u)^q\simeq S[\Pi]e_T                       \tag{3}
```
isometrically for the coefficient form. Choose a matrix $`A`$ in the integral torus algebra for $`x`$ with nonscalar reduction. Then $`[T,\bar A]\ne0`$. In the two eigenlines $`\bar A`$ has distinct eigenvalues, and $`T`$ exchanges the lines. Choose an integral $`C`$ with
```math
\operatorname{tr}(T[\bar A,\bar C])\ne0
                                           \quad\bmod p
```
by the perfect trace pairing. Brackets on matrices denote $`AB-BA`$. Take $`g_t=1+ptC`$ for $`0\le t<q`$. For $`t\ne v`$ write $`z=g_t^{-1}g_v\equiv 1+p^r c C\bmod p^{r+1}`$, where $`1\le r=1+v_p(v-t)\le d-2`$ and $`c`$ is a unit. With $`l=1+p^{d-1-r}A\in L`$, the group commutator satisfies
```math
l z l^{-1}z^{-1}
                       \equiv1+p^{d-1}c[A,C]\pmod{p^d}.
```
It belongs to $`K`$ and acts on $`e_T`$ by a root of unity different from one. But $`ul=lu=u`$, so $`uzu=0`$. This uses only that $`S`$ is a domain and the group ring is free over it.

Consequently the $`g_t u g_t^{-1}`$ are mutually orthogonal idempotents below $`e_T`$. They sum to $`e_T`$ by the identity coefficient, since over $`\mathbb C`$ the rank of multiplication by an idempotent is its identity coefficient times $`|\Pi|`$. The conclusion descends to $`S`$ by injectivity. For $`d=2`$ there is just $`u=e_T`$. Right multiplication of the $`t`$-th summand by $`g_t^{-1}`$ gives (3). The same computation works for the repeated-root case of (1) in characteristic two.

## 3. Induction and descent

For fixed $`T`$, the compatible residual choices form a simply transitive $`G_T/\Pi`$-set by §1. Therefore the $`e_T`$-part of either kernel, over $`S`$, is induced from the module (2) of one choice. The other characters in the orbit are obtained by further induction from $`G_T`$ to $`G`$. These are orthogonal decompositions because different residual choices have disjoint supports and different $`K`$-characters are orthogonal. Thus for either $`M=M_X,M_Y`$ we have
```math
(S\otimes_\Lambda M)^q
                         \simeq\bigoplus_{T\in\mathcal D/G} S[G]e_T, \tag{4}
```
choosing one $`T`$ per orbit. The change in norm from (2) is identical for the two sides of the comparison. Hence we have a $`G`$-equivariant isometry between their $`q`$ copies over $`S`$.

Now restrict scalars and take $`\operatorname{Tr}_{\mathbb Q(\zeta_p)/\mathbb Q}`$ of the Hermitian forms. In the basis $`1,\zeta_p,\ldots,\zeta_p^{p-2}`$ the trace of $`\zeta_p^i\overline{\zeta_p^j}`$ is $`p\delta_{ij}-1`$. This proves the first isometry, with $`a=(p-1)q`$ and matrix
```math
D=I_q\otimes(p I_{p-1}-\mathbf1\mathbf1^t),\qquad
                                      \det D=p^{(p-2)q}.            \tag{5}
```
In (4) each summand is projective and $`S`$ is finite free over $`\Lambda`$. Thus $`M^a`$ is projective over $`\Lambda[G]`$ and $`M`$ is a direct summand of it.

For $`\ell\ne p`$, reduce the isomorphism modulo $`\ell`$. Krull–Schmidt for finite-dimensional modules cancels the common number of copies, giving a single-copy isomorphism over $`\mathbb F_\ell[G]`$. Lift it by projectivity to a homomorphism $`M_X\to M_Y`$ over $`\Lambda[G]`$. Its determinant is a unit at $`\ell`$. It therefore becomes invertible over $`\mathbb Z_\ell[G]`$, with inverse already defined over $`\mathbb Z_{(\ell)}[G]`$. The same argument works simultaneously at any prescribed finite set of primes other than $`p`$, using the Chinese remainder theorem before lifting. We have used no assertion that cancellation of copies holds over $`\Lambda[G]`$ itself.

## 4. Quotient Jacobians and canonical heights

Suppose a smooth projective geometrically connected curve $`C`$ over a number field $`F`$ has a faithful $`G`$-action defined over $`F`$. The same proof works after restricting the modules to any subgroup that acts faithfully, since the permutation modules on restriction are sums over the subgroup orbits and projectivity is preserved. We state the proof for $`G`$.

For $`G/U`$ write $`\pi_U:C\to C/U,\ J_U=\operatorname{Jac}(C/U)`$. Use the canonical polarization on $`J_U`$. The direct summands given by the projectors in the introduction define abelian subvarieties $`A_X,A_Y`$ in the two quotient Jacobians by clearing powers of $`p`$ and taking the images. They are the connected kernels of the corresponding traces, taking the common kernel on the $`Y`$-side. Equip them with the restricted ambient pairings. We give details because identifying the whole quotient Jacobian integrally with fixed points upstairs would require care at primes dividing $`|U|`$.

There is a contravariant rational construction for permutation modules. If
$`b:\mathbb Q[G/U]\to\mathbb Q[G/V]`$ is $`G`$-linear and
$`b[U]=\sum_{gV}c_{gV}[gV]`$, use the map $`b^*:J_V\to J_U`$ in the isogeny category given by
```math
\pi_U^* b^*=\sum_{gV}c_{gV}\,g\pi_V^*.              \tag{6}
```
The action on $`\operatorname{Jac}(C)`$ is by pushforward. The right side is fixed by $`U`$. Thus (6) has a unique solution by $`\pi_U^*\pi_{U*}=\sum_{u\in U}u`$ and $`\pi_{U*}\pi_U^*=|U|`$. Substitution proves compatibility with composition. On direct sums use matrices. The map of transitive sets coming from subgroup inclusion gives the corresponding pullback, and its transpose gives pushforward, by the same two identities. This proves the assertion about the trace kernels. For a summand use its projector on both sides of a map, so that the complementary summand maps to zero.

If a homomorphism of permutation modules over $`\Lambda`$ factors through a finite free $`\Lambda[G]`$-module, (6) is defined over $`\operatorname{Hom}(J_V,J_U)\otimes\Lambda`$. Indeed from a regular module into a permutation module (6) uses sums of $`g\pi_V^*`$. In the other direction the image of $`[U]`$ in the regular module is a linear combination of the sums $`\sum_{u\in U}ug`$, so (6) uses sums of $`\pi_{U*}g`$. No group order is divided out. Every map through either projective summand in §3 factors this way. This also applies over $`\mathbb Z_{(\ell)}`$ for $`\ell\ne p`$. The restrictions of the resulting maps to the image abelian varieties have the same integrality, since after clearing allowed denominators a morphism with rational image in a subvariety factors through it.

The isometry of §3 and its inverse now give inverse morphisms between $`A_Y^a,A_X^a`$ after inverting $`p`$. Clearing powers of $`p`$ gives an isogeny whose kernel is killed by a power of $`p`$, hence of $`p`$-power degree. The single-copy argument with $`\mathbb Z_{(\ell)}`$ gives an isogeny of degree prime to $`\ell`$.

For the pairings, represent a point $`z\in J_U(F)`$ by the equivariant map $`[gU]\mapsto g\pi_U^*z`$. The sum of the upstairs height pairings of the images of corresponding basis vectors is $`|G|`$ times the pairing downstairs. Indeed each pullback multiplies the pairing by $`|U|`$ and there are $`[G:U]`$ terms. Thus the adjoint of (6) on the point spaces is given by the transpose permutation map. By (5) the multiple-copy comparison is an isometry of the height spaces with **inverse** copy matrix $`D^{-1}`$, since (6) acts by precomposition.

Take free point lattices over $`F`$ modulo torsion and denote the determinants of the restricted height forms by $`R_X,R_Y`$, using the same normalization. The ranks agree. The multiple-copy isomorphism $`b^*:A_Y^a\to A_X^a`$ over $`\Lambda`$ has matrix $`U_0`$ on these free lattices in integral bases, with determinant in $`\Lambda^\times`$. Taking determinants cancels the equal powers of $`\det D^{-1}`$, giving
```math
(R_Y/R_X)^a=(\det U_0)^2,\qquad
                            R_Y/R_X\in p^{\mathbb Z}.               \tag{7}
```
For the last assertion one needs rationality of the ratio. Take any rational single-copy isomorphism from §3. The induced map $`B`$ from the $`Y`$-point space to the $`X`$-point space has rational matrix and rational adjoint $`B^\dagger`$ by the transpose argument and orthogonality of the projectors. Hence
```math
(\det B)^2 R_X=R_Y \det(B^\dagger B).
```
This proves rationality, and (7) follows from positivity and unique factorization. The argument also holds over any finite extension of $`F`$.

## 5. Scope and finite checks

For an application to a tower one must exhibit the common cover with the specified actions and quotient maps, keeping track of the connected components. The calculation does not identify individual CM points under the isogenies. Equality (7) compares regulators on the indicated new factors. It does not recover the rational regulator of the original elliptic curve from those factors.

The script [`marked-cartan-integral.py`](../checks/marked-cartan-integral.py) checks residual choices, centralizer orbits, the commutator construction and small examples of the permutation identity. The argument above treats every prime and every $`d\ge2`$. At $`d=1`$ the two independent last directions used on the split side are absent, and we make no integral assertion at that depth.
