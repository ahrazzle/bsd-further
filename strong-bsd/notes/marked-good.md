# The local comparison at good primes

This note gives a route from the standard good-reduction moduli description of a quaternionic Shimura curve to the individual intersection symbols of [`marked-exceptions.md`](marked-exceptions.md). The geometric inputs are stated explicitly. The calculation then derives the intersection formula for CM divisors. The two steps after the geometry are important. The effective stabilizer at the inert CM reduction has size three while the endomorphism count uses six units. Also, a Hecke argument extends an equality for indices prime to a given good prime to *all* indices, avoiding a deformation calculation for quasi-canonical lifts at that prime.

Use the hypotheses and notation of [`marked-norms.md`](marked-norms.md) and [`marked-exceptions.md`](marked-exceptions.md). In particular $`D=Ah,\ 3\nmid D,\ D\equiv1\bmod3`$, $`A=N/p,\ h=1`$ with $`p=5,17`$, or $`A=N`$ with $`h`$ an odd power of an inert prime outside $`3Nb_0`$. Let $`B_D=K+Kj,\ j^2=D,\ K=\mathbb Q(\sqrt{-3})`$, and write $`\mathcal O=\mathcal O_K`$. The curves $`X\to X_0`$ have diagonal auxiliary level $`U`$ and full order unit level $`U_0`$, respectively. Thus $`U\subset U_0=\widehat{\mathcal O}_D^\times`$, $`\mathcal O_D=\mathcal O+\mathcal O j`$, and $`U`$ imposes diagonal reductions modulo the four split primes of $`b_0`$. All divisors are weighted with the conventions of [`marked-norms.md`](marked-norms.md).

**Comparison under the geometric inputs below.** If $`\ell\nmid3D b_0`$ and $`v\mid\ell`$ in $`K`$, then for every $`n>0`$,
```math
I_v(Z_i(n),E_0)=
             \begin{cases}
               L_{i,\ell}(n)&\ell\text{ inert in }K,\\
               0&\ell\text{ split in }K.
             \end{cases}                                           \tag{1}
```
In particular under these inputs one can use the primes of $`3D b_0`$ as the exceptional set in [`marked-exceptions.md`](marked-exceptions.md) (2). They include 2 and 3. The argument below does not cover those levels of bad reduction.

## 1. The precise good-reduction input

We use the following form of the good integral moduli and deformation theorems. It is stated explicitly to separate what is needed from the geometric theory from the count proved here. We use no claim here of an independent derivation of an integral moduli theorem for the entire tower.

1. Choose a maximal order $`\mathcal R\supset\mathcal O_D`$ in $`B_D`$. At $`\ell\nmid3D b_0`$ the order at $`\ell`$ is the full matrix order and the level there is maximal. Use the usual good moduli stack of abelian surfaces with $`\mathcal R`$-action, with the prime-to-$`\ell`$ markings modulo $`U`$ or $`U_0`$. It has smooth proper coarse curves at these primes, with the forgetful map finite, and the indicated complex double-quotient identification. Use the lattice convention in which $`[z_0,1]`$ has lattice $`\mathcal R`$ with left action, right marking coordinates and CM by right $`\mathcal O`$. For integral $`\alpha`$ of positive norm prime to $`\ell`$, the point $`[\alpha z_0]=[z_0,\alpha^{-1}]`$ has lattice $`\mathcal R\alpha`$. The prime-to-$`\ell`$ isogeny to the base object induced by inclusion of lattices has map on rational Tate modules given by right multiplication by $`\alpha`$ in the chosen markings. The integral Tate lattices are $`\mathcal R_w`$ in these coordinates. These are compatible descriptions of the same moduli convention, using the inverse in the double quotient.
2. Use the extension and specialization of the CM objects and their prime-to-$`\ell`$ isogenies and markings at good reduction, over a completed maximal unramified base with algebraically closed residue field. In particular the base object has a lift with full $`\mathcal O_{K,\ell}`$-action, and objects related by the indicated prime-to-$`\ell`$ isogenies can be taken over that same base. Only the base CM lift needs to be supplied this way. The other objects follow by prime-to-$`\ell`$ isogeny and the finite étale torsion over a strictly henselian base. Morphisms are the linear isomorphisms preserving the level markings. In the polarization convention where an auxiliary polarization is used, the equivalent description is by the usual quaternionic similitudes, with the polarization multiplier of the lattice isogeny equal to its reduced norm. The degree-one comparisons below then have multiplier one.
3. Use Serre–Tate deformation theory with endomorphisms and prime-to-$`\ell`$ level. Under Morita equivalence for $`\mathcal R_\ell=M_2(\mathbb Z_\ell)`$, the deformation at a geometric point is that of the one-dimensional height-two factor of the $`\ell`$-divisible group, with complete ring a one-variable disk over the Witt vectors. Isomorphisms of special fibers lift precisely when their maps on the factors lift. The coarse completed local ring is the invariant ring of the disk under the stabilizer, with the usual ineffective central signs. We use the ordinary canonical lift with split action and the Grothendieck–Messing lifting criterion over the Witt-vector thickenings described in §3.
4. We use the standard endomorphism description of a supersingular elliptic curve, the isogeny classification of supersingular abelian surfaces over the algebraic closure, and Dieudonné theory for a one-dimensional formal group of height two. In particular its special-fiber endomorphism ring is the maximal order in the local quaternion division algebra. Rational endomorphisms of abelian varieties act faithfully on rational Tate modules and on the rational Dieudonné module. For integrality of a rational homomorphism one tests the integral Tate modules away from the characteristic and the divisible group at the characteristic. This last criterion also follows by clearing a denominator and checking that the full finite subgroup scheme for that denominator is killed.

These are hypotheses in their stated conventions. The [`marked-exceptions.md`](marked-exceptions.md) conclusion outside an unspecified finite set does not rely on the extra comparison of the good stack with this integral description. All good primes here are at least five.

## 2. The geometric intersection and the split case

First suppose $`\ell\nmid n`$. Put $`b_i=h,D`$ for $`i=1,2`$ respectively, and
```math
I_{b_i}=b_i\mathcal O+\mathcal O j,\qquad
            \mathcal S_i(n)=\{\alpha\in I_{b_i}:
                                     \operatorname{nrd}\alpha=b_i n\}.
```
Both $`b_i`$ are prime to $`\ell`$. Use the object $`A_0`$ at the CM point $`x_0`$, $`A_\alpha`$ for the point $`[\alpha z_0]`$, and $`\pi_\alpha:A_\alpha\to A_0`$ for the isogeny of §1. All have good reduction on the chosen unramified base. In this note a bar on an abelian variety or isogeny denotes reduction. The two orientations $`\mathfrak o,\mathfrak o^*`$ give
```math
Z_i(n)=\mathfrak D_i^{\mathfrak o}(n)+
                                  \mathfrak D_i^{\mathfrak o^*}(n).
```
For either oriented divisor $`Z`$ the Néron symbol with $`E_0`$ is the geometric intersection of the closure of $`Z`$ with the CM section $`x_0`$ at $`v`$. Indeed at good reduction the special fiber is irreducible and no vertical correction is needed for degree zero. The base-fiber subtraction in $`E_0`$ gives zero by the projection formula also for the geometric closures. The finite forgetful map sends the horizontal closure to the closure of the pushforward, which is zero by [`marked-norms.md`](marked-norms.md) (4), and the pullback of a horizontal divisor acquires no vertical component. One may compute the geometric intersection by summing lengths over the unramified base of §1. The residue degrees of the closed points are then counted by their geometric branches, without a further local extension factor.

If $`\ell`$ splits in $`K`$, the two integral idempotents of $`\mathcal O_{K,\ell}=\mathbb Z_\ell^2`$ give the split ordinary divisible group on the height-two factor. Each factor has height one, with the two roles multiplicative and étale since the total dimension is one. This lift is the ordinary canonical lift. The prime-to-$`\ell`$ isogeny gives the same property for $`A_\alpha`$. If the two points agree on the geometric special fiber then a level-preserving isomorphism there lifts between the canonical lifts. Thus their characteristic-zero points agree. This is impossible for a nonzero weight in either orientation by the disjoint-support check in [`marked-norms.md`](marked-norms.md). All the local intersections therefore vanish in the split case.

## 3. The supersingular endomorphism algebra and the canonical lift

Now suppose $`\ell`$ inert. The height-two factor cannot be ordinary, since the unramified quadratic field cannot act faithfully on the rational endomorphisms of the split ordinary group. Thus the reduction of the surface is supersingular. Put
```math
B'=\operatorname{End}^0_{\mathcal R}(\bar A_0)^{\rm op}.
```
The opposite algebra implements the right-action convention. It contains the specialized $`K`$. The endomorphism algebra of $`\bar A_0`$ is $`M_2(B_{\ell,\infty})`$, where $`B_{\ell,\infty}`$ is the quaternion algebra ramified at $`\ell`$ and infinity. The centralizer theorem shows that $`B'`$ is the quaternion algebra obtained from $`B_D`$ by switching these two places. Hence one can identify
```math
B'=K+K j',\qquad (j')^2=-D\ell,
                        \qquad j' x=\bar x j'                       \tag{2}
```
compatibly with $`K`$. In fact $`-\ell`$ is a local norm away from $`\ell,\infty`$. At 3 it is a scalar square since $`\ell\equiv-1\bmod3`$, and at the other finite places this follows from the split or unramified unit norm statement. It is a nonnorm at the two indicated places. Apply the local classification of quaternion algebras and conjugacy of embeddings of $`K`$.

The specialized Tate markings identify $`B'_w`$ with $`B_{D,w}`$ for each rational prime $`w\ne\ell`$. The full centralizer of the left action on the rational Tate module is right multiplication by the quaternion algebra, and the dimensions agree. These identifications, denoted $`\theta_w`$, preserve $`K`$ and send $`j'`$ to $`u_w j`$ where $`u_w\in K_w^\times,\ \mathrm N(u_w)=-\ell`$. We may choose $`j'`$ so that **all** the $`u_w`$ are integral units. This is automatic at nonsplit places. At split places the two valuations are opposite and both zero outside a finite set, since a rational multiple of $`j'`$ is an integral endomorphism and the two orders agree almost everywhere under the markings. Multiply $`j'`$ by a global element of $`K`$ of norm one to remove all these opposite valuations. Such an element is a finite product of powers of ratios of conjugate split generators, using class number one. This changes neither (2) nor the inclusion of $`K`$. Thus the corresponding lattices and the vanishing of either entry of the first column at each auxiliary split prime are preserved by the identifications.

At $`\ell`$ the maximal order of $`B'_\ell`$ is
```math
\mathcal O_\ell+\mathcal O_\ell j',
                 \qquad \mathcal O_\ell=\mathcal O_{K,\ell},
```
since the two norm contributions of $`a+c j'`$ have valuations of opposite parity. It is the endomorphism order of the height-two special fiber in the right-action convention. Indeed the rational representation identifies the two division algebras, and the local integral endomorphism order on the divisible group is maximal.

Let $`\mathcal W=W(\overline{\mathbb F}_\ell)`$. For the specified CM lift and $`\beta=a+c j'`$ a unit in this local order, the exact lifting test is
```math
\beta\text{ lifts on the height-two factor modulo }\ell^t
                      \quad\Longleftrightarrow\quad
                          \ell^{t-1}\mid c
                                             \quad(t\ge1).          \tag{3}
```
To prove it, use the crystal of the special fiber evaluated on $`\mathcal W/\ell^t`$. The divided powers on $`\ell\mathcal W/\ell^t`$ induced by the canonical ones are nilpotent since $`a-v_\ell(a!)\to\infty`$. The two embeddings of the unramified quadratic order split the free module into lines, exchanged rationally by $`j'`$. The Hodge line of the CM lift is stable under $`\mathcal O_\ell`$, so it is one of these two lines at all depths. In compatible bases over $`\mathcal W`$ the two off-diagonal entries of the action of $`j'`$ have nonnegative valuations summing to one by $`(j')^2=-D\ell`$. On the special fiber every endomorphism respects the Hodge line. Hence the entry out of that line has valuation one, and the reverse entry is a unit. The action of $`a`$ preserves both lines, and multiplying by $`c`$ adds $`v_\ell(c)`$ to the off-diagonal valuation. Grothendieck–Messing over the stated divided-power thickening gives exactly (3). This computation is unchanged under the opposite or contravariant action convention as long as the Hodge filtration is used for that same action.

## 4. Counting the isomorphisms in the special fiber

At the oriented point of $`\alpha`$ the set of level-preserving isomorphisms $`\varphi:\bar A_\alpha\to\bar A_0`$ is in bijection with
```math
\left\{\beta\in B'(\mathbb Q):
        \operatorname{nrd}\beta=b_i n,\quad
        \theta_w(\beta)\in U_w\alpha\ (w\ne\ell),\quad
        \beta_\ell\in(\mathcal O_\ell+\mathcal O_\ell j')^\times
                                                      \right\}.    \tag{4}
```
In fact $`\beta`$ is the endomorphism $`\bar\pi_\alpha\circ\varphi^{-1}`$, expressed in the right-action algebra. The level condition gives the left coset in (4) because $`\bar\pi_\alpha`$ acts by right multiplication by $`\alpha`$ in the indicated markings. The degree of that isogeny is $`(b_i n)^2`$ by the determinant on the rank-four rational Tate module. The reduced norm in the definite algebra is positive, giving $`b_i n`$. At $`\ell`$ the isogeny induces an isomorphism. Conversely the composition $`\bar\pi_\alpha^{-1}\circ\beta`$ initially in rational morphisms is integral and an isomorphism, by the Tate-lattice and divisible-group tests in §1. It has the required marking at every prime and the degree-one multiplier. This proves (4).

Take one $`\alpha`$ from each orbit of $`\Gamma_\Delta\backslash\mathcal S_i(n)`$. The disjoint union of (4) over these representatives is precisely the set
```math
\left\{\beta\in b_i\mathcal O+\mathcal O j':
                                      \operatorname{nrd}\beta=b_i n\right\},
                                                                        \tag{5}
```
including both signs as actual elements. Indeed one inclusion follows from $`\theta_w(j')=u_w j`$ with $`u_w`$ a unit, the left-ideal condition, and the unit norm at $`\ell`$. For the other inclusion, prescribe the finite local conditions $`\alpha\in U_w\theta_w(\beta)`$ away from $`\ell`$, and at $`\ell`$ take any integral unit of norm $`b_i n`$ in the full matrix order. At fixed norm a rational $`\alpha`$ exists by strong approximation on the norm-one group, starting with a rational element of that positive norm as in [`marked-norms.md`](marked-norms.md) §2. These open conditions place $`\alpha`$ in the correct lattice. Uniqueness up to left $`\Gamma_\Delta`$ follows since two such representatives have integral unit quotient at all primes with the required reductions, of rational norm one. The weight agrees in (4) and (5), since left diagonal multiplication and multiplying the $`j`$-coordinate by a local unit preserve the zero tests. For the reversed orientation the same assertion holds.

Equivalently (5) gives exactly the finite norm lists of [`marked-norms.md`](marked-norms.md), with $`\beta=h x+y j'`$ or $`D y+x j'`$. The two norm equations reduce to those of that note on division by $`b_i`$. Cases with the $`j'`$-coordinate zero have zero weight and can be omitted.

### The stabilizer and the length on the coarse curve

For the base point itself the same isomorphism calculation, with $`\alpha=1`$ and norm one, gives the full automorphism group at the specified level. By the integrality in (5) it is the group of units of norm one in $`\mathcal O+\mathcal O j'`$ satisfying the diagonal markings. The equation $`\mathrm N(a)+D\ell\,\mathrm N(c)=1`$ forces $`c=0`$. All six units in $`\mathcal O^\times`$ occur. All lift on the CM section. They act effectively through their quotient by the two central signs. To see the order-three action on the formal parameter, the tangent action on the Hodge-line deformation is by the ratio of the two eigencharacters on the lines of §3, possibly inverted. The two embeddings of a primitive cube root give distinct residues, so this ratio has order three.

Choose a coordinate $`T`$ on the deformation disk vanishing on the CM lift and diagonalizing the tame action. It exists by averaging a parameter vanishing on that section against the character of the tangent action and using that $`3`$ is invertible. The invariant ring is $`\mathcal W[[T^3]]`$. When an isomorphism $`\varphi`$ exists on the special fiber it identifies the second lift with a section of this disk. Its intersection with the CM section on the coarse curve has length
```math
3\,v_\ell(T_\alpha)
          =3\max\{t:\varphi\text{ lifts modulo }\ell^t\}.
```
Indeed the two sections of the marked disk agree through $`\ell^t`$ precisely when $`T_\alpha\equiv0\bmod\ell^t`$. The prime-to-$`\ell`$ isogeny induces an isomorphism on the height-two factors at every depth. By Serre–Tate the maximal depth equals the lifting depth for $`\beta`$ in (4), namely $`1+v_\ell(c)`$ for $`\beta=a+cj'`$ by (3). It is finite on all contributing terms. All six isomorphisms when the reductions agree have the same depth because the six automorphisms of the base lift. Without such an isomorphism the intersection is zero.

Thus summing the geometric lengths for one oriented divisor is exactly **one half** the weighted sum in (5) with factor $`1+v_\ell(c)`$, since each coarse length counts three copies of that depth while (5) counts six. The $`j'`$-coordinate $`c`$ is $`y`$ or $`x`$ in the respective finite lists. Conjugating both coordinates gives an equal weighted sum for the opposite orientation. Adding the two oriented divisors proves (1) for the inert prime and $`n`$ prime to $`\ell`$.

## 5. Removing the restriction on the index

It remains to check $`n`$ divisible by $`\ell`$. The local isogeny calculation did not apply to those indices. Instead fix $`n_0`$ supported on the primes of $`3D b_0`$ as in [`marked-exceptions.md`](marked-exceptions.md) §4. On the rational representation $`V`$ there, put
```math
\mathscr A^{(\ell)}=\operatorname{span}_{\mathbb Q}
                     \{T_m|V:(m,3D b_0\ell)=1\}.
```
Then
```math
\mathscr A^{(\ell)}
               =\operatorname{span}_{\mathbb Q}
                     \{T_m|V:(m,3D b_0)=1\}.                       \tag{6}
```
Both spans are algebras by the good Hecke relations. To prove equality, work first over $`\mathbb C`$. The good operators are simultaneously diagonalizable. By multiplicity one and the indicated transfer, if two eigensystems agree away from $`3D b_0\ell`$, they come from the same cuspidal representation and therefore have the same eigenvalue also at the good prime $`\ell`$. Thus the two algebras separate exactly the same finite set of eigensystems. Interpolation on that finite set proves equality over $`\mathbb C`$, and comparison of dimensions gives (6) over $`\mathbb Q`$.

By [`marked-exceptions.md`](marked-exceptions.md) (6), the discrepancy $`\delta_{i,\ell}(n_0m)`$ for good $`m`$ is a rational linear functional on this algebra evaluated at $`T_m`$. We have just proved that it is zero on the spanning set of $`\mathscr A^{(\ell)}`$. Hence it vanishes on the entire good Hecke orbit, including the multiples of $`\ell`$. Let $`n_0`$ vary. At split primes the two symbols are equal by conjugation and the involution as in [`marked-exceptions.md`](marked-exceptions.md) §3, so vanishing of their sum gives separate vanishing. This proves the full statement under §1.

For clarity, with these inputs the remaining discrepancy in (2) of [`marked-exceptions.md`](marked-exceptions.md) has the explicit form
```math
\sum_{\ell\mid 3D b_0}\delta_{i,\ell}(n)\log\ell .
```
The integral geometry needed at these primes is different. In particular the preceding good-prime proof gives no vanishing at a division prime of $`B_D`$, at the ramified prime 3 or at the auxiliary split level. The projection onto $`f`$ through varying $`D`$ and the identification with a determinant of rational point heights also remain open.
