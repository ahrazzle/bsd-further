# Vanishing of the split bad-prime symbols

Use the notation and pairs of [`marked-norms.md`](marked-norms.md), and the local Néron symbols of [`marked-exceptions.md`](marked-exceptions.md). The split primes dividing $`3D b_0`$ are $`7`$ and the auxiliary primes of $`b_0`$. We prove, under the ordinary and integral inputs below, that at each such $`l`$
```math
I_v(Z_i(n),E_0)=0
                            \qquad(v\mid l,\ l\nmid n,\ i=1,2).    \tag{1}
```
The proof uses only good level and cyclic level $`l`$ at $`l`$, even for an auxiliary prime where the original quotient has split-Cartan level. We do not use or assume that the full split-Cartan curve has good reduction there.

## 1. The local assumptions

Use the principal auxiliary cover $`C`$ of [`marked-norms.md`](marked-norms.md), with the corresponding prime-to-$`l`$ markings. At $`l\mid b_0`$ also consider the intermediate curves with principal markings at the other three split primes, and one of the following local levels at $`l`$:
* full maximal compact, obtained by forgetting the marking at $`l`$,
* an Iwahori subgroup, obtained by marking just one of the two coordinate lines.

The Iwahori subgroup preserves the indicated line modulo $`l`$. These descriptions are for the congruence subgroups on the chosen connected complex components. The intermediate maps are the usual changes of level, algebraic after the corresponding fields of definition are included. At $`l=7`$ the original principal auxiliary curve itself has Iwahori level at $`l`$. Indeed $`K`$ splits there and $`\mathcal O_D`$ is the split Eichler order of level $`l`$, since $`l\parallel D`$. In the split coordinates it has integral diagonal entries, one off-diagonal entry divisible by $`l`$, and the other arbitrary integral.

The imported geometric hypotheses are the following.
* At full maximal level at $`l`$, use the good moduli description of [`marked-good.md`](marked-good.md) for the maximal order, with the stated markings at other primes. The ordinary split CM lift is canonical on the one-dimensional factor, and a prime-to-$`l`$ isogeny preserves this property.
* At cyclic level $`l`$ on the indicated fine covers, use the standard integral model with two smooth connected components intersecting at the supersingular points. The ordinary points are on the smooth parts of these components, distinguished by the connected or étale type of the marked subgroup in reduction. The forgetful map and the Atkin–Lehner map have the usual interpretations by forgetting or quotienting by the cyclic subgroup and marking the dual subgroup. Prime-to-$`l`$ changes of marking act on the model, preserving the two ordinary types. In particular the connectedness assertion applies with the other principal split markings and any fixed tame order level present.
* Use functoriality of the Néron symbols under finite maps of the generic curves, with absolute valuation normalization over extensions. We may compute at a further extension where the finite list of points splits, dividing lengths by its ramification index. Sections reducing in the ordinary locus are in the smooth part. Resolving nodes after a ramified extension changes no intersections there, and none of these sections meet inserted components.

Only these statements about the intermediate curves are required. In particular no regular model for the principal marking at the residue prime itself is needed. The intermediate curves have no elliptic stabilizers because of the remaining principal markings, by the integral trace test of [`marked-green.md`](marked-green.md) §3.

## 2. A projection to one-line levels

Fix one orientation of the split columns and write $`\mathcal D_i^{\mathfrak o}(n)`$ for the principal-cover divisor. Its relation to the oriented divisor on $`X`$ is (4) of [`marked-norms.md`](marked-norms.md). We may therefore test on $`C`$ with
```math
\tilde E=[\tilde x_0]-
                         \frac1{|\Delta|}\sum_{\delta\in\Delta}[\delta y],
                   \qquad\Delta=\Gamma_D/\Gamma.
```
Here $`\tilde x_0`$ is the chosen lift and $`y`$ is a general auxiliary point. As in [`marked-three-local.md`](marked-three-local.md) the pushforward of this test to $`X`$ gives the required symbol, by the independence of the base-fiber subtraction.

For $`l\mid b_0`$ the first column of every contributing matrix modulo $`l`$ is nonzero since $`l\nmid b_i n`$, where $`b_1=h,\ b_2=D`$. Hence its local weight is one of
```math
1-\mathbf1_{v_2=0}-l\mathbf1_{v_1=0},\qquad
      1-\mathbf1_{v_1=0}-l\mathbf1_{v_2=0}.                          \tag{2}
```
The constant summand is invariant under the full local group. Each indicator is invariant under the left subgroup preserving the corresponding coordinate line. All other weights are unchanged. Consequently the divisor on $`C`$ is a linear combination of pullbacks of three divisors on the intermediate curves in §1, one for each term of (2). Explicitly one takes the orbits of the norm set under the larger congruence group with that marking, using the corresponding local weight and the unchanged other weights. The pullback count is exact since the groups have no elliptic stabilizers and neither group contains the negative sign while principal markings remain at the other primes.

On each intermediate curve the weighted divisor has degree zero. In fact one can average over the full norm-one deck group at any one other auxiliary prime. The column is either zero, with zero weight, or is uniformly distributed over the nonzero columns, where the local weight sums to zero. This action is available independently of the subgroup at $`l`$ by strong approximation. At $`l=7`$ no decomposition is necessary, and the same averaging argument uses any of the four auxiliary primes.

By the projection formula it suffices to pair each of these degree-zero divisors against the pushforward of $`\tilde E`$. Its positive part is the marked CM point with the specified local line or with the local marking forgotten. Its subtraction is the normalized full fiber above a point on $`X_0`$, by the intermediate quotient description. The choice of the auxiliary point can be made separately for each divisor. Indeed every one of these source divisors pushes to zero on $`X_0`$ by averaging at a remaining split prime, so changing the base-fiber subtraction has zero Néron pairing.

## 3. The horizontal terms

First take $`l\mid b_0`$ and forget all local markings at $`l`$. Every point in each source divisor and the positive test point then represents an ordinary canonical lift. In fact the defining isogenies have degrees $`(b_i n)^2`$ prime to $`l`$, and the base CM object has split integral idempotents. The prime-to-$`l`$ isogeny transports the split divisible group and the resulting canonical lift.

If a source section and the positive test section on one of the intermediate curves meet, their images after forgetting the marking meet too. The isomorphism of the underlying ordinary objects with the remaining prime-to-$`l`$ markings lifts uniquely between canonical lifts. Thus the two points already agree on the characteristic-zero curve forgetting $`l`$. In the complex uniformization this says $`\gamma\alpha\in K^\times`$ for a determinant-one unit $`\gamma`$ satisfying all the remaining principal markings. Indeed the stabilizer of $`z_0`$ in the rational quaternion group is $`K^\times`$. At each remaining auxiliary place the first column of $`\alpha`$ is therefore on the first coordinate axis, since the element of $`K`$ is diagonal and $`\gamma`$ is one there. At least one of the two split factors of type $`(1-l'\mathbf1_{v_1=0})(1-\mathbf1_{v_2=0})`$ remains, giving weight zero. This contradiction proves that every contributing section avoids the positive test even in reduction.

For $`l=7`$, if $`l\nmid b_i`$, the previous argument applies upon forgetting the cyclic subgroup. All the principal auxiliary markings now remain. If $`l\mid b_i`$, then $`v_l(b_i)=1`$ and the local norm set belongs to $`j\mathcal O_{D,l}^{\times}`$, since the ideal there is $`j\mathcal O_{D,l}`$ and $`l\nmid n`$. This is the local Atkin–Lehner coset. In fact $`j`$ is antidiagonal with one off-diagonal entry of valuation one in the split coordinates and normalizes the local order. Removing this coset leaves the ordinary CM point with the same local marking type as the base point, up to prime-to-$`l`$ changes of marking and isogenies. To see this directly in the double quotient, after the local involution the component at $`l`$ is an order unit, which can be absorbed into the right level. The remaining adelic action is away from $`l`$. The prime-to-$`l`$ action preserves the marked line of the split CM object. Quotienting by that split cyclic subgroup gives the ordinary canonical lift of the opposite marked type. Thus the source sections and the positive test lie on opposite ordinary components. This proves disjointness in both cases at 7.

For the subtraction in the test choose a general local base point reducing in the ordinary locus away from the images of the finitely many source sections. This is possible over an unramified extension, with a further extension if needed to split the generic fiber. The maps on the good and cyclic-level models are compatible with the underlying ordinary objects, so these fibers have no horizontal intersection with the sources. One may also choose a point upstairs this way and average its deck orbit. This proves vanishing of all the horizontal contributions.

## 4. The vertical terms

Every source section on the intermediate curves reduces to an ordinary point. This holds even when the remaining local line is a noncanonical subgroup of the canonical lift, since the underlying ordinary object has not changed. In particular its reduction lies on a main component and not at an intersection of components. In the good case there is one component. In the cyclic case the connected and étale components are preserved under the deck action at any other auxiliary split prime. The zero-mean argument of §2 can therefore be applied to the coefficient total **on each component separately**. The intersection vector of the source closure with the special fiber components is zero. This remains true after extensions resolving the nodes since none of the source sections meet the inserted components. No vertical correction to the source is needed.

The geometric and vertical terms on the intermediate curves are both zero. The pullback decomposition and the generic projection formula now give zero on the principal cover for both orientations. Descending to $`X`$ by [`marked-norms.md`](marked-norms.md) (4) proves (1).

The use of a second split prime of each type is essential to the particular disjointness proof here. It keeps a vanishing weight at an unaffected place after a line at one auxiliary prime has been forgotten. No assertion about arbitrary indices divisible by $`l`$, or about collision lengths of different full-level lifts in a common residue disk, is required.
