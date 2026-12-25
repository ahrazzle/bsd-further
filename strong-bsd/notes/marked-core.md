# Scaling on the core of a division-prime cover

There is a way to handle the deep division order at 2 for the Fourier indices used by the finite projection, without calculating the integral model at full depth. The geometric input is a comparison of toric ranks of Jacobians. It forces exact scaling of the metric graph contribution when the CM supports lie in different residue disks of the maximal-level Mumford curve.

Use $`D=Nh`$ with $`N=19040`$ and $`h`$ an odd power of an inert prime away from $`3Nb_0`$. Keep the auxiliary principal level and the two weighted orientations of [`marked-norms.md`](marked-norms.md). We give the comparison under the precise curve and local-global inputs of §2. For $`m`$ odd and $`4m<h`$ it implies
```math
I_{v,5}(Z_{5,i}(4m),E_{0,5})
                   =4 I_{v,5}(Z_{5,i}(m),E_{0,5}),
                               \qquad v\mid2,\quad i=1,2 .         \tag{1}
```
The subscript 5 denotes the conductor exponent of 2 in $`D`$. The divisors and test are those of [`marked-exceptions.md`](marked-exceptions.md). The two finite counts $`L_{i,2}(4m),L_{i,2}(m)`$ are zero since both indices are below $`h`$. Consequently the full discrepancy at 2 disappears under the odd-index filter $`1-U_2^2/4`$ of [`marked-jumps.md`](marked-jumps.md) §5. A second application below treats an inert auxiliary prime power $`h=l^a`$ at its own division prime $`l`$.

## 1. A lemma on finite covers of metric graphs

Let $`f:Y\to X`$ be a finite map of degree $`d`$ of smooth proper connected curves over a nonarchimedean local field. Allow finite extensions for semistable models and use graph lengths in the valuation of the original field, thus dividing intersection lengths over extensions by the ramification index. Suppose $`X`$ has a core skeleton $`G`$ that is a finite connected graph with all vertices of valence at least three. Assume compatible semistable skeleta exist on which $`f`$ is a finite harmonic morphism of metric graphs of degree $`d`$, with the base skeleton containing $`G`$. Suppose the two curves have equal geometric toric ranks, or equivalently equal first Betti numbers of their semistable skeleta.

Then the inverse image of $`G`$ in the source skeleton is a single graph $`G'`$ mapped homeomorphically to $`G`$, with expansion factor $`d`$ on every edge. The complement of this graph in the source skeleton consists of trees attached at single points.

Indeed subdivide so that the inverse image is a graph and the map sends vertices to vertices. Write $`g=b_1(G)`$, $`c`$ for the number of connected components of the inverse image and $`g'`$ for its first Betti number. By harmonicity and positive local degree each point above a vertex has at least one direction above every incident direction. The same holds for a point above the interior of an edge. Thus
```math
2g'-2c=\sum_{w\in G'}(\operatorname{val}_{G'}w-2)
                     \ \ge\ \sum_{v\in G}(\operatorname{val}_G v-2)
                     =2g-2 ,
```
where sums run over the subdivided vertex sets. But $`g'\le g`$ and $`c\ge1`$. Equality forces $`c=1,\ g'=g`$, one point above every essential vertex, and equality of valences everywhere. In particular each incident direction has just one lift. The resulting local homeomorphism is one-to-one since an essential vertex has a single lift. All local degrees on the core must then be $`d`$, proving the length assertion. No additional cycle is possible.

Suppose $`Z,E`$ are degree-zero divisors on $`Y`$, and the images of their supports on $`X`$ occupy disjoint residue disks off $`G`$, in the sense that no connected component of the complement of $`G`$ contains images from both supports. Then
```math
I_Y(Z,E)=d^{-1} I_X(f_*Z,f_*E) .              \tag{2}
```
To verify this, enlarge the compatible skeleta if necessary to separate the finitely many marked points from the opposite support in the regular models. On such models there are no horizontal intersections between the two supports. The vertical term is the metric graph pairing on their retractions, given by solving the graph Laplacian against the signed source vector. This is the usual intersection-matrix formula since the intersection matrix of a regular semistable fiber is the negative graph Laplacian. Inserting degree-two vertices with the specified lengths leaves this pairing unchanged.

Every tree attached to a core on either side receives points from at most one support. For the source this follows because a component off $`G'`$ maps into a component off $`G`$. Contracting such a tree to its attachment point leaves the pairing unchanged. For example a tree containing only test points has constant source potential along it, and a tree containing only source points can be treated by symmetry. Both pairings therefore reduce to core pairings, with the two pairs of retracted divisors identified by pushforward. Since every source length is the corresponding base length divided by $`d`$, the potential differences and the pairing scale by $`d^{-1}`$. This proves (2).

## 2. Curves and geometric inputs

More generally let $`p`$ be an inert division prime of $`D`$ of odd exponent $`a`$, either $`p=2,\ a=5`$, or $`h=p^a`$ an auxiliary prime power. Put $`D_1=D/p^{a-1}`$. For positive odd $`s\le a`$, set
```math
D_s=p^{s-1}D_1,\qquad j_s=p^{(s-1)/2}j_1,\quad j_1^2=D_1,
             \qquad \mathcal O_s=\mathcal O+\mathcal O j_s.
```
These are orders in the same indefinite quaternion algebra. Use the principal auxiliary subgroup $`\Gamma_s`$ of norm-one units of $`\mathcal O_s`$ reducing to one at $`b_0`$, with complex curve $`C_s=\Gamma_s\backslash\mathbb H`$. Let $`X_s`$ denote the diagonal split-Cartan quotient as in [`marked-norms.md`](marked-norms.md). The pairs specifying $`D_s=A_s h_s`$ are
```math
(A_s,h_s)=(N/p^{a-s},h)\quad(p=2),\qquad
       (A_s,h_s)=(N,p^s)\quad(p\mid h).
```
The good-level definitions of the norm sets and orientations apply unchanged. All orders outside $`p`$ are identical, since the scaling of $`j_s`$ there is a unit. In particular the two split column zero tests are unaffected.

The level maps $`C_s\to C_t`$ for odd $`s\ge t`$ have degree $`p^{s-t}`$. Indeed the units locally at $`p`$ are the elements
```math
u+c\,p^{(s-1)/2}j_1,\qquad u\in\mathcal O_{K,p}^\times,\quad
                                     c\in\mathcal O_{K,p}.
```
The norm valuation of a sum is the minimum of the even and odd norm valuations of its two coordinates. The unit norm map is onto $`\mathbb Z_p^\times`$ by the unramified quadratic subring. The index of the local unit groups is therefore also the index of the norm-one unit groups, namely $`p^{s-t}`$, by the additive volume ratio on the second coordinate. Strong approximation gives the global index for the principal groups. The maps of the smooth curves over characteristic zero are unramified since the principal groups contain no elliptic elements. The split deck groups are identified under reduction, by strong approximation at $`b_0`$.

We state the geometric inputs precisely.

* Use the canonical curves and finite changes of level as in [`marked-norms.md`](marked-norms.md), also at the principal auxiliary sublevel. A connected principal component can be taken over an unramified extension at $`p`$, since the reduced norm level is imposed away from $`p`$. For the maximal local level $`C_1`$ use the Čerednik–Drinfeld uniformization with the CM and height conventions of [`marked-division.md`](marked-division.md) §1, replacing the auxiliary diagonal markings by principal ones. In this case the arithmetic action on the tree has trivial vertex stabilizers and no inversions. Indeed a vertex stabilizer, with its height fixed, has norm one and is finite in the definite comparison algebra. Its integral trace is congruent to 2 modulo the principal split level and has absolute value at most 2. The only possibility is the identity. Fixing the height also forces determinant of valuation zero, so colors are preserved. Thus the geometric skeleton of $`C_1`$ is the finite quotient of the tree with all vertices of valence $`p+1`$. This argument applies at 2 since the principal marking removes all stabilizers.
* Use the usual existence theorem for simultaneous semistable skeleta of a finite morphism of smooth proper nonarchimedean curves, with the induced finite harmonic morphism and compatibility of retractions. The required version allows enlargement of a prescribed target skeleton by subdivisions and attached trees, and inclusion of the finitely many marked points by separating their residue disks. This is the compatible-skeleta theorem of Amini, Baker, Brugallé and Rabinoff or its equivalent semistable-model formulation. Only the finite graph part is needed after making the marked points disjoint in reduction. Apply it over a completed algebraic closure, or on sufficiently extended semistable models with the absolute lengths of §1.
* Use the monodromy-rank description of the geometric toric rank of a curve with potentially semistable reduction, and local-global compatibility for the first cohomology of quaternionic Shimura curves. In detail, on the full finite-level curve, with all geometric connected components included, use the weight-two cuspidal decomposition with the two-dimensional Weil–Deligne parameters of the Jacquet–Langlands transfers, with multiplicity given by the finite-level invariants. A Tate normalization has no effect on the rank of the monodromy operator. At the division prime the one-dimensional representations of the local multiplicative group are characters of the reduced norm and transfer to twists of Steinberg, of monodromy rank one. The other irreducible representations transfer to supercuspidal representations, of monodromy rank zero. The equality of this total monodromy rank and the sum of the first Betti numbers of the geometric semistable skeleta is the usual semistable curve monodromy theorem.

The last input must include the deep compact open at 2. No assertion of tame reduction of the deeper order is being used. Here is why it gives exactly the needed equality of toric ranks. A character of the reduced norm has invariants at the indicated order unit group precisely when the character is unramified, since the norm of the unit group is all of $`\mathbb Z_p^\times`$. In that case its invariant space has dimension one at **every** level under consideration. The levels away from $`p`$ are unchanged. Thus the full monodromy ranks coincide. The reduced-norm component groups are also unchanged, and their components are geometrically conjugate, by the component reciprocity description for these canonical curves. Consequently the toric ranks agree on the individual connected components. Equivalently one can use that toric rank cannot decrease under a finite cover by the harmonic graph inequality of §1, so equality of the sums and the bijection of components suffice.

These are explicit imported inputs. The proof uses no description of the individual components in a stable model of the deep tower.

## 3. The divisors across levels

Write $`\mathcal D_{s,i}^{\mathfrak o}(m)`$ for the divisor on $`C_s`$ for one choice of split columns, and $`Z_{s,i}(m)`$ for the sum of orientations on $`X_s`$. Write $`q_{st}:C_s\to C_t`$ for the level map. When $`p\nmid m`$,
```math
q_{st*}\mathcal D_{s,i}^{\mathfrak o}(m)
                       =\mathcal D_{t,i}^{\mathfrak o}(m).           \tag{3}
```
For an explicit verification put $`b_{s,1}=h_s,\ b_{s,2}=D_s`$. Locally at $`p`$ either $`b_{s,i}`$ is a unit at every level, or $`v_p(b_{s,i})=s`$ at every level. In the unit case the elements of the norm set at $`p`$ are units of $`\mathcal O_s`$ there. In the second case $`b_{s,i}\mathcal O+\mathcal O j_s`$ locally equals $`j_s\mathcal O_s`$, and the elements in the norm set locally belong to $`j_s\mathcal O_s^\times`$, with $`j_s`$ normalizing the order.

In the unit case map an element $`\alpha`$ to itself. In the other case divide it by the rational scalar $`p^{(s-t)/2}`$, so the norm becomes $`b_{t,i} m`$. In both cases its image lies in the correct lattice at level $`t`$, with unchanged point and split weight. For every lower-level element, after reversing the scalar adjustment, the $`p`$-condition on the higher-level lattice can be attained by a left norm-one unit of the lower level, since the norm maps of the unit groups are onto and $`j_t`$ normalizes the lower order. This is an open condition, so choose the left multiplier in $`\Gamma_t`$ by strong approximation. Two higher-level elements identified in this way differ by $`\Gamma_s`$, since their quotient is a unit of the higher order locally at $`p`$ in either of the two cases. This proves the bijection of element orbits, hence (3) including point multiplicities.

When $`s\ge3`$ there is also a pullback formula
```math
\mathcal D_{s,i}^{\mathfrak o}(p^2 m)
                   =q_{s,s-2}^*\mathcal D_{s-2,i}^{\mathfrak o}(m)
                                                  \quad(p\nmid m). \tag{4}
```
Indeed in the unit case the elements locally at $`p`$ of norm valuation two in $`\mathcal O_s`$ are exactly $`p\mathcal O_{s-2}^\times`$. This follows from the minimum of the valuations. The scalar-coordinate valuation must be one because the other norm valuation is at least $`s`$. In the other case factor out $`j_s=p j_{s-2}`$ first. Thus the entire higher-level element set at $`p^2 m`$ is the lower-level element set at $`m`$ multiplied by $`p`$ or $`p^2`$, respectively. These scalar relations preserve integrality and the split tests at all other primes. The orbit sets now use $`\Gamma_s`$ instead of $`\Gamma_{s-2}`$, giving the full pullback. As the principal groups act freely there is no elliptic ramification in (4).

## 4. Separation of residue disks at the bottom

Use $`p\nmid m`$. We claim that the nonzero-weight supports from (3) at $`C_1`$ specialize to original vertices **different** from that of the base CM point $`\tilde x_{0,1}`$ in the following two cases.
* $`p=2,\ m<h`$,
* $`p\mid h`$, with no size restriction on $`m`$.

In fact the second case has $`p\mid b_{1,i}`$ for both $`i`$, so the height parity at the standard vertex is different, as in [`marked-division.md`](marked-division.md) §2. The same applies to $`p=2,\ i=2`$. The only remaining case is $`p=2,\ i=1`$, where $`b_{1,1}=h`$ is odd. If the two vertices agree, the argument of (2)–(3) of [`marked-division.md`](marked-division.md) gives an integral definite quaternion of norm $`h m`$ in $`h\mathcal O+\mathcal O J`$, $`J^2=-D_1/2`$, with the same split weight. This uses just the away cosets and the vertex condition, so it also works with principal marking and at 2. In coordinates one obtains
```math
h\,\mathrm N(x)+(N/32)\mathrm N(y)=m .
```
For $`m<h`$ one has $`x=0`$, giving zero split weight. This proves the claim, which excludes even a common vertex for these supports. The same holds for the conjugate orientation.

We explain the finite-place tests on the covers. On $`C_s`$ take $`\tilde E_s=[\tilde x_{0,s}]`$ minus the average over the split deck group of an auxiliary point, so that pushforward to $`X_s`$ gives the normalized base-fiber subtraction of [`marked-exceptions.md`](marked-exceptions.md) §1. For any finite list of the indicated indices choose the auxiliary points compatibly from the highest cover. On $`C_1`$ choose a residue disk whose full split deck orbit avoids the images of all the supports and their residue disks. There are infinitely many residue directions over the algebraic closure at a component, and only finitely many to avoid. Lift a point in the chosen disk to the top cover. All choices may be made over finite extensions, with valuations and symbols normalized over the original local field, or by averaging conjugates. The split deck groups on the principal curves are identified by the level maps. Thus $`q_{st*}\tilde E_s=\tilde E_t`$, and the disjointness hypothesis of (2) holds on $`C_1`$ for the pairs from (3) and these tests.

Now apply (2) to $`C_s\to C_1`$. The base Mumford graph is $`(p+1)`$-regular and the equal-rank argument of §2 applies. Passing from the principal covers to $`X_s`$ uses the projection formula for the Néron symbols and the relation of [`marked-norms.md`](marked-norms.md) (4) for each orientation. The factor two is identical at every level. By (3) we obtain
```math
I_{v,s}(Z_{s,i}(m),E_{0,s})
               =p^{1-s} I_{v,1}(Z_{1,i}(m),E_{0,1})                \tag{5}
```
under the stated conditions on $`m`$. By (4) and the projection formula, independently of the metric argument,
```math
I_{v,s}(Z_{s,i}(p^2 m),E_{0,s})
                         =I_{v,s-2}(Z_{s-2,i}(m),E_{0,s-2})
                                     \quad(s\ge3).                 \tag{6}
```
Equations (5) and (6) give (1). In fact the symbol relation there already holds at $`m<h`$, but $`4m<h`$ guarantees that both finite counts vanish.

For $`p=2`$, choose the realization of $`\mathcal T`$ using odd indices followed by $`1-U_2^2/4`$ in [`marked-jumps.md`](marked-jumps.md) §5. Once $`h`$ exceeds the enlarged finite bound all the indices in that realization satisfy (1), and hence its value on $`\delta_{i,2}`$ is zero. This conclusion uses the full corrected intersection symbol. It is independent of the individual local lengths on a stable model of $`C_5`$.

## 5. The auxiliary prime powers

For $`h=p^a`$ the second case of §4 shows that $`I_{v,a}`$ is $`p^{1-a}`$ times its maximal-order value for all $`p\nmid m`$. The two finite counts at $`p`$ are zero at every one of these indices since $`p\mid h_s,\ p\mid D_s`$. At the bottom one can use (1) of [`marked-division.md`](marked-division.md), under its stated hypotheses. Thus
```math
I_{v,a}(Z_{a,i}(m),E_{0,a})
                      =\frac{18 p^{1-a}}{\log p}\,
                                   U_{1,i}^{\rm old,p}(m),
                         \qquad p\nmid m .                          \tag{7}
```
Here $`U_{1,i}`$ is the complete projection for $`h_1=p`$.

For clarity, the factor on the right of (7) also occurs in the analytic odd-gap projection at exponent $`a`$. In the notation of (3)–(5) of [`marked-local.md`](marked-local.md) the $`p^s`$ in these products is always on the holomorphic theta factor. For the placement on the second factor the $`I^*`$ trace therefore has only $`p^{-1} I U_{s-2,i}`$, and the $`K^*`$ trace has an additional multiple of a holomorphic product times $`\log p`$. In (4) of that note the two terms with outer $`K`$ or $`I K`$ have zero coefficient at $`m`$ prime to $`p`$. The remaining term, after keeping just the opposite conductor parity, is $`p^{-2}`$ times the projection at $`s-2`$. If the holomorphic $`p^s`$-factor is written first, the same argument follows by commuting the two factors before tracing. Iteration gives $`p^{1-a} U_{1,i}^{\rm old,p}(m)`$. This explains the scaling at the analytic level without taking any local limit in the order exponent.

The pointwise scaling uses separation of the projected supports on the bottom skeleton. It does not assert such a rule for pairs lying in a common residue disk. The proof also leaves the non-division primes to their own local comparisons and does not identify the global series with a rational regulator.
