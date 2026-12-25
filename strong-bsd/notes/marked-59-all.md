# All moving levels in the discriminant minus 59 formula

We extend [`marked-59.md`](marked-59.md) (2) to the finitely many small moving levels, with a finite holomorphic correction at 2. At 59 a difference of two intersections cancels the unknown depth of the CM lifting problem. At 2, the symmetry of a rooted tree in the local division cover forces the discrepancy to have even conductor exponent. This determines it by the old projection on the analytic side. The result is conditional on the specific local inputs in §§3–5 and the previous analytic and global inputs. The proof does not assume a local intersection formula on a deep cover.

Keep all notation, fields, test coefficients and height conventions of [`marked-59.md`](marked-59.md). In particular $`d=59`$, $`N=2^5M`$, $`M=5\cdot7\cdot17`$, $`H_h`$ is the sum of two projected products and $`\mathcal H_h`$ the sum of two absolute height pairings. Let
```math
Z^1_{a,h}=(V_hX_0)\mathcal B V_{M2^a}\theta,\qquad
        R_h=S(1-U_d)(Z^1_{4,h}-Z^1_{2,h}).
```
The $`Z^1_{a,h}`$ in this notation are holomorphic products, distinct from the CM divisors $`Z_i(n)`$. The coefficient test $`S`$ is that of [`marked-59.md`](marked-59.md) (1).

**Conditional comparison.** For every $`h=l^u\in\mathcal I`$, including the powers $`h\le B`$,
```math
\boxed{\displaystyle
          \mathfrak t(H_h)=\tfrac12\mathfrak t(\mathcal H_h)
                                      +\log2\, R_h .}               \tag{1}
```
In particular $`R_h=0`$ for $`h>B`$. Consequently the real identity becomes
```math
\begin{aligned}
    -1554432\ \frac{L''(E,1)}{2\Omega_E}
      ={}& -\mathfrak t(g)+B_d
                +\log2\sum_{\substack{h\in\mathcal I\\h\le B}}\lambda_h R_h\\
         &-\lim_{Y\to\infty}\sum_{\substack{l^u\in\mathcal I\\l^u\le Y}}
                                   \log l\,\mathfrak t(\mathcal H_{l^u}).
 \end{aligned}                                                       \tag{2}
```
Every term on the first line on the right is a finite rational combination of products of two rational prime logarithms. The second line is an ordinary increasing-prime-power limit of global Jacobian pairings with explicit weights. The real-period normalization is unchanged. The remaining task of evaluating this expression by the two rational points on $`E`$ is not resolved by (1).

## 1. Local bookkeeping and the places already determined

Use the two CM label sums and the two orientations in [`marked-59.md`](marked-59.md) (10)–(11). One convenient convention in the proof is to calculate on the principal auxiliary component with a single orientation and to test against the three marked CM points minus the normalized split deck average of a subtraction divisor. The two signs are kept in the element count. The single-orientation principal divisor is twice the pullback of its diagonal-quotient divisor. Therefore the sum of the two orientations on the diagonal quotient is the **average** of the two principal calculations. The norm counts below are equal for the two orientations, since the specified prime of each auxiliary pair may be chosen either way in the ideal count. The field $`K`$ has just two units and the nine label pairs give a factor four in the norm counts.

We recall why the ideal-class change at a switch does not affect these counts even for small indices. In a definite comparison as in [`marked-59.md`](marked-59.md) §§6,8 the two coefficients of the definite quaternion have lattices $`I_{\eta/\tau}`$ and $`I_{\eta\tau}\mathfrak a`$ after the indicated factor $`b_i`$ has been removed from the first. Here $`\mathfrak a`$ has norm one, is independent of $`(\eta,\tau)`$, and encodes the opposite split valuations of the fixed comparison multipliers. In particular the class map (9) there followed by this fixed translation is still bijective. The local tests are the **relative** divisibility conditions in these two lattices, because (15) there applies before removing the comparison multipliers. Each resulting pair of integral ideals of prescribed norms and divisibilities is counted four times by (8) there. The same reasoning works with conditions on the valuation of the second coordinate at a nonsplit prime. The labels and $`\mathfrak a`$ have valuation zero at those primes.

For use below, we make explicit the converse in a local count at a fixed common test reduction. Start with an integral definite quaternion of the specified norm in these two lattices. Away from the local prime its cosets prescribe $`\xi`$ in [`marked-59.md`](marked-59.md) (10), with the principal split markings, by (15) there. At the local prime in each unit-norm case one chooses a unit of the level of that prescribed norm. All such choices are a single coset modulo the left norm-one units. When a maximal division vertex is being matched, require also the stated local matrix integrality in the definite algebra. The remaining local condition is the equality of reductions or common disk under consideration. In the moduli interpretation, a prime-to-characteristic lattice isogeny is invertible on the local divisible group. The prescribed definite element then yields an isomorphism on the reduction by the integral Tate and divisible-group criterion of [`marked-good.md`](marked-good.md) §1, composing with the inverse of that isogeny and the CM label quasi-isogenies. In the uniformization interpretation the corresponding condition is exactly the height and away-coset relation of [`marked-division.md`](marked-division.md) §2. Principal marking removes geometric stabilizers that might identify different lifts at a fixed test. This describes the match with multiplicity, including the two signs in the principal cosets. In these local counts the labels are units at the residue characteristic, so their auxiliary quasi-isogenies introduce no denominator there.

We need the discrepancy in [`marked-59.md`](marked-59.md) (14),
```math
4H_h^i(n)-2H(Z_i(n),E_0)=
                                      \sum_w\delta_{i,w}(n)\log w .
                                                                        \tag{3}
```
For the tested indices the following arguments work without $`n<h`$.
* Every good inert prime is prime to the index. Use the lifting argument of [`marked-good.md`](marked-good.md) §§2–4 with the preceding label count. The unramified supersingular lift has depth $`1+v_w(c)`$ for the anti-linear coefficient $`c`$. Thus the symbol is exactly $`L_{i,w}(n)`$. On the principal cover there is no stabilizer factor. Averaging the two principal orientations as above gives the stated count on the diagonal quotient. This invokes the good lifting input that was unnecessary for the short range of [`marked-59.md`](marked-59.md).
* At good split primes and at $`5,7,17`$ and the split auxiliary primes, the ordinary and deck arguments of [`marked-59.md`](marked-59.md) §6 already have no size restriction. At a good split prime dividing $`n`$ use the extended lattice isogeny on the underlying abelian schemes as there.
* At $`l\mid h`$, the tested indices are prime to $`l`$. Both rows have opposite color to the test at the maximal division level. The argument of [`marked-59.md`](marked-59.md) §7 already gives zero discrepancy after the test for all these indices, even when $`h\le B`$.

It remains to treat $`d`$ and 2. The same identity (3) and the analytic projections will also be used with $`N`$ replaced by $`M2^r`$, $`r=1,3`$. The proofs of [`marked-59.md`](marked-59.md) §§4–5 apply unchanged. All three odd exponents give the same local division set and leave the other prime factors and CM signs unchanged. No elliptic Rankin normalization is needed at the two smaller levels.

## 2. Eliminating the symbol at 59 by forgetting the cyclic line

Put $`p=d`$ in this section only, $`p\nmid m`$. Write $`X`$ for the diagonal quotient with the local Iwahori level at $`p`$, $`Y`$ for the quotient with maximal level there, and $`\rho:X\to Y`$ for the forgetful map. Let $`W`$ denote the local involution represented by the CM uniformizer $`\varpi=\sqrt{-p}`$, acting on the right. One may take it at all finite primes since it is a level unit away from $`p`$. Its square is central, and it fixes each $`x_\eta`$. Indeed it is then represented by the same rational $`K^\times`$ scalar on the left of the CM lift. It preserves each source divisor $`Z=Z_i(m)`$ by conjugating $`\xi`$ by $`\varpi`$ in (10) of [`marked-59.md`](marked-59.md), which normalizes the order and preserves all split tests. We may take the subtraction in $`E=E_0`$ invariant under $`W`$, by averaging at the unmarked level. Use disjoint supports throughout, choosing the auxiliary subtraction away from all the finitely many images. Forgetting the line does not create a generic intersection with a test CM point, by the same vanished split weight on a rational $`K`$-element as before.

On divisors put $`T=\rho^*\rho_*-1`$. The relevant Iwahori identity is
```math
Z_i(pm)=(W+WT+TW)Z_i(m).                   \tag{4}
```
For the local verification use upper-right entry divisible by $`p`$, and matrices of determinant of valuation one. There are two open types, one with the first diagonal entry a unit and one with the second a unit, and a third type with both diagonal entries divisible by $`p`$. In the third type the lower-left entry and the upper-right entry divided by $`p`$ are units, giving the unique normalizer coset $`W`$. The first two types have $`p`$ left cosets each. For instance when the first entry is a unit one clears the lower-left entry by a row operation, then the upper-right entry divided by $`p`$ modulo $`p`$ after normalizing the diagonal units gives $`p`$ choices. The other case follows by conjugating by $`W`$. They are exactly the two products by $`W`$ of the $`p`$ nonidentity cosets changing the line in $`\rho^*\rho_*-1`$, since multiplication by the normalizer exchanges the preserved and complementary local directions. Equivalently with $`W`$ represented by $`\left(\begin{smallmatrix}0&p\\1&0\end{smallmatrix}\right)`$ up to an Iwahori unit, multiplying a maximal unit outside the Iwahori on the two sides gives the two indicated diagonal-unit cases. These are the full $`2p+1`$ determinant-$`p`$ cosets, allowing the harmless determinant unit. At all other places use level units adjusting the norm by $`p`$, possible by unit norm surjectivity. Factoring the cosets in (10) at $`p\nmid m`$ therefore gives (4), with all away weights unchanged. The same identity follows on a fine component and then on the coarse curves with the usual pullback multiplicities.

Let $`I_X(m)=I_v(Z_i(m),E_0)`$, $`I_Y(m)=I_v(\rho_* Z_i(m),\rho_* E_0)`$ over the unique $`v\mid p`$. The projection formula, (4) and invariance of the two arguments give
```math
I_X(pm)-I_X(m)
                              =2\big(I_Y(m)-I_X(m)\big).            \tag{5}
```
We evaluate the right side using only the prime-to-$`p`$ isogenies at $`m`$.

Use the fine principal models above both curves. Pushforward of the principal source under forgetting the cyclic line gives twice the pullback of the corresponding pushforward on the diagonal quotient. This is the compatibility of the two independent changes of level. It also follows by summing the auxiliary deck orbit in a fiber, with multiplicity equal to the stabilizer order, since the deck groups for the principal-to-diagonal maps are the same with and without the line. Choose the test subtraction over the ordinary locus. It has zero intersection with the supersingular sources, and the vertical normalization used below gives zero on the main components.

The common test nodes in $`X`$ are exactly the common reductions in $`Y`$, since the supersingular height-two factor has a unique subgroup of order $`p`$ on the geometric special fiber. Denote by $`C_i(m)`$ the total weighted count including the three targets on the principal cover for one orientation. The local definite order at $`p`$ is maximal with generator $`J^2=-Nh`$, as in [`marked-59.md`](marked-59.md) §6. At norm $`b_i m`$ every element in this order is a unit at $`p`$. The prescribed Iwahori unit coset is unique on the source side. The count of §1 therefore gives
```math
C_i(m)=4\Theta_h^i(m).                   \tag{6}
```
The two orientations have equal count.

For a common node the horizontal intersection length on the underlying smooth model is exactly one more than on the resolved cyclic model. Indeed over the completed maximal unramified extension of $`K_v`$ all the indicated sections at $`m`$ are defined since the CM labels and isogenies are prime to $`p`$. Before resolution the equation is $`xy=-\varpi^2`$ and both coordinates have valuation one. A parameter of the underlying object has nonzero differential on one branch and zero differential on the other by the branch-map input of [`marked-three-local.md`](marked-three-local.md) §1 at $`p`$. Name the first variable $`x`$. The two $`y`$-coordinates differ to exactly the same valuation as the two $`x`$-coordinates, by the product equation. Thus the difference of the underlying parameters has precisely the valuation of the difference of the $`x`$'s. After resolution the parameter is $`x/\varpi`$, decreasing that length by one. No absolute lifting-depth formula is needed.

For the vertical term the underlying smooth model has zero correction. On the cyclic model each source retracts to an inserted midpoint component. The coefficients of the correction on the two main components may be taken to be zero, and those on the midpoint components are half the respective source weights by their self-intersection $`-2`$ and the total source degree zero. This gives $`C_i(m)/2`$ against the test. Consequently $`I_Y(m)-I_X(m)=C_i(m)/2`$, with the same value after the orientation average.

The finite norm counts satisfy the matching identity
```math
L_{i,p}(pm)-L_{i,p}(m)=C_i(m).                 \tag{7}
```
For example in the first row the count at $`pm`$ has $`h\mathrm N(x)+Np\mathrm N(y)=pm`$. Write $`x=\varpi x'`$ and divide by $`p`$, leaving $`h\mathrm N(x')+N\mathrm N(y)=m`$ with weight $`1+v_\varpi(y)`$. The count at $`m`$ rewrites on this same equation by replacing its $`y`$ by $`\varpi y`$, with weight $`v_\varpi(y)`$ in the new coordinate, zero when $`y`$ is a unit. In the second row do the same with $`y`$ in the first term and $`x`$ in the second. The uniformizer is a unit at every split test. This proves (7). By (5)–(7) and the residue degree one,
```math
(1-U_d)\delta_{i,d}(m)=0.                  \tag{8}
```
In particular the new use of $`U_d`$ does not require evaluating a quasi-canonical horizontal length at $`pm`$.

## 3. The local inputs for the division tower at 2

Put $`r=2s+1\in\{1,3,5\}`$, $`D_r=M2^r h`$. Use the one algebra with generators $`j_r=2^s j_1,\ j_1^2=2Mh`$. At 2 the orders are
```math
\mathcal R_s=\mathcal O_{K,2}+2^s\mathcal O_{K,2} j_1
                               \subset\mathcal R_0 ,
```
with $`\mathcal R_0`$ the maximal division order. We use the principal marked curves first. The component maps to the bottom have degrees $`2^{2s}`$, and by [`marked-core.md`](marked-core.md) §§1–2 the preimage of the bottom Mumford core is a single homeomorphic core with lengths divided by $`2^{2s}`$. This uses compatible semistable skeleta and the monodromy-rank comparison at these compact opens. The remaining graph branches are trees, allowing positive-genus vertices.

We need the following additional generic-fiber form of the Drinfeld tower with its local actions. We state it as an input, including the compatibility of the CM marking. For the classical frameworks see J.-F. Boutot and H. Carayol, *Uniformisation p-adique des courbes de Shimura, les théorèmes de Čerednik et de Drinfeld*, Astérisque **196–197** (1991), and V. G. Drinfeld, *Coverings of p-adic symmetric domains*, Functional Analysis and Its Applications **10** (1976). The precise combined form with the dyadic order and the chosen CM lifts has not been checked here from the original sources.

* On the bottom principal component take the uniformization at 2 of [`marked-division.md`](marked-division.md) §1 with the definite algebra $`K+KJ,\ J^2=-Mh`$. At 2 identify its maximal matrix order with the integral endomorphisms of $`\mathcal O_{K,2}`$, with $`J`$ acting by a unit times conjugation. The local CM lift $`z`$ has nonrational reduction on the standard vertex, and is fixed by the unramified torus. Use the height-zero chart there. After passing to a completed algebraic closure, the star of that vertex and the residue disks in it are taken before any stabilizer quotient on the principal cover. The vertex stabilizer with its away marking is trivial by [`marked-core.md`](marked-core.md) §2.
* Use the finite étale generic division tower above this chart with quotient level $`\mathcal R_s^\times`$. The framing action of the height-preserving group $`\operatorname{GL}_2(\mathbb Z_2)`$ at the standard vertex lifts the fractional linear action, commutes with the division-level action and is compatible with the global level maps on the slices with specified away markings. In particular it acts on the lifted star over the standard vertex and carries the preimage of each bottom residue disk to that of its image. We require this action on the **local** charts, not an action of the entire matrix group on the compact global curve.
* Require the lift $`\tilde z_s`$ of the CM test with identity division marking to be fixed by $`\mathcal O_{K,2}^\times`$ on the framing side. In the CM interpretation a torus unit acts on the lift through the corresponding CM unit on the division marking, absorbed in $`\mathcal R_s^\times`$. The three labels have component one at 2. For row 1 and odd $`m`$, the local unit of a source in (10) of [`marked-59.md`](marked-59.md) lies in $`\mathcal R_s^\times`$. Thus in a chart matched by the definite rational element $`\beta`$ the pinned source lift is $`\beta_2\tilde z_s`$. This is the local CM and level compatibility needed beyond the maximal-order formula. The opposite-color row 2 only uses the bottom chart and the level map.
* The inverse image of the root vertex in this lifted chart is the single root from the core comparison. Over a bottom complementary disk with this root adjoined we use the rooted paths in the Berkovich curve. Equivalently one can work on finite semistable skeleta enlarged to separate the finitely many marked points. The absence of additional cycles follows from the core comparison. The metric is normalized by $`v_2(2)=1`$. Analytic isomorphisms of these rooted domains preserve common path lengths. This is the usual metric of semistable skeleta, equivalently given on an annulus by its valuation modulus. The local chart uses the full preimage over that bottom disk. The trivial bottom vertex stabilizer ensures that no further arithmetic orbit identification of a local sheet is involved.

The following calculation only uses these generic-fiber properties and the core comparison. In particular it does not assume explicit stable equations for the higher covers.

## 4. A radial intersection calculation at 2

Let $`F=K_2,\ \mathcal O_F=\mathcal O_{K,2}`$ and use the matrix group at the standard vertex of §3. Its subgroup preserving the nonrational residue disk of $`z`$ is
```math
G_1=\{a+cJ:\ a\in\mathcal O_F^\times,\
                                         c\in 2\mathcal O_F\}.
```
Indeed over $`\mathbb F_4`$ the two integral eigenlines of $`\mathcal O_F`$ are distinct and exchanged by $`J`$. Write $`G_t`$ for the same condition with $`c\in 2^t\mathcal O_F`$, $`t\ge1`$. With the root of §3 let $`b_s(g)`$ be the length of the initial common path of $`\tilde z_s`$ and $`g\tilde z_s`$ from that root for $`g\in G_1`$. Assign value infinity at a coincident point. This path length is the tree contribution to the corrected intersection after retracting both points to the core. To see this on a regular model separate the marked points by enlarging the skeleton. The potential for a unit source on a tree relative to its root has slope one on the path from the root to the source and zero off it. This follows by the graph Laplacian equation, or by summing the source strengths downstream across each edge. Its value at the test is the indicated common length. The same calculation is linear for signed divisors after adding the core pairing. It does not require the source itself to have degree zero on each attached tree.

**Radial lemma.** For $`g=a+cJ\in G_1,\ c\ne0`$, $`b_s(g)`$ depends only on $`t=v_2(c)`$. Denote it by $`b_s(t)`$. Moreover $`b_s(t)-t`$ is a rational constant for all sufficiently large integers $`t`$. At the bottom $`b_0(t)=t`$.

For a fixed real $`u\ge0`$ the set of $`g\in G_1`$ with $`b_s(g)\ge u`$ is a closed subgroup containing $`\mathcal O_F^\times`$. Indeed it is the stabilizer of the point at distance $`u`$ on the path from the root to $`\tilde z_s`$, by the isometric action, and the torus fixes the entire path. Use here the continuous tower action on the analytic chart. The assertion for all $`u`$ can equivalently be tested at rational distances using open residue balls.

A closed subgroup containing this torus and a single element with $`v_2(c)=t`$ contains $`G_t`$. Multiply on the left by a torus unit to reach $`1+2^t v J`$, $`v\in\mathcal O_F^\times`$. Conjugation by $`w\in\mathcal O_F^\times`$ acts on the anti-linear coefficient by $`w/\bar w`$, which ranges over all nonzero residues of $`\mathbb F_4`$. Squaring gives
```math
(1+2^t v J)^2
             =1+2^{2t}\mathrm N(v)J^2+2^{t+1}vJ .
```
The scalar is a unit, so one obtains an element of exact next depth as well. By induction one gets elements of every deeper exact depth and every nonzero leading residue there. To approximate a desired element of $`G_t`$, match its scalar unit and its first anti-linear digit. After dividing, the remaining error is in $`G_{t+1}`$, by multiplying the two expressions $`a+cJ`$ modulo $`2^{t+1}`$. Repeat, matching also the scalar unit at every stage so the residual product tends to one. More explicitly for a normalized $`1+2^t v'J`$ choose an approximant $`1+2^t vJ`$ with $`v'\equiv v\bmod2`$. Their quotient is one modulo $`2^{t+1}`$, with scalar a unit, and can be normalized again by that scalar. Closedness proves the claim. Hence two elements at the same exact depth satisfy the same length tests. This proves radiality.

At the bottom the coordinate transverse to the CM eigenline differs from its value at $`z`$ by a unit times the anti-linear coefficient, as in [`marked-division.md`](marked-division.md) §2. Thus $`b_0(t)=t`$. At any depth normalize the element by a left torus unit as above. The normalized elements tend uniformly to the identity as $`t\to\infty`$, and $`g\tilde z_s`$ therefore tends to $`\tilde z_s`$. Near this classical point the finite étale map has an invertible analytic coordinate with nonzero linear term. Choose a fixed sufficiently small open disk about it on which the map is an isomorphism onto a disk at $`z`$. On this disk the valuation distances from the center differ by the valuation of the linear coefficient, since that term dominates all higher terms after shrinking. The two root paths to the boundaries of these fixed disks contribute fixed lengths. This proves eventual constancy of $`b_s(t)-t`$. The lengths are rational in the chosen units, either by semistable models over finite extensions for algebraic points or by taking disk boundaries of radii in $`|\mathbb C_2^\times|`$ and using the resulting rational valuation lengths. This finishes the proof of the lemma.

### The resulting Hecke spectrum

For $`m`$ odd and $`r=2s+1`$ use the absolute symbol $`I_{r,i}(m)`$ at 2 for the divisors at parameter $`D_r`$. Let $`V_i(m)`$ be the pairing of the two retracted divisors on the bottom core. It can be computed using the principal cover and the orientation average. Choose the test subtraction compatibly with the level maps, avoiding the finitely many occupied disks on each finite list. In the core calculation its retraction may be fixed on a chosen vertex and averaged over the split deck group. Unused residue directions exist there after a finite extension. The symbols are independent of the choice as before.

The source divisors and tests push forward unchanged from the deeper levels to the bottom at $`m`$ odd. Thus the core contribution is $`2^{1-r}V_i(m)`$. The second row has the opposite bottom vertex color, so has no extra tree term, and $`L_{2,2}(m)=0`$. In the first row, a common disk at the bottom is counted in the definite algebra by
```math
\beta=h x+cJ,\qquad
                       h\mathrm N(x)+M\mathrm N(c)=m,\qquad
                                            t=v_2(c)\ge1.           \tag{9}
```
Use the norm-one fractional ideals and weights of §1. The element at the local prime in the source lattice is a unit of the deeper order at the prescribed norm. The away conditions and the common disk give exactly the matches in (9). This uses the maximal-order uniformization even when computing a higher symbol, because of the pushforward bijection. All lifts have the identity local level coset of §3. By the radial lemma their additional lengths are $`b_s(t)`$. Terms with $`c=0`$ have zero weight.

The corresponding finite count $`L_{1,2}(m)`$ at exponent $`r`$ uses on this same list the length
```math
(t-s)_+=\max(0,t-s).
```
Indeed writing $`c=2^{s+1}y`$ gives exactly the finite equation with $`M2^{r+1}\mathrm N(y)`$ and the length $`1+v_2(y)`$. Hence the difference between symbol and finite count in row 1 is
```math
2^{1-r}V_1(m)
                  +\sum_{\beta\text{ in }(9)}
                       W(\beta)\big(b_s(t)-(t-s)_+\big),            \tag{10}
```
where the sum notation includes the labels and orientation average. The same formula in row 2 has just $`2^{1-r}V_2(m)`$.

By eventual constancy the parenthesis in (10) is a **finite** rational linear combination of $`\mathbf1_{t\ge j}`$, $`j\ge1`$. For each threshold the weighted count is $`4 Z^1_{2j,h}(m)`$, by substituting $`c=2^j y`$ into (9) and using the class-pair count. The holomorphic theta product $`Z^1_{2j,h}`$ has only systems of even conductor exponent at 2. This is the central odd-gap vanishing of [`marked-spectrum.md`](marked-spectrum.md) §4 at level exponent $`2j`$, with $`h`$ and all other factors prime to 2. Its proof traces the dilated weight-one factor by two steps, using the zero at the inert prime in the one-step coefficient. It works for every indicated $`j`$, including when the level is larger than the original one.

Finally the core functional $`V_i(m)`$ has unramified spectrum at 2 on a good Hecke orbit. Indeed the specialization vector on the original vertices is in the two definite vertex spaces of [`marked-division.md`](marked-division.md) §3 with full local matrix unit level. The core pairing against the fixed retracted test is a rational linear functional of that vector. At 2 use the full union of principal auxiliary components before projecting to the indicated component, so good Hecke actions are the full double-coset actions on the vertex spaces. Pullback from the diagonal markings commutes with these good correspondences by independence of the levels. The principal action has no vertex stabilizers. Equivalently the deck-invariant vector is obtained by summing over the marked lifts with the usual stabilizer multiplicities. The resulting functional on this fixed finite space has only systems unramified at 2, including possible norm characters.

We conclude that on every good Hecke orbit with odd starting index the discrepancy $`\delta_{i,2}`$ in (3) at exponent $`r`$ belongs entirely to systems of **even** 2-conductor exponent or to norm characters. This conclusion uses no proposed numerical values of $`b_s(1),b_s(2),\ldots`$ at the deep levels.

## 5. Separating the Jacobian and evaluating the even projection

The differential systems of the diagonal-quotient Jacobian have **odd** conductor exponent at 2. Here is a proof with its local representation input. At this division prime the local compact open contains $`\mathcal O_{K,2}^\times`$. The central character is trivial at diagonal level, so an invariant vector of the quaternionic representation is fixed by $`K_2^\times=2^\mathbb Z\mathcal O_{K,2}^\times`$. The same invariance yields a nonzero torus functional by averaging over the compact quotient by the center.

Use the Tunnell–Saito local dichotomy for a discrete-series transfer $`\pi`$ and its division counterpart, at the quadratic extension $`K_2/\mathbb Q_2`$ and trivial character. In the form needed here, the two torus Hom spaces have dimensions adding to one. See J. Tunnell, *Local ε-factors and characters of GL(2)*, Amer. J. Math. **105** (1983), and H. Saito, *On Tunnell's formula for characters of GL(2)*, Compositio Math. **85** (1993). We take the dichotomy in residue characteristic two as an imported theorem. If the split transfer had even conductor exponent $`e`$, the permutation-character calculation of [`marked-cartan.md`](marked-cartan.md) (3) gives a nonzero vector fixed by the nonsplit Cartan subgroup at depth $`e/2`$. This includes the depth-zero case by spherical invariance. Again it gives a torus functional, contradicting the dichotomy. This proves the asserted odd parity.

Write $`H_{r,h}^i`$ for the $`i`$-th analytic product projected at base dilation $`M2^r`$. Let $`J_r`$ be the entire projection to blocks of even 2-conductor exponent, with every old copy included. We have shown, for $`m`$ odd and $`r=1,3,5`$, that
```math
\delta_{i,2}(m)\log2
                                  =4 (J_r H_{r,h}^i)(m).           \tag{11}
```
To verify the equality, use a rational polynomial in Hecke operators away from all levels acting by one on the even systems and vertex norm characters and by zero on the odd systems in the combined finite spaces. Finiteness for the extra theta products follows from (10). Multiplicity one and the Hecke bound separating norm characters give the rational interpolation. Apply this polynomial on the odd good Hecke orbit to (3) at this exponent. It annihilates the Jacobian term by the parity just proved and fixes $`\delta_{i,2}`$ by §4. The analytic side becomes $`4J_r H_{r,h}^i`$, which has rational coefficients times $`\log2`$ by the odd-gap trace argument of [`marked-spectrum.md`](marked-spectrum.md) §4. Indeed one traces at 2 alone, removing two powers until the one-step derivative $`2\log2`$ or zero is reached. All theta products and induced old-space maps are rational. Independence of rational prime logarithms in the resulting finite relation gives (11). This argument allows starting indices divisible by any other fixed bad prime. The test $`S`$ need not contain this extra polynomial.

For $`0\le2j<r,\ m`$ odd the source divisor at $`2^{2j}m`$ is the pullback from exponent $`r-2j`$, as in [`marked-59.md`](marked-59.md) §7. This is an identity of divisors even when the bottom supports meet in a residue disk. By projection,
```math
I_{r,i}(2^{2j}m)=I_{r-2j,i}(m).
```
The finite counts at 2 have the same relation. In row 1 the term $`h\mathrm N(x)`$ forces $`2^j\mid x`$ in the fractional ideal, then one divides the equation by $`2^{2j}`$. The valuation weight on the other coordinate is unchanged. In row 2 the left side $`D_r\mathrm N(y)+2\mathrm N(x)`$ cannot have even valuation $`2j<r`$, so both counts vanish. Thus the same index rule holds on $`\delta_{i,2}`$.

It remains to evaluate the small number of old projections in (11). Write
```math
C_r(m)=\frac{(J_r(H^1_{r,h}+H^2_{r,h}))(m)}
                                           {2\log2}.
```
The two traces of [`marked-local.md`](marked-local.md) (3) and its old projection (4) give for $`r=3,5`$ and $`m`$ odd
```math
C_r(m)=\tfrac12 Z^1_{r-1,h}(m)
                                           +\tfrac14 C_{r-2}(m).    \tag{12}
```
In detail, all terms in the old projector with an outer normalized dilation $`2V_2`$ have zero coefficient at $`m`$, including the composition with an additional identity embedding. The remaining half-trace has the term $`2\log2\, Z^1_{r-1,h}`$ and the lower term $`\tfrac12 H_{r-2,h}`$. The first term lies entirely in even conductor by the same theta argument as before. This gives (12) without any restriction on $`m/h`$.

The tested combination at exponent five is therefore
```math
C_5(m)-\tfrac54 C_3(m)+\tfrac14 C_1(m)
                       =\tfrac12\big(Z^1_{4,h}(m)-Z^1_{2,h}(m)\big).
```
Multiply by $`2\log2`$, then apply $`S(1-U_d)`$. Equations (3), (8), (11), and the other local comparisons prove (1). The formula for the real scalar follows from [`marked-59.md`](marked-59.md) (3) and $`\lambda_{l^u}=-2\log l`$ on $`\mathcal I`$.

## 6. Status of the extension

The all-level comparison needs the local and global inputs of [`marked-59.md`](marked-59.md). In addition it uses the prime-to-characteristic deformation comparison at good inert primes, the two branch differentials for the fine cyclic model at 59, the division-level generic-fiber action and CM compatibility at 2 in §3, and the torus dichotomy at 2 in §5 with the newvector dimension formula of [`marked-cartan.md`](marked-cartan.md). It requires no explicit equations of the stable models at depths three and five at 2. The short-range calculation in [`marked-59.md`](marked-59.md) avoids these additions. In particular the radial argument is conditional on the lifted local action preserving the indicated CM marking and acting on the rooted chart just as specified above.

The conclusion removes all lower projected products from the real formula except the explicit finite logarithmic part. It supplies neither a rational-point calibration of the height sum nor a proof of its proportionality to the regulator.
