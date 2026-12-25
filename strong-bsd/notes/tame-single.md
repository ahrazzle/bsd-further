# One ramified prime and nontrivial Galois action on Sha

Let $`A/\mathbb Q`$ have rank $`r`$. Assume $`p\ge5`$, full residual image on $`V=A[p]`$, good reduction at $`p`$ with $`p\nmid\#A(\mathbb F_p)`$, and geometric component orders prime to $`p`$. Suppose
```math
X_0=\mathrm{Ш}(A/\mathbb Q)[p^\infty]
             \simeq\bigoplus_{i=1}^k\mathbb Z/p^{e_i},
                \qquad e_i>0,\qquad d=r+k .
```
Set $`S=\operatorname{Sel}_p(A/\mathbb Q)`$, of dimension $`d`$.

## 1. Statement

Fix $`a\ge1`$. For a positive-density set of primes $`q\equiv1\bmod p^a`$ with Frobenius $`-I`$ on $`V`$, let $`F_m`$ be the field of degree $`p^m`$ in $`\mathbb Q(\mu_q)`$, $`0\le m\le a`$. We may require a fixed finite set of primes, including $`p`$ and the bad primes, to split completely. At every layer the proposed conclusions are
```math
\begin{split}
   \operatorname{rank} A(F_m)&=r,\qquad
   [A(F_m):A(\mathbb Q)]\ \text{prime to }p,\\
   X_m=\mathrm{Ш}(A/F_m)[p^\infty]&\simeq
                           \bigoplus_i\mathbb Z/p^{e_i+m}.           \tag{1}
 \end{split}
```
The group formula in (1) is as abelian groups. The action can be nontrivial. If $`r=0,\ X_0\simeq(\mathbb Z/p)^2`$, we can specify **either** of two types for a generator $`\sigma`$ acting on $`X_a`$. It is $`1+pZ`$ with $`Z`$ invertible modulo $`p`$, and $`\bar Z`$ can have two distinct eigenvalues in $`\mathbb F_p`$ or irreducible quadratic characteristic polynomial there. Both types occur for positive-density sets. In particular the action is faithful.

The method uses a first-order pairing on the entire residual Selmer group, including its classes from Sha, and a presentation of the dual Selmer group. It does not require a leading-term formula. Compare the identical abstract groups with trivial action in the case of full inertia detectors alone in [`tame-lifting.md`](tame-lifting.md).

## 2. Integral complex

Take $`q`$ as supplied by [`tame-symmetric.md`](tame-symmetric.md), with a **nonsingular** matrix $`B`$ on $`S`$. If $`d=0`$ use the empty matrix. Take $`G=\operatorname{Gal}(F_a/\mathbb Q)`$, choose $`\sigma`$ so its image under the specified additive character is 1, and put
```math
R=\mathbb Z_p[G]=\mathbb Z_p[[Y]]/(\omega_a),\qquad
       Y=\sigma-1,\qquad \omega_m=(1+Y)^{p^m}-1 .
```
We use continuous Galois cochains and Poitou–Tate duality. We give the complex details to specify which modules are free and which base changes are required.

Use $`T=T_p A`$, with coefficient $`T\otimes R`$ on which Galois acts on $`T`$ and by the tautological character on $`R`$. Take the mapping fiber of global cochains together with local finite complexes mapping by restriction minus inclusion to full local cochains. Use a finite set containing $`p,q`$, all bad primes and infinity, with unramified conditions elsewhere.

* At $`p`$ the extension is split. Use the Kummer inclusion of $`A(\mathbb Q_p)^\wedge_p[-1]`$, tensored with $`R`$. The completion is free of rank one by good nonanomalous reduction and the formal logarithm. There are no local $`p`$-torsion points. Thus the complex has the correct reductions at every coefficient power, represented by compatible Kummer cocycles.
* At an old finite prime other than $`p`$, use unramified cochains. The group coefficients are split there by choice. Compact inertia invariants commute with reduction by the prime-to-$`p`$ geometric component assumption. Indeed inertia-invariant torsion lifts over the maximal unramified extension by divisibility of the connected subgroup at $`p`$. The unramified complex is a two-term free model, and the imposed condition on first cohomology is Kummer.
* At $`q`$ take the zero complex. In fact the full local complex is acyclic, first modulo the maximal ideal by the absence of invariants on $`V`$ and its dual and the local Euler characteristic, then by reduction through the finite coefficient filtrations. This remains true at all layers, since restriction to the totally ramified field does not change the residual Frobenius. The Tate term at the real place is zero for odd $`p`$.

We use the standard perfectness and derived coefficient change for global and full local Galois cochains of finite free compact coefficients over the complete local group ring. Here the residual groups are finite and bounded by cohomological dimension, and the continuous cochains reduce with free coefficient change. One construction uses finite free resolutions of the trivial module through the required degrees, or lifts a basis of the last residual cohomology and continues downwards by cones and derived completeness. The local conditions just specified are themselves perfect and have the stated base changes. No assertion that the group ring is regular is needed.

By Shapiro the quotient $`R/(\omega_m)`$ gives the corresponding complex over $`F_m`$. With the tautological twist the action under Shapiro is by the inverse group convention. At the residue field the complex has cohomology $`S,S^\vee`$ in degrees one and two only. Indeed the local degree-zero maps impose no extra kernel or cokernel in degree one. Outside $`q`$ the invariant modules map isomorphically in degree zero, and at $`q`$ both are zero. The finite conditions are self-dual. Both global invariant groups vanish since the commutator subgroup supplies $`\mathrm{SL}_2(\mathbb F_p)`$, also over every $`F_m`$. The asserted cohomology now follows by Poitou–Tate.

Likewise at $`R/(\omega_m)`$ the degree-two cohomology identifies with the Pontryagin dual of the ordinary $`p^\infty`$-Selmer group over $`F_m`$. To see this, use finite-coefficient duality at every $`p^j`$ with the same Kummer conditions. There are no degree-zero defects as above, and the local conditions are orthogonal complements by local duality. Take inverse limits, using finiteness at each stage, and the direct limit of Selmer groups along the torsion inclusions on the dual side. In particular the rank of the degree-two module is at least the point rank, with equality exactly when the primary Sha is finite, in which case its torsion is dual to $`X_m`$.

A minimal free representative over $`R`$ is therefore
```math
R^d\xrightarrow{D(Y)}R^d
                 \quad\text{in degrees one and two}.
```
Indeed reduction modulo the maximal ideal leaves zero differential on a minimal representative. Fix the bases there to be the specified basis of $`S`$ and its dual. Applying $`Y\mapsto\varepsilon,\ p\mapsto0`$, with $`\varepsilon^2=0`$, gives the complex for the first-order twist of the symmetric note. Thus the linear coefficient of $`D`$ modulo $`p`$ is $`B`$, up to the common sign there. The constant matrix $`D_0`$ presents the base dual Selmer group. Its invariant factors have valuations $`e_i`$ together with $`r`$ zero **entries** of the matrix. These refer to the free summands.

## 3. A free lattice before imposing the group relation

Lift the matrix arbitrarily to
```math
\widetilde D=D_0+D_1Y+D_2Y^2+\cdots
                            \quad\text{over } \mathbb Z_p[[Y]] .
```
Here $`D_0`$ is unchanged and $`D_1`$ is invertible, because $`\omega_a(0)=0`$ and $`\omega_a'(0)`$ is divisible by $`p`$. Let $`Q`$ be the cokernel of $`\widetilde D`$. This auxiliary module depends on the lift. It need not be a Selmer group over an infinite extension.

Modulo $`p`$ the matrix is $`Y`$ times an invertible matrix. Thus $`Q`$ is free of rank $`d`$ over $`\mathbb Z_p`$, with basis given by the target columns. In detail, its determinant annihilator is a unit times a distinguished polynomial of degree $`d`$, so $`Q`$ is finite over $`\mathbb Z_p`$. Reduction of the presentation shows that $`Q[p]=0`$ since the reduced differential is injective. Modulo $`p`$ the constant columns give a basis, so they do so integrally.

Write $`U`$ for the action of $`Y`$ on this lattice. We have $`U\equiv0\bmod p`$. In the chosen basis the relations give
```math
D_0=-U\big(D_1+UD_2+U^2D_3+\cdots\big).                 \tag{2}
```
The parenthesis is invertible. In particular $`UQ=D_0 Q`$ and $`U`$ has precisely the same elementary divisors as $`D_0`$. For every $`m`$,
```math
\omega_m(U)=p^m U L_m,\qquad
     L_m=1+\sum_{j=2}^{p^m}p^{-m}\binom{p^m}{j}U^{j-1}
                                    \equiv1\bmod p ,
```
since $`j-1-v_p(j)\ge1`$ for odd $`p`$ and $`j\ge2`$. Hence the specialized degree-two module is
```math
Q/p^m UQ .                             \tag{3}
```
It has rank $`r`$ and torsion $`\operatorname{sat}_Q(UQ)/p^mUQ`$, where saturation is intersection of $`Q`$ with the rational span. This proves (1), since the point rank is at least $`r`$. Any rational point with a $`p`$-division over $`F_m`$ already has that division rationally by absence of $`A(F_m)[p]`$, proving the index assertion. Moreover $`1+U`$ acts on (3). Its restriction to torsion describes the action on $`X_m`$ up to inversion and duality. Cassels–Tate identifies the dual with $`X_m`$ equivariantly once the primary group is finite.

The same conclusion holds for any cyclic tower with the above local complexes and an invertible first derivative, independently of how the character is found. For instance in the good ordinary case with $`p`$ unramified in the tower and nonanomalous as above one can use the ordinary complex at $`p`$ instead of requiring splitting. In detail its residual degree-zero quotient vanishes, the inertia line has no invariants and the unramified quotient has Frobenius with reduction different from one. Both facts persist after any unramified extension of $`p`$-power degree. The ordinary local submodule then gives precisely the Kummer condition at every coefficient power, as in §2 of [`tame-transfer.md`](tame-transfer.md). At a tame prime $`q\equiv1\bmod p`$ it suffices to have $`p\nmid\#A(\mathbb F_q)`$ to use the same acyclicity argument. At unramified old primes the ordinary unramified complexes commute with Shapiro since inertia acts trivially on the variable coefficients and the geometric component orders are $`p`$-units.

## 4. Two actions on the same growing group

Suppose $`r=0`$ and $`X_0\simeq(\mathbb Z/p)^2`$. Then $`D_0=pA_0`$ with $`A_0\in\mathrm{GL}_2(\mathbb Z_p)`$. Its reduction after dividing by $`p`$ is independent of the choice of $`q`$ when the residual bases are fixed. In fact $`\bar A_0`$ represents the connecting map for reduction from $`p^2`$ to $`p`$ in the **base** complex. Adding a prime whose full local complex is acyclic does not change that complex or its connecting map.

Write $`U=pZ`$. Then (2) gives
```math
\bar Z=-\bar A_0\,\overline{D_1}^{-1}.
```
In particular $`Z`$ is invertible. The two columns identify the module in (3) with $`(\mathbb Z/p^{m+1})^2`$. Its alternating perfect pairing makes $`\det(1+pZ)=1\bmod p^{m+1}`$. At $`m=1`$ this says $`\operatorname{tr}\bar Z=0`$, so the characteristic polynomial of $`\bar Z`$ is
```math
X^2+\det(\bar A_0)/\det B .
```
Neither the common sign convention on $`B`$ nor inversion of the generator affects this statement. In fact $`\bar A_0`$ is alternating. For each invertible symmetric $`B`$ we can choose $`q,w`$ as in the distribution note. The trace identity then gives $`\operatorname{tr}(\bar A_0 B^{-1})=0`$ for every such $`B`$. The inverses range over the same set. They span all symmetric matrices, since we may write $`C=(C+tI)-tI`$ with both matrices invertible by avoiding at most three values of $`t`$. The orthogonal complement of the symmetric matrices for the trace pairing consists of alternating matrices.

Thus $`\det\bar A_0`$ is a nonzero square. Among the primes of §1 with Frobenius and splitting requirements alone, invertibility of the first derivative has relative density $`1-1/p`$. Conditional on invertibility, the split and irreducible types have respective proportions
```math
\frac{p+1}{2p},\qquad\frac{p-1}{2p}.
```
This uses §4 of the distribution note and the criterion that $`-\det B`$ be a square for the split type. Rescaling the character does not affect the type. For $`m\ge1`$, $`\omega_{m-1}(U)`$ has entries of common valuation exactly $`m`$, proving faithfulness on each layer. In (2) of [`tame-13790.md`](tame-13790.md) the two distinguished primes have residual invariants, and the action supplied by that construction is trivial.

## 5. Relation with leading terms

In a primitive character of order $`p^m`$, set $`Y=\zeta_{p^m}-1`$. The determinant has valuation $`d`$ in that uniformizer since $`D_0\equiv0\bmod p`$, $`D_1`$ is invertible and $`p`$ has valuation at least two. This statement is independent of the lift. Conversely, a character valuation equal to $`d`$ forces the first derivative to be invertible in a minimal $`d`$-by-$`d`$ model.

Where the proposed characteristic and period comparison identifies this determinant with the normalized nontrivial central value up to a unit, the product over each primitive orbit has $`p`$-valuation $`d`$. The regulator contributes $`r`$ per layer. The excess is $`k`$ per layer and agrees with (1). This proves the relative primary formula under those analytic inputs and the base rank equality. The scalar from the rational leading term is still present for any absolute comparison.
