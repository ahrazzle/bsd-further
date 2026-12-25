# The prime ramified in the CM field

Use the fixed curves of [`marked-norms.md`](marked-norms.md) and the Néron symbols of [`marked-exceptions.md`](marked-exceptions.md), for which $`D=Ah\equiv1\bmod3`$. Write $`v`$ for the unique prime of $`K=\mathbb Q(\sqrt{-3})`$ over 3 and $`\varpi=\sqrt{-3}`$. Use $`v_\varpi(\varpi)=1`$. Let $`Z_i(n)`$ be the symmetrized divisor on $`X`$, and use a different symbol for the holomorphic product
```math
\Theta_1=(V_h X_0)Y_0,\qquad
         \Theta_2=X_0(V_h Y_0),\qquad
             X_0=\mathcal A\theta,\quad Y_0=\mathcal B V_A\theta .
```
The letter $`X_0`$ in these product formulas denotes the theta factor, distinct from the quotient curve of the same name. We retain $`U_i`$ for the complete projection.

**Comparison under the local geometry of §1.** For $`3\nmid n`$ one has
```math
I_v(Z_i(n),E_0)=L_{i,3}(n)+18\,\Theta_i(n).               \tag{1}
```
Here $`\Theta_i(n)`$ is the Fourier coefficient. The second term is the vertical correction, which comes from the midpoint introduced at each supersingular node after the ramified base change. The formulas of [`marked-spectrum.md`](marked-spectrum.md) §2 give
```math
U_i|W_3=U_i-\log3\,\Theta_i,\qquad
       \delta_{i,3}(n)\log3=36\left(\frac{U_i-U_i|W_3}{2}\right)(n).
                                                                        \tag{2}
```
Indeed each term has product dilation character $`\chi(D)=1`$, and $`e_3=f_v=1`$ in [`marked-exceptions.md`](marked-exceptions.md). These assertions concern the specified indices. The argument does not assert (1) at indices divisible by 3.

The key local lifting calculation in §2 uses the explicit Lubin–Tate group. It avoids extending the unramified divided-power argument of [`marked-good.md`](marked-good.md) to the absolute ramification index $`3-1`$.

## 1. The integral inputs and the fine cover

Use the auxiliary principal cover $`C=\Gamma\backslash\mathbb H`$ of [`marked-norms.md`](marked-norms.md). At 3 the local order is a split Eichler order of level 3. Indeed $`D`$ has a unit square root $`d`$ over $`\mathbb Z_3`$. Let $`K_v`$ act on itself by multiplication and $`j`$ by $`d`$ times conjugation. In the basis $`1,\varpi`$, multiplication by $`a+b\varpi`$ has matrix
```math
\begin{pmatrix}a&-3b\\ b&a\end{pmatrix}
```
and $`j`$ acts as $`\operatorname{diag}(d,-d)`$. Their integral order consists of all integral matrices with upper-right entry divisible by 3. Thus the level marks a cyclic subgroup on the one-dimensional factor, with the CM-stable line corresponding to the $`\varpi`$-kernel.

Here are the precise extra geometric hypotheses used below. They are the prime-3 counterparts of the moduli conventions in [`marked-good.md`](marked-good.md), now at Iwahori level.
* Work on one connected component of the principal prime-to-3 auxiliary level, after an unramified extension for that level. Use the quaternionic moduli interpretation with a maximal order containing $`\mathcal O_D`$, left action and right markings as in [`marked-good.md`](marked-good.md) §1. On this cover the markings remove the automorphisms, including the central sign in the stabilizer of a marked object. Prime-to-3 isogenies induced by integral $`\alpha`$ have the same Tate-lattice description at primes away from 3, with principal reductions at $`b_0`$ in place of diagonal reductions. The deck maps act compatibly on the model. Working on a component and over the completed maximal unramified extension of $`K_v`$ preserves lengths in the $`\varpi`$-valuation.
* Use the standard semistable description of the fine quaternionic curve with cyclic level 3. Before ramified base change the geometric special fiber has two smooth connected components meeting transversely at the supersingular points of the curve forgetting the cyclic level. At a supersingular point the completed equation over $`\mathcal W=W(\overline{\mathbb F}_3)`$ is $`xy=3`$. On the two branches the forgetful projection is an isomorphism and a Frobenius map, in some order. In particular a deformation parameter of the underlying object has nonzero differential along exactly one branch. These statements refer to the principal auxiliary cover. Its use avoids an order-three stabilizer in the coarse quotient.
* Use Serre–Tate theory on the underlying objects after forgetting the cyclic subgroup, the supersingular endomorphism and Tate-module inputs of [`marked-good.md`](marked-good.md) §1, and the usual Lubin–Tate classification of a height-one formal $`\mathcal O_{K,v}`$-module. In particular the base CM object has good underlying reduction with the full local CM action, and the height-two one-dimensional factor over $`\mathcal W[\varpi]`$ is the height-one Lubin–Tate lift in its CM type. The objects related by the indicated prime-to-3 isogenies and their markings are available over this same unramified base over $`K_v`$. The marked subgroup on the special fiber of a supersingular height-two factor is unique, since it has just one subgroup of order three over the algebraically closed residue field.

These moduli and local-model inputs are stated explicitly. No formula for the length of a CM intersection at the ramified prime is assumed. For the base CM lift one may choose the embedding of $`\mathcal O_{K,v}`$ so that the differential of $`[\varpi]`$ is $`\varpi`$.

## 2. A lifting calculation at absolute ramification index two

Use a Lubin–Tate coordinate with
```math
[\varpi](T)=\varpi T+T^3 .
```
Write $`F`$ for its formal group law over $`\mathcal W[\varpi]`$, $`F_0`$ for the reduction and $`\sigma`$ for the automorphism fixing $`\mathcal W`$ and negating $`\varpi`$. Fix $`\iota\in\mathcal W`$ with $`\iota^2=-1`$. On $`F_0`$, the map $`J_0(T)=\bar\iota T`$ is an automorphism satisfying $`J_0^2=[-1]`$ and $`J_0 [a]=[\bar a] J_0`$ for $`a\in\mathcal O_{K,v}`$. For a verification, $`[-1](T)=-T`$ by the odd Lubin–Tate polynomial. The $`[\varpi]`$-polynomial on the conjugate law $`F^\sigma`$ is $`\varpi T-T^3`$. The map $`\iota T`$ intertwines the two polynomials, so it is an isomorphism $`F\to F^\sigma`$ by uniqueness of the corresponding formal group law. Equivalently, transporting $`F`$ through this scaling gives a law for which the second polynomial is an endomorphism, with the same prescribed linear term. The coefficient automorphism $`\sigma`$ is trivial on the residue field, giving the stated anti-linear rule after reduction.

For $`a,c\in\mathcal O_{K,v}`$ the endomorphism $`[a]+[c]J_0`$ of $`F_0`$ lifts as a formal-group endomorphism modulo $`\varpi^t`$ precisely when
```math
v_\varpi(c)\ge t-1.                   \tag{3}
```
The sum here is in the endomorphism ring. Since $`[a]`$ and the CM units lift, it suffices to treat $`[\varpi]^r J_0`$ for $`r\ge0`$, besides the evident case $`c=0`$.

First $`f_r(T)=[\varpi]^r(\iota T)`$ is a homomorphism modulo $`\varpi^{r+1}`$. It holds for $`r=0`$ by the preceding paragraph. If two series agree modulo $`\varpi^b,\ b\ge1`$, applying $`[\varpi]`$ makes them agree modulo $`\varpi^{b+1}`$, by the binomial formula and $`3=-\varpi^2`$. Apply this observation to the two sides of the formal homomorphism equation.

A lift to a given depth is unique. Indeed, if two homomorphisms modulo $`\varpi^{b+1}`$ agree modulo $`\varpi^b`$, write their difference as $`\varpi^b \psi`$, $`b\ge1`$. Their commutation with $`[3]`$, whose reduction is $`-T^9`$ with zero derivative, gives $`\bar\psi(-T^9)=0`$. Thus the difference vanishes also at depth $`b+1`$.

To rule out a deeper lift, compare the coefficient of $`T^3`$ in $`f([3](T))-[3](f(T))`$ for a putative homomorphism $`f(T)=a_1T+a_2T^2+a_3T^3+\cdots`$. Since $`[3]=-[\varpi]^2`$, this coefficient is
```math
(\varpi+\varpi^3)(a_1^3-a_1)+(\varpi^2-\varpi^6)a_3 .
```
The coefficients of $`f`$ must agree with $`f_r`$ modulo $`\varpi^{r+1}`$ by uniqueness. In the displayed expression modulo $`\varpi^{r+2}`$ we can therefore use
```math
a_1=\varpi^r\iota,\qquad
             a_3=\begin{cases}
                    0,&r=0,\\
                    \iota^3\varpi^{r-1}\displaystyle\sum_{j=0}^{r-1}
                                                       \varpi^{2j},&r>0.
                   \end{cases}
```
They give $`\varpi^{r+1}(\iota^3-\iota)\bmod\varpi^{r+2}`$, which is nonzero. This proves (3). It is unaffected by passing to the opposite ring or replacing $`J_0`$ by a CM unit times $`J_0`$, since the off-diagonal valuation is unchanged.

## 3. The points at the base supersingular node

For one of the two orientations $`\mathfrak o`$ use $`\mathcal D_i^{\mathfrak o}(n)`$ on $`C`$, with both signs in the element count as in [`marked-norms.md`](marked-norms.md) §1. Let $`\tilde x_0`$ be the chosen lift of $`x_0`$. The endomorphism algebra of the underlying reduction, in the right-action convention used for (4) of [`marked-good.md`](marked-good.md), is
```math
B^\star=K+KJ,\qquad J^2=-D.
```
Indeed this switches the places 3 and infinity. The ratio $`-1`$ is a nonnorm at 3 and infinity, and a local unit norm at every other finite prime. At 3 its maximal order is $`\mathcal O_{K,v}+\mathcal O_{K,v}J`$. To see this, the valuation of
$`\mathrm N(a)+D\mathrm N(c)`$ is the minimum of $`v_\varpi(a)`$ and $`v_\varpi(c)`$, also when they are equal. After removing their common power of $`\varpi`$, the leading units both have norm one modulo 3 and $`D\equiv1\bmod3`$. Thus the integral elements are exactly the stated order. In the local endomorphism ring of the height-two special fiber $`J`$ is a CM unit times $`J_0`$ from §2, since both intertwine the two CM embeddings, and both are units. Away from 3 we choose the same integral identification $`J\mapsto u_w j`$ as in [`marked-good.md`](marked-good.md) §3, here with $`\mathrm N(u_w)=-1`$, using class number one to remove any opposite valuations at split places.

With $`b_1=h,\ b_2=D`$, the source points in the divisor that specialize to the same node as $`\tilde x_0`$ are counted, with the corresponding weights, by the actual elements
```math
\beta=a+cJ\in b_i\mathcal O+\mathcal O J,\qquad
                           \mathrm N(a)+D\mathrm N(c)=b_i n.         \tag{4}
```
For detail, forgetting the cyclic subgroup on the special fiber preserves the isomorphisms between the underlying supersingular objects since the subgroup is unique. For a representative $`\alpha\in\mathcal S_i(n)`$ of the principal level, use the isogeny of norm $`b_i n`$, prime to 3. Each such isomorphism gives an endomorphism $`\beta`$ as in (4) of [`marked-good.md`](marked-good.md). The Tate conditions are $`\beta\in U^{\rm pr}_w\alpha`$ under the comparisons away from 3, where $`U^{\rm pr}_w`$ uses the principal marking at the auxiliary primes, and the local condition at 3 is a unit in the maximal division order. Conversely these conditions give an isomorphism by the integrality test there. For each $`\beta`$ in (4) the cosets away from 3 are realized by a rational $`\alpha`$ of that norm by strong approximation. At 3 choose any unit of the local Eichler order of the prescribed norm. For this choice the local determinant map is surjective, as seen from the matrices of §1. Since $`3\nmid b_i`$ the local lattice for $`\alpha`$ there is the full Eichler order. Uniqueness is modulo the principal $`\Gamma`$ and the split weights agree. The fine marking makes the special-fiber isomorphism unique whenever it exists. This proves (4), including the multiplicities when two element representatives give the same point.

The form of (4) is exactly the positive convolution defining $`\Theta_i(n)`$. In the first row take $`a=h x,\ c=y`$, in the second $`a=D y,\ c=x`$. The two equations after division are $`h\,\mathrm N(x)+A\,\mathrm N(y)=n`$ and $`D\,\mathrm N(y)+\mathrm N(x)=n`$. The split column weights are unchanged since the coordinate multipliers are units at the four split primes. The six norm representatives per theta coefficient on each coordinate give
```math
\sum_{\beta\ {\rm in}\ (4)} W_i^{\mathfrak o}(\beta)
                                      =36\Theta_i(n).              \tag{5}
```
The norm representatives here mean the normalization $`\#\{x:\mathrm N(x)=m\}=6r_K(m)`$ at positive $`m`$. Terms with a zero coordinate have weight zero. The two orientations give identical totals by conjugating the coordinates.

## 4. The horizontal lengths after the base change

Over $`\mathcal W[\varpi]`$ the nodal equation becomes $`xy=-\varpi^2`$. Every section through the node over this ring has
$`v_\varpi(x)=v_\varpi(y)=1`$. The regular resolution inserts one component between the two branches. On the open part of this component the parameter is $`x/\varpi`$, a unit, and $`y/\varpi=-1/(x/\varpi)`$. Both sections at each comparison meet the smooth open part of the inserted component.

Let $`t`$ be a deformation parameter of the underlying object. Choose $`x`$ as the branch variable on which its restriction is separable in §1. For the base and a second section at the same node,
```math
v_\varpi(t_\alpha-t_0)=v_\varpi(x_\alpha-x_0).
```
Indeed the expression for $`t`$ in the complete ring has linear term $`a x+b y`$ with $`a`$ a unit and $`3\mid b`$, apart from a constant and terms of degree at least two. The difference of the $`y`$'s has exactly the valuation of the difference of the $`x`$'s, since $`y=-\varpi^2/x`$. All terms other than $`a x`$ in the difference thus have strictly higher valuation.

By Serre–Tate on the underlying objects the left side is the maximal depth of the special-fiber isomorphism on their height-two factors. The prime-to-3 isogeny between the two objects gives an isomorphism of these factors at every depth, so the lifting problem is exactly that for $`\beta=a+cJ`$ in (4). The depth is $`1+v_\varpi(c)`$ by (3), finite on nonzero weights. The horizontal intersection on the resolution, which compares the values of $`x/\varpi`$, therefore has length $`v_\varpi(c)`$.

Only $`c`$ divisible by $`\varpi`$ contributes. Write $`c=\varpi c'`$ globally using the unique prime above 3, and put $`j'=\varpi J`$. Then $`(j')^2=-3D`$, and the weight is $`1+v_\varpi(c')`$. Equation (4) becomes precisely the finite positive-definite norm count defining $`L_{i,3}(n)`$ in [`marked-norms.md`](marked-norms.md). The extra scalar $`\varpi`$ is a unit at all the auxiliary primes. Consequently the horizontal intersection on the fine cover for one orientation is
```math
I_v^{\rm hor}(\mathcal D_i^{\mathfrak o}(n),
                                              [\tilde x_0])=L_{i,3}(n). \tag{6}
```

## 5. The vertical calculation and descent

In the original special fiber every source section of $`\mathcal D_i^{\mathfrak o}(n)`$ reduces to a supersingular node. This follows from the prime-to-3 isogeny to the CM base object with supersingular reduction. After resolution every source section meets the corresponding inserted component. Let $`s_y`$ be the total coefficient at the inserted component $`E_y`$ for the node $`y`$. Since the source divisor has degree zero, $`\sum_y s_y=0`$. The correction to the closure of the source divisor can be taken as
```math
V=\frac12\sum_y s_y E_y.
```
Indeed $`E_y^2=-2`$, the inserted components are disjoint, and each meets each main component once. This makes the corrected source orthogonal to every vertical component, including both main components. By (5) the contribution to its intersection with $`\tilde x_0`$ is $`s_{y_0}/2=18\Theta_i(n)`$ at the base node $`y_0`$.

Choose on $`C`$ a test divisor $`\tilde E`$ equal to $`[\tilde x_0]`$ minus the deck average of a point reducing to an ordinary smooth point. We may work after an unramified extension and average any further conjugates. Its pushforward under $`\pi:C\to X`$ is $`[x_0]`$ minus the normalized pullback of a degree-one divisor from the quotient without split level. This gives the same symbol on $`X`$ as $`E_0`$ by the choice-independence in [`marked-exceptions.md`](marked-exceptions.md) §1. The test subtraction on the cover meets neither the horizontal source nor the inserted components. Thus (6) and the calculation of $`V`$ give
```math
I_{v,C}(\mathcal D_i^{\mathfrak o}(n),\tilde E)
                                      =L_{i,3}(n)+18\Theta_i(n).
```
The result holds in both orientations. The projection formula and the relation $`\mathcal D_i^{\mathfrak o}(n)=2\pi^*\mathfrak D_i^{\mathfrak o}(n)`$ of [`marked-norms.md`](marked-norms.md) (4) show that each orientation on $`X`$ contributes half this amount. This last use of the projection formula is on the generic curves with the Néron symbols, so no tame coarse-quotient assertion at 3 is needed. Summing proves (1) and (2).

The calculation requires the two-component integral model, the CM lift and the comparison with its underlying deformation parameter specified in §1. The explicit obstruction in §2 only controls the underlying formal group. Counting that full depth without the subtraction at the resolution and the subsequent vertical correction would change the finite term.
