# The tame Bockstein on rational points

This identifies the first Bockstein in an odd tame direction with the fixed-lift Poincaré height in [`mixed-tests.md`](mixed-tests.md). The argument works on rational point classes in any rank. It allows a nonzero unramified character at the coefficient prime, including a coefficient prime of multiplicative reduction.

Let $`p`$ be odd, $`T=E[p]`$, and $`w:G_{\mathbb Q}\to\mathbb F_p`$ an additive character unramified at $`p`$, with ramification supported at a finite set $`S`$ of good primes $`q\ne p`$ satisfying
```math
p\nmid h_q=\#E(\mathbb F_q).
```
Assume the geometric component orders at all finite places are prime to $`p`$, and $`H^0(\mathbb Q_p,T)=0`$. Write $`w_q:\mathbb F_q^\times\to\mathbb F_p`$ for the tame components with the Dirichlet convention
```math
w(\operatorname{Frob}_l)=\sum_{q\in S} w_q(l)
                       \qquad(l\notin S)
```
for arithmetic Frobenius. A nonzero ramified component requires $`q\equiv1\bmod p`$. We use arithmetic local reciprocity, taking a uniformizer to arithmetic Frobenius in the maximal unramified quotient. Thus $`w(\operatorname{rec}_q u)=-w_q(\bar u)`$ for units. This sign follows also by applying the product formula to positive integers prime to $`S`$.

Write $`G_i`$ for the extension of $`E`$ by $`\mathbb G_m`$ given by the Poincaré biextension at $`P_i\in E(\mathbb Q)`$, using the principal polarization. Take the normalized lift $`W_{ij}\in G_i(\mathbb Q)`$ over $`bP_j`$ of [`rational.md`](rational.md), so every finite local order vanishes. The order convention is the usual valuation on the torus, or minus the logarithm of the finite norm divided by the logarithm of the residue size. One can take $`p\nmid b`$ by the component hypothesis, as explained in §3.

For $`D`$ an $`\mathbb F_p`$-module with Galois action, set $`D_w=D\otimes\mathbb F_p[\varepsilon]/(\varepsilon^2)`$ with action multiplied by $`1+\varepsilon w`$. For a Kummer class $`x`$ assume an unrestricted global lift $`\widetilde x\in H^1(\mathbb Q,T_w)`$ has been chosen. Let $`\widetilde x_v`$ be local lifts satisfying the unramified condition off $`p`$ and $`S`$, the unramified-extension Kummer norm condition at $`p`$, and the unique condition at $`S`$. Write
```math
\widetilde x|_v-\widetilde x_v=\varepsilon u_v,\qquad
      B_w(x,y)=\sum_v {\rm inv}_v(u_v\cup_e y),                    \tag{1}
```
where the invariant takes values in $`\mathbb F_p`$ by $`j/p\mapsto j`$. We use the Weil pairing orientation of §1. The norm condition and harmless ambiguities in these choices are detailed below. With this convention, for $`x_j=\kappa(P_j)`$, $`x_i=\kappa(P_i)`$, the formula is
```math
\boxed{\displaystyle
                 b B_w(x_j,x_i)
                   =\sum_{q\in S}\frac1{h_q}
                              w_q\big(\operatorname{red}_q([h_q]W_{ij})\big).}
                                                                    \tag{2}
```
In particular the matrix in (1) is the transpose of the sum of the local matrices of [`mixed-tests.md`](mixed-tests.md) §4 divided by $`b h_q`$ term by term when $`b`$ is a $`p`$-unit. Reversing the Weil orientation or the order of subtraction in (1) reverses the common sign. Either such change preserves the rank-two determinant. There is no need for $`w`$ to vanish at bad primes or at $`p`$.

## 1. A connecting map for two simultaneous lifts

Use additive notation also for the torus and $`\mu_p`$ in the cochain calculation. Put $`H=G_i[p]`$, so
```math
0\longrightarrow\mu_p\longrightarrow H
                            \longrightarrow T\longrightarrow0 .
```
Choose $`P_i'`$ with $`pP_i'=P_i`$. It splits this sequence geometrically, by sending a point of $`T`$ to the image of any lift in $`G_{P_i'}[p]`$ under multiplication by $`p`$ in the parameter of the extension. This kills the ambiguity in $`\mu_p`$. If $`s_{P_i'}`$ denotes the splitting, orient the Weil pairing by
```math
s_{P_i'+U}(V)-s_{P_i'}(V)=e(U,V) \quad(U,V\in T).
```
This is the torsion pairing of the Poincaré biextension. Indeed the difference compares multiplication to the rigidified fiber in the two variables on the $`p`$-torsion fibers, the defining Weil pairing construction. Equivalently the torsor of $`p`$-division points in the parameter maps by pushout to the torsor of splittings, as in the October 6 two-primary manuscript §6, with the same construction at order $`p`$. Thus in the splitting the off-diagonal part of Galois action on $`t\in T`$ is $`e(x_i(g),g t)`$.

For the pair $`(P_i,bP_j)`$ set $`x=b x_j`$ and $`Z=\kappa_{G_i}(W_{ij})\in H^1(\mathbb Q,H)`$, so $`Z`$ projects to $`x`$. Use the short exact sequence
```math
0\longrightarrow\mu_p
       \xrightarrow{\ \varepsilon\ } H_w
       \longrightarrow H\times_T T_w\longrightarrow0.              \tag{3}
```
The two maps out of $`H_w`$ are reduction and projection. Their joint kernel is $`\varepsilon\mu_p`$, and they are onto the fiber product since $`H\to T`$ is onto. Denote the connecting map of (3) by $`\Delta`$. A pair of cohomology classes mapping to the same $`T`$-class gives a class of the fiber product by choosing cocycles with matching projections. For now use one such choice globally and compatible choices locally.

There are two useful restriction identities. For $`u\in H^1(T)`$ and $`k\in H^1(\mu_p)`$ over the field in question,
```math
\Delta(0,\varepsilon u)=x_i\cup_e u=u\cup_e x_i,\qquad
       \Delta(k,0)=w\cup k .                                      \tag{4}
```
For the first take the differential of $`\varepsilon s_{P_i'}(u)`$, giving the off-diagonal term just computed. The symmetry in cohomology follows from degree one and the alternating Weil pairing. For the second take the differential of $`k`$ in the constant coordinate of $`(\mu_p)_w`$. The extra term is $`w(g)gk(h)`$.

Write $`\widetilde x,\widetilde x_v`$ now for the lifts of $`x=b x_j`$. Subtracting the local pairs from the global one and using (4), then summing local invariants of the global class $`\Delta(Z,\widetilde x)`$, yields
```math
b B_w(x_j,x_i)
                     =-\sum_v {\rm inv}_v \Delta(Z_v,\widetilde x_v).
                                                                    \tag{5}
```
Thus it suffices to lift the simultaneous local data through (3) wherever possible.

## 2. Local conditions and choices

At $`q\in S`$, good reduction and $`p\nmid h_q`$ give $`H^0(\mathbb Q_q,T)=0`$. Hence $`H^2`$ vanishes by duality and $`H^1`$ by the local Euler characteristic since $`q\ne p`$. The same vanishing holds for $`T_w`$ by the extension sequence. At infinity the positive-degree groups vanish since $`p`$ is odd.

At any finite $`v\notin S`$ with $`v\ne p`$, the Kummer classes of the rational points are unramified. Indeed a prime-to-$`p`$ multiplier puts them in the identity component, where a $`p`$-division exists over the maximal unramified extension by étaleness and divisibility on the smooth connected geometric fiber. As $`w`$ is unramified, $`T_w`$ splits into two copies of $`T`$ on inertia. For two unramified local lifts the class $`u`$ representing their difference by $`\varepsilon u`$ is therefore unramified. It pairs trivially with $`x_i`$ by the cohomological dimension of the residue field.

At $`p`$, if the local character is zero use the ordinary Kummer condition in each coordinate. Otherwise let $`L_v/\mathbb Q_p`$ be the unramified degree-$`p`$ extension killing $`w_v`$. Use corestrictions of Kummer classes over $`L_v`$ in the constant coordinate of $`T_w|_{L_v}`$. Their reduction is the Kummer class of the norm. One may also add $`\varepsilon`$ times ordinary local Kummer classes. These choices give the same value of (1).

To see the last assertion, write $`K_v=\mathbb Q_p`$, let $`\tau`$ generate $`\operatorname{Gal}(L_v/K_v)`$, and suppose two constant-coordinate corestrictions have the same reduction. The difference of the underlying local points has norm $`pP`$ for some $`P\in E(K_v)`$. Subtract the restriction of $`P`$. Its constant-coordinate corestriction in $`T_w`$ is zero by the projection formula since
```math
\sum_{j=0}^{p-1}(1+\varepsilon j w(\tau))=0
                                  \quad\text{in }\mathbb F_p[\varepsilon]/(\varepsilon^2).
```
The remaining point has norm zero, hence is $`(\tau-1)D`$ for some $`D\in E(L_v)`$. Indeed $`H^1(\operatorname{Gal}(L_v/K_v),E(L_v))=0`$ by the connected-model argument below and the prime-to-$`p`$ components. On constant-coordinate Kummer classes the ordinary $`\tau`$-action differs from the twisted one by $`1-\varepsilon w(\tau)`$. As twisted corestriction is invariant under the twisted action, the resulting difference is $`-\varepsilon w(\tau)`$ times the ordinary Kummer class of the norm of $`D`$. The local Kummer space is self-orthogonal, proving the claim.

For the matching ambiguity in (3), the class of a pair with fixed component classes is unique modulo the boundary from $`H^0(T)`$ for the fiber product. Such a boundary can be represented up to sign by $`(0,\varepsilon(w\cup t))`$ for an invariant $`t`$, using its constant lift to $`T_w`$ as a zero-cochain. Likewise the ambiguity in the $`u_v`$ of (1) is the image of the same boundary for $`T_w`$. At $`p`$ and at $`S`$ there are no invariants. Elsewhere the resulting local cup products vanish by unramifiedness or at infinity by odd order. This justifies the compatible choices used in (5).

## 3. Integral norm preimages, including bad reduction

Fix a positive $`p`$-unit integer $`m`$ annihilating all finite geometric component groups that occur. For instance their product works. Multiply the two arguments of the biextension by $`m`$ and the lift by the two corresponding laws. Thus
```math
W^*=[m]_1[m]_2W_{ij}\in G_{mP_i}(\mathbb Q)
                               \quad\text{over }mbP_j .
```
The induced map on the base of the extensions is multiplication by $`m`$ and on the torus by $`m^2`$. Naturality of (3) multiplies the connecting class by $`m^2`$ when the projected lift is multiplied by $`m`$. Both points now lie on the identity components of the Néron models. The rigidified Poincaré extension there is a smooth group scheme with connected special fiber, an extension of the identity component by the torus. The statements apply also when the connected reduction is multiplicative, split or nonsplit.

On this model the finite order of a lift is the valuation of its ratio with an integral lift in the same fiber. The integral fiber is a torsor under units over the local integers and admits a section since the base ring is local. The order $`a_v(W_{ij})`$ before scaling is the order of $`W^*`$ divided by $`m^2`$, by the two biextension laws. In particular it has denominator dividing $`m^2`$. To construct $`p`$-unit normalization from an arbitrary rational lift $`Z_{ij}^0`$ over $`P_j`$, one may take $`b=m^2`$ and form
```math
W_{ij}=[b] Z_{ij}^0+
                  \iota\left(\prod_v l_v^{-b a_v(Z_{ij}^0)}\right),
                                                                    \tag{6}
```
where $`l_v`$ is the rational prime at $`v`$, $`\iota`$ the torus inclusion, and only finitely many exponents are nonzero. This removes every finite order, including bad-reduction corrections.

Here is the norm argument for a smooth commutative model $`\mathscr G`$ with connected special fiber and an unramified cyclic degree-$`p`$ extension $`L_v/K_v`$. The norm on integral points is onto and the kernel is the image of $`\tau-1`$. Over finite residue fields Lang's theorem gives vanishing of the first cyclic cohomology, by inflation–restriction from the absolute Galois group. For a finite cyclic module this implies norm surjectivity as well by the equality of orders of its two Tate cohomology groups. For the kernel of reduction use the congruence filtration. Each successive quotient is the Lie algebra over the residue extension, with norm given by the residue trace. This trace is surjective even in residue characteristic $`p`$, and the trace-zero vectors are the differences under $`\tau-1`$. Smooth lifting and completeness give the norm and difference assertions by successive approximation. For the cohomology of $`E(L_v)`$ itself, passing from the connected integral points to the whole group introduces only a subgroup of the geometric components, of order prime to $`p`$.

Suppose $`v\notin S`$ and the local character is nonzero. Let $`L_v/K_v`$ be its unramified degree-$`p`$ extension. With $`W^*`$ integral, first find an integral point $`D`$ in the connected model of $`E`$ over $`L_v`$ whose norm is $`mbP_j`$. Take an integral lift $`Z'`$ over $`D`$ in the extension with parameter $`mP_i`$. Its norm differs from $`W^*`$ by a torus **unit**. This unit is itself a norm of a unit by the same argument for $`\mathbb G_m`$. Adjust $`Z'`$ by that unit preimage to obtain a lift $`Z''`$ with norm exactly $`W^*`$.

Take the Kummer class of $`Z''`$ over $`L_v`$ and corestrict in the constant coordinate of $`G_{mP_i}[p]_w`$. Its reduction is the Kummer class of $`W^*`$ by norm compatibility. Its projection to $`T_w`$ is the corestricted Kummer class of $`D`$, hence an allowed lift. Away from $`p`$ this follows since $`D`$ is in the identity component and the extension of local fields is unramified. At $`p`$ it is the stated norm condition. Thus the simultaneous pair lifts through (3) and has zero connecting invariant. Dividing by the unit $`m^2`$ proves the same for the original pair. When $`w_v=0`$ the constant-coordinate lift suffices directly.

For a lift with nonzero order the norm step applies first to $`W^*-\iota(\pi_v^{m^2 a_v(W_{ij})})`$, where $`\pi_v`$ is a uniformizer. The omitted scalar contributes by (4). Thus at an unramified-character place the general connecting invariant is
```math
{\rm inv}_v\Delta(Z_v,\widetilde x_v)
                            =a_v(W_{ij})\,w(\operatorname{rec}_v\pi_v)
                                      \quad\bmod p .              \tag{7}
```
The normalized lifts of (6) make these terms zero. Simply dropping an order at a prime with nontrivial unramified character could change the answer.

## 4. Evaluation at a ramified prime

Fix $`q\in S`$ and use the normalized $`W_{ij}`$. Multiplication by $`p`$ on $`E(\mathbb Q_q)`$ is bijective since $`p\nmid h_q`$, $`q\ne p`$, and reduction is good. Choose the unique $`D_q`$ satisfying $`pD_q=bP_j`$, and choose any integral lift $`W_q'`$ of $`D_q`$ in $`G_i(\mathbb Q_q)`$. Then
```math
U_q=W_{ij}-[p]W_q'\in\mathbb Z_q^\times
```
in torus notation. The class $`Z_q`$ is the image of the torus Kummer class of $`U_q`$, and the projected deformed class vanishes by §2. Thus (4) and the local cyclic-algebra invariant give
```math
{\rm inv}_q\Delta(Z_q,\widetilde x_q)
           ={\rm inv}_q\big(w\cup\kappa(U_q)\big)
           =w(\operatorname{rec}_q U_q)
           =-w_q(\bar U_q).
```
Both $`[h_q]\overline W_{ij}`$ and $`[h_q]\overline W_q'`$ are in the residual torus. Since the latter enters multiplied by $`p`$,
```math
h_q w_q(\bar U_q)
                        = w_q\big(\operatorname{red}_q([h_q]W_{ij})\big).
```
This is independent of the integral lift $`W_q'`$. Combining with (5) and §3 proves (2).

If the original $`W_{ij}`$ is not normalized, the same calculation uses $`U_q^0=U_q/\pi_q^{a_q(W_{ij})}`$ and adds $`a_q(W_{ij})w(\operatorname{rec}_q\pi_q)`$ to the connecting invariant, exactly as in (7). At $`q`$ the order is already integral because the reduction is good. The uniformizer terms at all places and the unit evaluations at the ramified places transform together under a rational torus correction, by global reciprocity. This explains why (6) incorporates the order corrections at every prime without requiring congruences on the chosen bad primes.

For the rank-two determinant take $`M=\prod_{q\in S}q`$ and $`h_M=\prod_{q\in S}h_q`$. Evaluate the degree-two part of the group ring using $`[u]-1\mapsto w(u)`$ in degree one and multiplying in degree two, with the Dirichlet convention on $`\prod_q\mathbb F_q^\times`$. Over $`\mathbb F_p`$ the relation block $`d`$ of [`mixed-tests.md`](mixed-tests.md) (3) is invertible with determinant $`h_M`$. The Schur complement has entries exactly the right side of (2), since the local relations are eliminated by multiplying the lift by $`h_q`$ and then dividing the torus character by $`h_q`$. Hence
```math
\operatorname{ev}^{(2)}_w(R_M)
                          = h_M b^2 \det(B_w(x_i,x_j)).           \tag{8}
```
All factors in (8) are given before any division by $`b`$. The formula is valid for any fixed normalized lifts over $`bP_j`$. A $`p`$-unit choice is needed only when recovering the Bockstein matrix from the reduced matrix by division. This calculation makes no use of a modular-symbol leading-term formula.

## 5. Explicit formulas for the rank-two curve of conductor 19040

Let $`E:y^2=x(x-10)(x-17)`$, $`P_1=P=(1,12)`$, $`P_2=Q=(8,12)`$. These points have free index one. Here is a short verification using the rank-two result and the elementary height estimates of [`cassels-full-analytic.md`](cassels-full-analytic.md) §§1,4. Write $`H`$ for the canonical limit of the absolute logarithmic abscissa height. The duplication estimate there gives $`H(T)>0.906`$ for every nontorsion rational point. Since all the logarithmic corrections after the first double are negative, the two numerators of the doubled abscissae give
```math
H(P)<\log(28561)/4<2.57,\qquad
             H(Q)<\log(2809)/4<1.99 .
```
The basis determinant is at most $`2.57\cdot1.99<27\cdot0.906^2/4`$, so the planar lattice minimum excludes index at least three. Reduction orders 4 at 3 and 16 at 11 leave exactly the four rational 2-torsion points. The two-Kummer pairs in coordinates $`x,x-10`$ for $`P,Q,(0,0),(10,0)`$ are
```math
(1,-1),\quad (2,-2),\quad(170,-10),\quad(10,-70).
```
The last three first coordinates are independent and the first pair has nonsquare second coordinate. Thus the index is odd, proving the assertion.

### The denominator test

At each bad prime the component group has order two. It suffices to take $`b=2`$. Indeed the columns $`2P_j`$ are on the identity components everywhere, and the normalized divisor model of [`rational.md`](rational.md) §4 gives integral orders there for every row parameter $`P_i`$. In the following $`d_R`$ denotes the positive square root of the denominator of $`x(R)`$ in reduced terms. For any good $`q>3`$ put $`h=h_q`$. Then
```math
\operatorname{red}_q([h]W_{ij})
               =\pm \frac{d_{2hP_j-2P_i}}
                             {d_{2hP_j-P_i}\,d_{2P_i}}
                               \quad\bmod q,\qquad
                      (d_{2P},d_{2Q})=(24,12).                   \tag{9}
```
In fact take the rigidified section of divisor $`(P_i)-(2P_i)`$ in that calculation. Neither support point reduces to the origin since the two original ordinates are 12 and $`q>3`$ is good. The point $`2hP_j`$ reduces to the origin, so the section reduces there to the rigidification. The denominator ratio for the normalized lift gives (9). Both signs give the same value under every odd-order character. This applies in particular at 11 and 19.

### A small finite-field calculation in place of large rational multiples

For an entry write $`X=2P_j`$, $`Z_2=S_0`$, $`Z_1=S_0-P_i`$, and use the section of divisor $`(Z_1)-(Z_2)`$ normalized at the origin. Suppose the $`Z_i`$ avoid $`O,X`$ on reduction. As in the denominator calculation the scalar of the normalized lift over $`X`$, relative to that section, is up to sign
```math
a=\frac{d_{X-S_0}d_{P_i-S_0}}
                                    {d_{X+P_i-S_0}d_{S_0}} .
```
Two choices suffice for all the good primes $`q>3`$. Here the row points are $`S_0-P_1,S_0-P_2`$, and the matrices give the four rational scalars.
```math
\begin{array}{c|c|c|c}
 S_0 & S_0-P_1 & S_0-P_2 & (a_{ij})\\ \hline
 (0,0)&(170,2040)&(85/4,255/8)&
   \begin{pmatrix}169/69359&53/13\\169/19&53/251\end{pmatrix}\\[3pt]
 (10,0)&(160/9,-280/27)&(45,-210)&
   \begin{pmatrix}151/18321&37/3\\151&37/3671\end{pmatrix}
 \end{array}
```
These come by the rational group law. The row points have denominators supported at 2 and 3. The two points of each divisor are distinct on reduction, so a collision with $`X`$ is detected by divisibility of the numerator or denominator of its entry by $`q`$. Entrywise, the products of numerator and denominator for the two choices are coprime. Use the first choice unless that entry has such a divisibility, then use the second.

Reduce these data at $`q`$. Take a Miller function $`f_{h,X}`$ with divisor
$`h(X)-([h]X)-(h-1)(O)`$, where here $`X`$ means the reduced point. The required entry is
```math
\operatorname{red}_q([h]W_{ij})=
             \pm a_{ij}^{\,h}\frac{f_{h,X}(Z_1)}{f_{h,X}(Z_2)} .  \tag{10}
```
Indeed for the normalized section $`s`$ of this divisor difference, the multiplier taking $`s(U),s(V)`$ to a scalar times $`s(U+V)`$ is
```math
g_{U,V}(Z_1)/g_{U,V}(Z_2).
```
Here $`g_{U,V}`$ has divisor $`(U)+(V)-(U+V)-(O)`$, and may be taken to be the chord or tangent divided by the vertical at $`U+V`$. This is the principal-divisor law of the Poincaré pairing. Equivalently, as a function of $`U`$ the ratio has divisor $`(Z_1)-(Z_2)-t_V^*((Z_1)-(Z_2))`$, and value one at $`U=O`$, determining the multiplier. Multiplying along the addition chain gives (10) since $`[h]X=O`$. The identity first holds for generic support points and then specializes wherever the final endpoints avoid the support.

Individual lines can vanish or have poles at the test points even when the total quotient is regular. For each $`Z_i`$ carry the leading nonzero local coefficient through the products and quotients. This works since the final valuation is zero. With $`f(x)=x(x-10)(x-17)`$ and $`Z=(x,y)`$ with $`y\ne0`$, the local variable is the abscissa increment $`u`$. The first three coefficients in the ordinate after its constant term are
```math
a_1=\frac{f'(x)}{2y},\quad
         a_2=\frac{3x-27-a_1^2}{2y},\quad
         a_3=\frac{1-2a_1a_2}{2y}.
```
They suffice for any chord or tangent. A vanishing vertical has coefficient one. If $`y=0`$, use the ordinate itself as variable. A vanishing vertical then has coefficient $`1/f'(x)`$ and a vanishing nonvertical line with ordinate coefficient one has coefficient one. When $`V=-U`$ the Miller factor is the vertical at $`U`$, and when either input is the origin use the constant one.

### Scale of the degree-two coefficient

For the curve here the connected real length is $`\omega=\Omega_E/2`$, so $`\Re F/\omega=2S`$ in the convention of [`symbols.md`](symbols.md). For a single allowed prime $`q`$ the unnormalized quadratic coefficient of the primitive integral symbols in the prime-Selmer table is
```math
m_q=\frac12\sum_{a=1}^{q-1}
                          \frac{\Re F(a/q)}{\omega}w_q(a)^2
                                \quad\bmod p ,
```
using the zero first moment to replace the binomial coefficient. The compatible form in [`tame-augmentation.md`](tame-augmentation.md) has value $`P_2(w_q)=m_q/(a_q-2)=-m_q/h_q`$. The point matrix for (2) is computed by applying $`w_q`$ to (9) or (10) and dividing by $`2h_q`$.

For the following rows use the generator $`g`$ to normalize $`w_q(g)=1`$, and the symbol residues of [`prime-selmer.md`](prime-selmer.md) §5.
```math
\begin{array}{r|r|r|r|c|r|r}
 p&q&g&h_q&B_{w_q}\ \text{up to a common sign}&\det B_{w_q}&m_q\\ \hline
 3&19&2&16&\begin{pmatrix}0&2\\2&1\end{pmatrix}&2&2\\
 5&11&2&16&\begin{pmatrix}1&1\\1&4\end{pmatrix}&3&4\\
 7&29&2&36&\begin{pmatrix}4&2\\2&0\end{pmatrix}&3&1\\
 11&23&5&32&\begin{pmatrix}5&0\\0&5\end{pmatrix}&3&6\\
 13&53&2&64&\begin{pmatrix}2&12\\12&6\end{pmatrix}&11&9
 \end{array}
```
Every row has $`m_q=-2h_q\det B_{w_q}`$. Consequently wherever the common scalar theorem of [`tame-bockstein.md`](tame-bockstein.md) applies, each one of these nonsingular rows fixes the scalar $`P_2/\det B`$ to be two at that coefficient prime. The finite calculation alone does not determine a scalar at other primes.
