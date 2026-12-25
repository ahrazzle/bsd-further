# A finite Selmer presentation across quadratic twists

Proof attempt. The purpose is to vary a higher pairing even when the lower pairings are nonzero. The key points to check are the specialization of the relaxed group in §3 and the local computation in §6. The arithmetic inputs are standard Kummer theory, the Tate curve at a multiplicative prime, local and Poitou–Tate duality for finite modules, the cohomological Cassels–Tate formula, Brauer reciprocity and Chebotarev. I have not independently verified these inputs or obtained a review of this argument. No analytic rank statement is needed for the construction.

## 1. Proposed assertion

Let $`A/\mathbb Q`$ have $`M=A[2]`$ with image $`S_3`$. Suppose $`p_0`$ is an odd multiplicative prime with odd minimal discriminant valuation. Put $`V=\operatorname{Sel}_2(A)`$ of dimension $`m`$, with an ordered basis. Use $`V_i,B_i`$ of [`cassels-higher.md`](cassels-higher.md) §1. Fix a precision $`J\ge3`$, write $`O=\mathbb Z/2^J`$, and let $`T=A[2^J]`$. Choose a finite set $`S`$ containing infinity, 2 and the bad primes.

We will choose $`m`$ auxiliary primes $`L`$ once. Take disjoint squarefree directions $`d_i`$ as in [`cassels-induction.md`](cassels-induction.md) §2. Their primes are good odd three-cycles on $`M`$, outside $`S\cup L`$, pairwise quadratic residues, and 1 modulo a sufficiently divisible fixed modulus to split at all finite places of $`S\cup L`$. The modulus may be enlarged. Let $`A_w`$ denote the twist by the product with coordinates $`w_i=1`$. Identify the mod-two Selmer groups at all vertices with $`V`$.

There is one matrix $`D(w)`$ over $`O`$ at every vertex, depending only on that twist and the fixed auxiliary choices. It is zero modulo two and skew-symmetric, hence alternating modulo $`2^{J-1}`$. For $`1\le i\le J`$ we get, with the usual reduction maps,
```math
\operatorname{Sel}_{2^i}(A_w)
               \simeq \ker(D(w)\bmod 2^i: (O/2^i)^m\to(O/2^i)^m).
                                                               \tag{1}
```
For $`1\le k\le J-2`$, suppose $`D(w)\equiv D(0)\pmod{2^k}`$ throughout a family. Then
```math
C_k(w)=(D(w)-D(0))/2^k\bmod2                       \tag{2}
```
is alternating of Boolean degree at most $`k`$. One can enlarge this family by another direction keeping the congruence and prescribing **all** degree-$`k`$ coefficients of (2) involving that direction. Thus on a newly constructed family any degree-$`k`$ homogeneous part can be attained. This includes every entry on the whole $`V`$ even if $`V_k`$ is smaller.

## 2. Auxiliary primes

The restriction of $`V`$ to the kernel of the action on $`T`$ is injective. Here are details specific to the multiplicative prime. Its inertia contains an element acting on $`T`$ as $`U=1+e_{12}`$ in a suitable basis, by the Tate parametrization and odd valuation. The possible nonsplit quadratic character is unramified. Moreover all $`x\in V`$ restrict to coboundaries on this inertia. The component group over the maximal unramified field has odd order and the connected torus and formal group there are 2-divisible, so a local Kummer point has a half over that field.

The image $`G`$ on $`T`$ contains $`{\rm SL}_2(O)`$. Conjugate $`U`$ to a transvection with distinct fixed line modulo two using the full mod-two image. The two primitive fixed vectors form a basis over $`O`$. In this basis the two transvections are upper and lower elementary matrices with unit parameters. Their powers generate all elementary matrices, which generate $`{\rm SL}_2`$ over the local ring by elimination.

If $`x`$ restricts to zero over the division field it factors as a cocycle on $`G`$. On $`K=\ker(G\to S_3)`$ it is a homomorphism to $`M`$ equivariant for conjugation. Since $`x(U)\in (U-1)M`$, we have $`x(U^2)=0`$. Conjugates of $`U^2`$ generate $`K\cap{\rm SL}_2(O)`$. Indeed for every $`1\le a<J`$ the conjugates of $`U^{2^a}`$ span the trace-zero layer modulo $`2^{a+1}`$ after subtraction of 1 and division by $`2^a`$. Over $`\mathbb F_2`$ the two off-diagonal units and the all-ones matrix are such conjugates of $`e_{12}`$. Successive elimination of these layers proves the claim. Thus the restriction factors through $`\det K`$, on which $`G`$ acts trivially. Since $`M^G=0`$ it vanishes. Finally $`H^1(S_3,M)=0`$ by the normal subgroup of order three. This proves injectivity.

As in [`cassels-signs.md`](cassels-signs.md) §2, simplicity and $`{\rm End}_{S_3}(M)=\mathbb F_2`$ now give full simultaneous translations $`M^m`$ over the division field. Chebotarev provides distinct good primes $`\ell_a\notin S`$, $`1\le a\le m`$, with Frobenius conjugate to $`U`$ on $`T`$ and with the evaluations of the mod-two basis in the unramified quotient $`M/(U-1)M`$ equal to the row $`e_a^t`$. Here and below $`e_a`$ is a coordinate vector. Set $`L=\{\ell_a\}`$.

At each such $`\ell`$ the unramified line in $`H^1(\mathbb Q_\ell,T)`$ is the free cyclic quotient $`T/(U-1)T`$, and its quotient in local cohomology is $`T(-1)^{F=1}`$, free cyclic since $`\ell\equiv1\bmod 2^J`$. This follows by inflation-restriction for inertia and the unramified quotient. The same assertions hold at every smaller exponent and reduction is onto both lines. The local Tate pairing with the Weil pairing is symmetric, perfect, and zero on the unramified line. Scale invariants by $`2^J`$ to view them in $`O`$. Choose a generator $`u_\ell`$ of that line and $`s_\ell`$ pairing to 1 with it. The self-pairing of $`s_\ell`$ is even. Indeed reduction gives the local pairing on $`M`$, where the self-cup of a cocycle $`z`$ is the coboundary of $`q(z)`$ for the invariant quadratic form $`q`$ equal to 1 on every nonzero vector. Subtract from $`s_\ell`$ a half of its self-pairing times $`u_\ell`$ to make it isotropic. Use this hyperbolic basis and all its reductions. Write $`u,s`$ also for the two local coordinates. In particular the $`u`$-coordinates of the original Selmer basis form the identity.

## 3. The relaxed group and its specializations

Write $`H=(C_2)^n`$ with generators $`\sigma_i`$, $`R=O[H]`$, and $`\mathcal T=T\otimes_O R`$. Use the diagonal action on this underlying module given by the ordinary action on $`T`$ times
```math
\eta(g)=\prod_i \sigma_i^{\gamma_i(g)},
```
where $`\gamma_i`$ is the additive character of $`d_i`$. At $`S`$ use the ordinary Kummer conditions component by component in the group basis. At odd good places off the directions and $`L`$ use unramified conditions. At primes in the directions $`H^1(\mathbb Q_p,\mathcal T)=0`$ by a filtration with quotients $`M`$ and the three-cycle condition. At $`L`$ place no constraint. Let $`\mathcal H`$ be the group of global classes satisfying these conditions. It is an $`R`$-module. The map
```math
u:\mathcal H\longrightarrow R^m              \tag{3}
```
of unramified **coordinates** is an isomorphism.

First, over $`M`$ a class in its kernel pairs by reciprocity against each original Selmer basis element, forcing all $`s`$-coordinates to vanish as well. It then belongs to $`V`$ with zero evaluation and is zero.

For injectivity over $`R`$, the ideal $`\mathfrak m=(2,\sigma_i-1)`$ is nilpotent. A nonzero kernel would contain a nonzero class killed by $`\mathfrak m`$. We give details of the reduction to $`M`$ since taking invariants of cohomology need not commute with change of coefficients. The joint kernel of the operators $`2,\sigma_i-1`$ on $`\mathcal T`$ is $`M`$, embedded diagonally on the group basis using the inclusion $`A[2]\subset T`$. Map $`\mathcal T`$ into a direct sum of copies of itself by these operators, with image $`W`$. Every subquotient of these modules has a composition series with factors $`M`$, by the powers of $`\mathfrak m`$ and simplicity of $`M`$. Consequently $`H^0`$ of the cokernel vanishes, so $`H^1(\mathbb Q,W)`$ injects into the cohomology of this direct sum. Exactness now lifts our class to $`H^1(\mathbb Q,M)`$.

At $`S`$ projection onto one component and the map to cohomology of $`A`$ show that the lifted class is Kummer. At unramified good places the inertia action is trivial, so unramifiedness descends. At direction primes the small local group vanishes. At $`L`$ inclusion on the hyperbolic coordinates is multiplication by $`2^{J-1}`$ in every component, by compatibility of the reductions with multiplication on torsion. Thus the small class has zero $`u`$-coordinates, contradicting the preceding paragraph.

For surjectivity use the perfect equivariant pairing on $`\mathcal T`$ obtained by taking the coefficient of 1 in the product of the two ring factors times the Weil pairing. The group basis is orthonormal and $`\eta(g)^2=1`$. Off $`L`$ the conditions are self-annihilating. Poitou–Tate duality for varying the conditions at $`L`$ says that the image of $`\mathcal H`$ there is its own annihilator. Its order is therefore $`|R|^m`$. This proves (3).

The proof also works at every lower precision, for any subfamily, and for an individual twist with its ordinary torsion module. For the latter one may use the same argument with just multiplication by 2, since the mod-two module and conditions agree. All the projections reducing coefficients, deleting directions by $`\sigma_i\mapsto 1`$, or specializing $`\sigma_i\mapsto(-1)^{w_i}`$ carry relaxed classes to relaxed classes and commute with $`u,s`$. This holds at a deleted direction prime because cohomology still vanishes there. Uniqueness in (3) thus gives compatibility of the classes with prescribed $`u`$.

## 4. The matrix and the pairing

Set $`\mathcal D=s\circ u^{-1}`$. Reciprocity gives $`\mathcal D^t=-\mathcal D`$ over $`R`$. In fact pairing the graphs at two arbitrary vectors yields zero after taking the identity coefficient, and multiplying the first vector by any group element tests every coefficient. Specialize to get $`D(w)`$. Equation (1) follows from the unramified condition $`s=0`$ at $`L`$ and §3. At precision one every individual twist has $`V`$ with the prescribed evaluation isomorphism, so $`D(w)\equiv0\bmod2`$. The diagonal of any skew matrix over $`O`$ is zero modulo $`2^{J-1}`$.

Here is the identification with the actual pairing. For $`x,y\in V_k(A_w)`$ in our coordinates, choose $`v\in O^m`$ reducing to $`x`$ with $`D(w)v\equiv0\bmod2^k`$. For $`k<J`$,
```math
B_{k,A_w}(x,y)=
                 y^t \frac{D(w)v}{2^k}\pmod 2.                    \tag{4}
```
Division applies to the vector before pairing. Indeed the relaxed class of $`v`$ at precision $`k+1`$ is a global cocycle lift of its double at precision $`k`$, which is a Selmer class lifting $`x`$. In the cohomological pairing against $`y`$ its global obstruction and primitive can both be taken zero. Locally the difference of this lift and a Kummer lift of its double is represented on $`M`$. To make the doubles agree on cochains one can adjust by a coboundary using a half of the adjusting torsion point. Ambiguity in the difference on $`M`$ is Kummer, by the map to cohomology of the curve. At every place off $`L`$ our lift itself is Kummer. At $`\ell\in L`$ the Kummer lift has zero $`s`$-coordinate and the inclusion from $`M`$ multiplies the coordinates by $`2^k`$. The difference thus has singular coordinate $`(D(w)v)_\ell/2^k\bmod2`$. Pairing with the unramified $`y`$ gives (4) by the local hyperbolic bases. Equivalently one can obtain the local Kummer lift by taking a half of a local primitive on the curve as in [`cassels-signs.md`](cassels-signs.md) §4.

For a family satisfying the congruence in §1, the spaces through $`V_k`$ are constant by (1), and the same $`v`$ works throughout in (4). Consequently
```math
B_{k,A_w}= B_{k,A_0}+C_k(w)|_{V_k}.              \tag{5}
```
The index order in (4) causes no issue in (5) over $`\mathbb F_2`$.

## 5. Mixed differences

Expand in the $`O`$-basis $`t_I=\prod_{i\in I}(\sigma_i-1)`$ of $`R`$. If $`\mathcal D=\sum_I D_I t_I`$, then exactly
```math
D(w)=\sum_I(-2)^{|I|}D_I w_I,\qquad
          w_I=\prod_{i\in I}w_i.                                  \tag{6}
```
Here $`D_\emptyset=D(0)`$. This proves the degree assertion in (2). For $`|I|=k`$ the coefficient of (2) is $`D_I\bmod 2`$. In particular it is computable on the subfamily on $`I`$ at group-ring precision one. For $`|I|<k`$, $`D_I\bmod2=0`$ under the congruence in §1, by taking the ordinary alternating mixed difference of the vertex matrices in (6), and using $`D_\emptyset\bmod2=0`$ separately.

## 6. The coefficient of a new direction

Take an old subset $`I`$ of size $`k-1`$ in this family. At precision one on $`I`$, all of $`\mathcal D`$ is zero by §5. Identify the ring with
```math
R_I=\mathbb F_2[t_i:i\in I]/(t_i^2:i\in I)
```
and use the starred module $`M\otimes R_I`$ of [`cassels-induction.md`](cassels-induction.md) §4. The bracket $`[\, ,\,]`$ takes the coefficient of $`t_I`$ in the product of the ring coordinates times the Weil pairing. For basis indices $`a<b`$ let $`X,Y`$ be the relaxed cocycles with $`u=e_a,e_b`$. They have $`s=0`$ at every auxiliary prime. They can be chosen with the fixed original basis representatives as constant coefficients by adding coboundaries. Their bracket cup is locally trivial everywhere by the conditions in §3 and Kummer isotropy, also at $`L`$. Choose a primitive
```math
d\epsilon=X\cup_I Y
```
unramified outside $`S\cup L`$ and the supports in $`I`$, by the argument of the induction note. Define a bit at a new admissible prime $`p`$ by
```math
\lambda_{I,a,b}(p)=\epsilon(F_p)+[X(F_p),F_p*b_p],
              \qquad Y(F_p)=(F_p-1)b_p.                            \tag{7}
```
The action in the last equation is starred and unramified, with the character factors trivial at $`p`$. The linear equation is invertible there. Extend the bit by summing over primes of a new direction.

For any new admissible direction $`*`$, of character $`\delta`$, one has
```math
(D_{I\cup\{*\}}\bmod 2)_{ba}
                          =\lambda_{I,a,b}(d_*).                   \tag{8}
```
This equality holds before requiring the enlarged family to satisfy any higher congruence. In the enlarged ring at precision one take the relaxed cocycle with $`u=e_a`$ and write it $`X+t_* Z`$, using specialization and adjusting a coboundary to obtain the exact old representative. Then $`d_{\rm old}Z=\delta\cup X`$, for the old starred action. Thus
```math
Z\cup_I Y+\delta\cup\epsilon             \tag{9}
```
is a global scalar 2-cocycle. At an auxiliary prime $`\delta=0`$, and the only local contribution is the coefficient of $`t_I`$ in the singular coordinate of $`Z`$ at $`\ell_b`$, since $`Y`$ is unramified with coordinate $`e_b`$. This is exactly the left side of (8) upon summing over $`L`$. At $`S`$ the appended character vanishes and both local classes are Kummer componentwise. At direction primes write $`Y=d_{\rm old}b`$ locally. By the cup differential rule (9) there is cohomologous to
```math
\delta\cup(\epsilon+X\cup_I b).
```
At old primes $`\delta`$ vanishes. At new primes the parenthesis is an unramified character taking the value (7) on Frobenius, so the local invariant is (7). All remaining terms are unramified. Global reciprocity proves (8).

The simultaneous independence argument in [`cassels-induction.md`](cassels-induction.md) §5 applies verbatim to (7). For clarity, the linear actions on the old rings are the same, and the constant translations over the mod-two division field are the same independent basis classes. Inertia at an old prime of $`d_i`$ acts by $`1+t_i`$ in each test containing $`i`$, trivially otherwise. Commuting a pure translation successively with the inertia elements of $`I`$ thus multiplies its translation by $`t_I`$ on supersets and kills it elsewhere. A last commutator with a second translation changes the central coordinate for the specified pair on $`I`$, with possible additional changes only on strict supersets. The translations used here are pure after projection to the linear actions and the fixed cyclotomic conditions, with no requirement on their higher coefficients. The triangular argument adjusts every test, with one per $`(I,a,b)`$. The cyclotomic conditions include splitting at $`L`$. In particular all the bits in a finite such list can be prescribed on the same prime.

## 7. Extension and arbitrary finite patterns

Use the extension induction in [`cassels-induction.md`](cassels-induction.md) §6 with the following precise replacements.

* Goodness through $`k`$ means $`D(w)=D(0)\bmod2^k`$ at every vertex, including for matrices with nonzero lower pairings.
* The polynomial at step $`k`$ is $`C_k`$ on the whole $`m`$-dimensional space. Tests on a subset of size $`k-1`$ use (7). A saved test on a larger old subset is allowed when the precision-one matrix over that subset's group ring is zero. Its value is assigned on primes by (7) with that subset in place of $`I`$.
* At step $`k-1`$, a vertex retains goodness through $`k`$ exactly when every upper-triangle entry of $`C_{k-1}`$ vanishes, by skew symmetry and the spare precision. The degree and mixed coefficient assertions are (6) and (8).

Indeed for $`k=1`$ the congruence is automatic. For $`k>1`$, add temporary directions at step $`k-1`$. Prescribe their saved bits and all degree-$`(k-1)`$ coefficients of $`C_{k-1}`$ involving them. Tests for these coefficients use subsets of size $`k-2`$, disjoint as indices of tests from the saved list. For each old monomial of degree $`h<k-1`$ in each entry the vanishing constraint in the temporary variables has degree at most $`k-1-h`$. Give its top term a block of that many variables, and give each linear saved test a singleton. Old degree-$`(k-1)`$ coefficients already vanish. All other top terms can be zero. The product of the desired Boolean indicators has the monomial of the union of the blocks with coefficient 1. A spare variable fixed to 1 ensures a nonempty product of directions. Thus a selection exists and collapsing it to one direction gives the required extension, since (7) adds on disjoint supports. This proves the assertion of §1 by induction.

In particular, given **any** alternating matrix $`Q`$ modulo $`2^{J-1}`$ with $`Q=0\bmod2`$, there is a nonempty such twist with
```math
D(w)=Q\bmod 2^{J-1}.                \tag{10}
```
At each step $`1\le k\le J-2`$ prescribe disjoint degree-$`k`$ monomials, one per upper-triangle entry of $`C_k`$, and no others of that degree. The same indicator argument realizes the desired next digit of $`Q-D(0)`$ at a vertex. Take that vertex as the next base, retaining the auxiliary primes, coordinates and basis. All later primes split at the preceding supports, so the relaxed groups specialize to the same matrices at the selected vertices by §3. The auxiliary prime construction is never repeated. For $`m<2`$ the only target is zero and any admissible prime suffices.

For example, if $`m=2h`$, choose elementary planes with off-diagonal entries $`2^{a_i},-2^{a_i}`$, $`1\le a_i\le J-2`$. Equation (1) gives zero $`V_{J-1}`$, hence rank zero and
```math
\mathrm{Ш}(A_w)[2^\infty]\simeq
                      \bigoplus_{i=1}^h(\mathbb Z/2^{a_i})^2 .
```
This uses the layer count of [`cassels-higher.md`](cassels-higher.md) §1. For $`m=2h+1`$ append a zero line. One obtains corank at most one, and under the low-corank rank and finiteness input one obtains rank one and the same finite two-primary pattern, since the finite pairing has even multiplicities. The construction supplies no bounds on the size of the twist, no assertion about odd primary groups and no identification of the real BSD quotient.
