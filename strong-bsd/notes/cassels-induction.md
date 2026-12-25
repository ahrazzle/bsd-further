# Prescribing a higher two-primary pairing while retaining the lower Selmer classes

Proof attempt. The main issue for review is the simultaneous construction in §§4–7. It is intended to iterate the mixed difference in [`cassels-cube.md`](cassels-cube.md). It would supply the missing twists at every finite layer of [`cassels-higher.md`](cassels-higher.md). I have not established novelty or obtained an independent check of the induction. This is not a proof of strong BSD.

## 1. Target statement

Let $`A/\mathbb Q`$ have full mod-two image $`S_3`$, let $`M=A[2]`$, and let $`V=\operatorname{Sel}_2(A)`$ have dimension $`m\ge2`$. Fix a finite set $`S`$ of places containing the bad places, 2 and infinity. Enlarge it as needed for fixed congruences. Use the layer spaces
```math
V_i(A)=2^{i-1}\operatorname{Sel}_{2^i}(A)\subset V
```
and the pairings $`B_i`$ of [`cassels-higher.md`](cassels-higher.md) (1), whose radicals are $`V_{i+1}`$. Multiplication in this definition is on coefficients. We use the standard Kummer sequence, local Tate duality and the cohomological Cassels–Tate formula as in the earlier notes. In particular no lifting to the next finite Selmer group is inferred just from rank parity.

**Claim to check.** For each $`j\ge1`$ and each alternating form $`D`$ on $`V`$, there are positive squarefree twists $`A_d`$ with
```math
V_1(A_d)=\cdots=V_j(A_d)=V,\qquad B_{j,A_d}=D.                    \tag{1}
```
Their prime divisors may all be taken to be three-cycles on $`M`$, split in any prescribed fixed cyclotomic field and outside $`S`$, with each a square at every other prime divisor. One can require $`d>1`$. Finite exclusions can thus be made at every step. The argument gives no size or density statement for the final composite $`d`$.

The full mod-two module, its Galois action and its Kummer conditions at level 2 are unchanged by these twists. At a new ramified prime $`p`$, the three-cycle gives $`H^1(\mathbb Q_p,M)=0`$ by local duality and the local Euler characteristic. Exact sequences give the same vanishing for each twisted $`2^k`$-torsion module. At other good odd primes the conditions are unramified. At $`S`$ require the primes to be 1 modulo a sufficiently divisible fixed integer so the twists are locally split. Every field in this construction is over $`\mathbb Q`$. All Galois cochains are continuous and normalized. Unless a larger module is indicated, calculations are over $`\mathbb F_2`$.

## 2. Families of twists and compatible lifts

Fix a base curve which can itself be a twist already selected in the construction, and include all its bad places in $`S`$. A direction is a nonempty squarefree product of new primes of the type in §1. Take directions $`d_i`$ with disjoint supports and with all primes in their union pairwise quadratic residues. Write $`\gamma_i`$ for their additive quadratic characters. Vertices are subsets $`I`$ of the indices, with twist $`d_I=\prod_{i\in I}d_i`$. Say the family is good through $`k`$ if every vertex has $`V_k=V`$. This includes the empty vertex. Subfamilies and changes of base vertex retain this property as an assertion about the same curves.

Fix representative cocycles for an ordered basis of $`V`$. In a family good through $`k`$, for each basis element $`x`$ one can choose $`2^k`$-Selmer cocycles $`X_I`$ with
```math
2^{k-1}X_I=x,\qquad
   X_I=\sum_{R\subseteq I}X[R],\qquad X[R]\in C^1(A[2^{k-|R|}]).
                                                                    \tag{2}
```
Coefficients with $`|R|\ge k`$ are zero. The summation is on the common geometric torsion group with the action varying by vertex. The coefficient at $`R`$ is the ordinary mixed difference $`\sum_{I\subseteq R}(-1)^{|R|-|I|}X_I`$. These choices can extend compatible choices on a specified subfamily obtained by setting some coordinates to zero.

Here are details. At any vertex, the map from $`2^{i+1}`$-Selmer to $`2^i`$-Selmer is surjective for $`i<k`$. Indeed the $`2^i`$-Selmer group has size $`2^{im}`$ for $`i\le k`$, by the Kummer sequence and the layer count in (2) of the higher note. Equivalently, reduction all the way to $`M`$ is onto $`V`$ and its kernel is the preceding Selmer group by the exact coefficient sequences and absence of rational 2-torsion. The local Kummer condition descends on the kernel since it is the kernel of the map to cohomology of the curve. The kernel of reduction by a single factor 2 has size $`2^m`$ by the same argument. For cocycles one can arrange equality after doubling, by adjusting by the coboundary of a half of an adjusting point.

Begin with the fixed $`x`$ at level 2. In passing from exponent $`i`$ to $`i+1`$, choose exact lifts at vertices with $`|I|\le i`$. Their mixed coefficients through degree $`i`$ double to the old mixed coefficients and so have the indicated orders. Set all higher mixed coefficients to zero and sum them as in (2). The cocycle equation holds on every vertex: its action term multiplies a cochain by the sign
```math
\prod_{i\in I}(1-2\gamma_i(g)).
```
Thus any coefficient of degree at least $`i+1`$ in the differential vanishes by the orders in (2) at the new level. Here the factors are ordinary integer signs and the degree of a product uses the union of the index sets. Lower-degree coefficients vanish by the chosen vertices. At $`S`$ the local condition is additive with identical actions. At good odd primes outside all the directions the cochains are unramified, and at the support of any direction the entire local $`H^1`$ vanishes. This proves (2). For extension, use the prescribed lifts and their doubles at the relevant vertices in the subfamily; the higher vertices there are forced by interpolation.

Write
```math
x_R=2^{k-1-|R|}X[R]\in C^1(M),\qquad |R|<k .
```
For a subset $`T`$ let $`\gamma_T(g)=\prod_{i\in T}\gamma_i(g)`$ denote pointwise multiplication. Expanding the cocycle equation at $`R`$ and retaining its highest possible order gives
```math
d x_R=\sum_{\emptyset\ne T\subseteq R}
                             \gamma_T\cup x_{R\setminus T}.          \tag{3}
```
Indeed any overlap of a sign index with a cochain index gives an extra factor two after rescaling, hence zero. The signs disappear on $`M`$. All the $`x_R`$ are unramified outside $`S`$ and the supports indexed by $`R`$. At $`S`$ they are local Kummer classes: the mixed coefficient is locally Kummer on the larger torsion module, so also on the indicated smaller one by the map to cohomology of the curve.

## 3. Degree of the pairing on a good family

For $`x,y`$ in the chosen basis the function
```math
I\longmapsto B_{k,A_{d_I}}(x,y)
```
on the Boolean cube has degree at most $`k`$. For a mixed difference indexed by $`R`$, $`|R|=k`$, the global obstruction appearing in the cohomological pairing is the $`M`$-valued 2-cocycle
```math
\Theta_R=\sum_{\emptyset\ne T\subseteq R}
                         \gamma_T\cup x_{R\setminus T}.             \tag{4}
```
To see this, take halves of each coefficient in (2) separately, using zero for the zero coefficients, and add them at the vertices. These are the 1-cochains lifting the first argument of the Cassels–Tate formula, with differential in $`M`$. The same expansion as for (3), now one exponent higher, gives (4). Coefficients above degree $`k`$ vanish. The second argument of the formula is the **fixed** $`y`$, since it is the common 2-Selmer class on the twists.

For any such mixed difference one may choose a global primitive of $`\Theta_R\cup y`$ independently of the individual primitives by Brauer reciprocity. For $`|R|>k`$ take zero, using $`\Theta_R=0`$. At $`S`$, primitives on the local curves for the first argument and their halves can be chosen additively in the coefficients of (2). In particular the mixed local 1-cochain of degree at least $`k`$ is zero there. At good places away from the directions choose unramified data. At any direction prime $`y`$ is locally a coboundary; the cup with a mixed local primitive of zero is then a coboundary as well. This proves the vanishing above degree $`k`$. The use of a mixed local primitive is justified because the differentials on the values in $`M`$ agree at all vertices.

## 4. The coefficient involving one new direction

Fix a family good through $`k`$ with chosen compatible lifts and a subset $`I`$ of size $`k-1`$. Fix two different basis indices, denoting their representatives by $`x,y`$. Use the finite ring
```math
R_I=\mathbb F_2[t_i:i\in I]/(t_i^2:i\in I),
 \quad t_J=\prod_{i\in J}t_i,\qquad
 \eta(g)=\prod_{i\in I}(1+\gamma_i(g)t_i).
```
In $`M\otimes R_I`$ use the action $`g* a=\eta(g)ga`$ and the invariant pairing given by the Weil pairing extended bilinearly and then taking the coefficient of $`t_I`$. Write this scalar pairing as $`[a,b]`$, and its cochain cup as $`\cup_I`$. Invariance uses $`\eta^2=1`$. Set
```math
X=\sum_{J\subseteq I}x_J t_J,\qquad
                    Y=\sum_{J\subseteq I}y_J t_J .
```
These are cocycles for the starred action by (3). This module has a filtration by copies of $`M`$, so has zero $`H^1`$ at every direction prime. The scalar cocycle $`X\cup_I Y`$ is locally trivial: at $`S`$ it is a sum of cups of Kummer classes, at the direction primes both arguments are coboundaries, and elsewhere it is unramified. Thus choose
```math
d\epsilon=X\cup_I Y .                \tag{5}
```
It can be taken unramified outside $`S`$ and the support of $`I`$ by adding quadratic characters as in [`cassels-signs.md`](cassels-signs.md) §2. This choice is made **before** any additional direction is selected.

At a candidate new prime $`p`$, require that its Frobenius $`F_p`$ act as a three-cycle on $`M`$, and trivially on the prescribed cyclotomic field including the old primes. Thus $`\eta(F_p)=1`$. Solve $`Y(F_p)=(F_p-1)b`$ in the starred module; the solution is unique. Define the bit
```math
L_{I,x,y}(p)=\epsilon(F_p)+[X(F_p),F_p*b].
                                                                    \tag{6}
```
It only uses the fixed field data. The value is conjugacy invariant: for a coboundary $`Y`$ on the cyclic subgroup it is the central coordinate after conjugating $`X,Y`$ to zero on its generator in the group law of (5). Explicitly the law over the linear action $`\rho`$ is
```math
(\rho,X,Y,z)(\rho',X',Y',z')=
   (\rho\rho',X+\rho X',Y+\rho Y',
                         z+z'+[X,\rho Y']).
```
Conjugate by a pure translation with coordinates $`a,b`$ satisfying $`(\rho-1)a=X,(\rho-1)b=Y`$; the resulting central coordinate is $`z+[X,\rho b]`$. Any two conjugations to zero translations give the same coordinate since the action preserves the pairing and $`\rho-1`$ is invertible. This calculation may be made in the full displayed group regardless of the size of the Galois image. Extend the bit additively over the prime factors of a new direction.

**Mixed coefficient formula.** If adjoining a direction $`d_*`$ actually gives a family good through $`k`$, the coefficient in §3 on $`I\cup\{*\}`$ is $`L_{I,x,y}(d_*)`$. This needs no advance assumption of goodness in order to define the bits.

Indeed extend (2) to this larger family. Write $`\delta`$ for the new character, and put $`Z=\sum_{J\subsetneq I}x_{J\cup\{*\}}t_J`$, with the top coefficient zero. Write $`d_*`$ also as a subscript on a differential only in the next formula to mean the starred module action. Equations (3),(4) give
```math
d_*Z=\delta\cup X+t_I\Theta_{I\cup\{*\}}.             \tag{7}
```
Here the cup with $`X`$ uses the starred action. A global primitive of $`\Theta_{I\cup\{*\}}\cup y`$ is
```math
Z\cup_I Y+\delta\cup\epsilon        \tag{8}
```
by the differential rule and (5). This also applies when $`I`$ is empty, with $`Z=0`$.

At $`S`$ the mixed local primitive in the pairing formula vanishes, and (8) has zero invariant by local Kummer isotropy. At the direction primes write $`Y=d_*b`$ locally, so the ordinary $`y`$ is the coboundary of the constant coefficient $`b_\emptyset`$. The cup of the mixed local primitive with $`y`$ is cohomologous to $`\Theta_{I\cup\{*\}}\cup b_\emptyset`$. By (7) this cancels exactly the top-obstruction contribution from $`Z\cup_I Y`$. What remains is
```math
\delta\cup(\epsilon+X\cup_I b).
```
At old primes $`\delta=0`$ locally. At a new prime the parenthesis is an unramified character with value (6), so the local invariant is that bit. Elsewhere everything is unramified away from $`S`$. This proves the mixed coefficient formula. In particular it avoids treating the lift associated with the new direction as if it were known before choosing that direction.

## 5. Independence of a finite list of bits

Fix the old directions and the basis of $`V`$. Allow a list of tests of the construction (5),(6) on various old subsets $`I`$, including tests saved from a family of higher goodness on a smaller set of directions. Each test uses its own legitimate lifts on its subset, always for the same base and with the same representative cocycles at degree zero. Take **at most one test for each** $`(I,x_a,x_b)`$, $`a<b`$. Assume the construction is available for each listed subset. Then a single new admissible prime can take any specified vector of values in these tests.

Use the common finite quotient recording the action on $`M`$, the required cyclotomic coordinates, the basis cocycles, the starred cocycles in the list, and their primitives (5). The product formula of §4 makes this a finite group. As in §2 of the pairing note the joint image of the basis cocycles over the 2-division field is $`M^m`$; this remains true on imposing trivial cyclotomic coordinates since the intersection of the first cocycle field with any abelian extension is contained in the sign field. Enlarge the cyclotomic field to include every fixed splitting condition and each quadratic character of an old direction.

For one target subset $`I`$ and basis pair $`a,b`$, choose $`h,h'`$ acting trivially on $`M`$ and on these cyclotomic coordinates. Prescribe the basis translations of $`h`$ to vanish except at $`a`$, those of $`h'`$ except at $`b`$, with the two remaining vectors pairing to 1. For each $`i\in I`$ choose inertia $`\tau_i`$ at one prime of $`d_i`$ with $`\gamma_i(\tau_i)=1`$. It acts trivially on $`M`$ and has zero other direction characters. Starting with $`h`$, replace it successively by its commutator with $`\tau_i`$ for all $`i\in I`$, obtaining $`k_I`$. Take one last commutator with $`h'`$.

For a listed test on a subset $`J`$ the action of each intermediate element obtained from $`h`$ is trivial. Commuting with $`\tau_i`$ therefore multiplies its starred translation coordinates by $`t_i`$ if $`i\in J`$, and gives zero otherwise. This follows by projecting the group law to translations and using $`1+\eta_J(\tau_i)`$, irrespective of the translations of $`\tau_i`$. Hence the final commutator has trivial linear actions and translations in all tests. It has zero central coordinate in tests with $`I\not\subseteq J`$. For $`J=I`$ the only surviving translation of $`k_I`$ in each slot is $`t_I`$ times the original basis translation of $`h`$. The final central coordinate is
```math
[X(k_I),Y(h')]+[X(h'),Y(k_I)].
```
At $`J=I`$ it equals 1 exactly for the selected pair, also for $`I=\emptyset`$. These elements are triangular in increasing subset size. They therefore adjust every required bit, without ever changing previously adjusted bits of smaller size. This includes tests using different choices of higher coefficients.

Start with a three-cycle on $`M`$ and the identity on the prescribed cyclotomic field, compatible by the sign intersection. Lift to the common quotient, then adjust by these commutators. The adjustment changes (6) by the central bit alone. Chebotarev gives infinitely many primes in the resulting conjugacy class. One may thus impose any further finite exclusions and ensure the new prime splits at all earlier primes used in the construction.

## 6. Adding a good direction with prescribed tests

We prove a stronger extension assertion by induction on $`k`$. Given a family good through $`k`$ on $`n`$ old directions, prescribe any finite list of tests as in §5 with $`|I|\ge k-1`$ on these directions. A test on a larger subset is allowed only if the necessary data were actually constructed, for instance on a subfamily good through $`|I|+1`$. The assertion is that one can adjoin a direction that keeps the family good through $`k`$ and realizes all prescribed bits. All new primes can avoid any fixed finite set and be 1 modulo any required fixed modulus. In particular one can prescribe all top-degree mixed coefficients of $`B_k`$ involving the new direction by listing its $`(k-1)`$-element old subsets. For $`k=1`$ use §5 directly, since goodness through 1 is automatic.

Assume the assertion for $`k-1`$, with $`k\ge2`$. Write $`d=k-1`$. We first enlarge the old family by as many temporary directions as needed, keeping goodness through $`d`$. Two kinds of values can be specified arbitrarily in this temporary family:

1. For every temporary direction, the values of all originally listed tests on it.
2. For every set of $`d`$ directions containing at least one temporary index, every basis entry of the degree-$`d`$ coefficient of $`B_d`$ on that set.

To do so, add the temporary directions successively. For each desired coefficient involving the new index and $`d-1`$ preceding indices, construct the test of §4 on those preceding indices using the current family, good through $`d`$. Add to these tests the original list on the $`n`$ old indices. There is no duplication since the original subsets have size at least $`d`$. The induction hypothesis supplies the next direction, and the mixed coefficient formula gives exactly the specified coefficient. The family restricted to earlier directions has not changed. At the next step one can use new choices of compatible lifts because each realized coefficient is an entry of the actual pairing. Require splitting also at all primes already chosen.

Now encode a product of temporary directions by a Boolean vector $`z`$; the old vertices have coordinates $`w`$. The matrices $`B_d(w,z)`$ have degree at most $`d`$ by §3. For every old subset $`J`$ of size less than $`d`$, and every basis pair, require the coefficient of $`w_J`$ in that entry to vanish at the chosen $`z`$. This is a polynomial condition on $`z`$ of degree at most $`d-|J|`$. Its homogeneous part of exactly that degree can be set arbitrarily by item 2. Old coefficients of degree $`d`$ already vanish because the old family is good through $`k`$; higher ones do not occur. Require also the prescribed external bits, linear functions of $`z`$ by the additivity convention of §4. Their coefficients are free by item 1.

For clarity, no independence of the lower-degree coefficients is needed. Allocate a disjoint block of $`d-|J|`$ new variables to each of the vanishing conditions and set its entire top homogeneous part to the single product of its block. Allocate a separate singleton to each linear test and set its coefficients to select that singleton. There are finitely many blocks, so the requisite number of temporary directions can be fixed before constructing them. For a condition $`f(z)=a`$ take its indicator $`1+f(z)+a`$ over $`\mathbb F_2`$. In the product of all indicators the monomial using every allocated variable occurs with coefficient 1. Every choice using a lower-degree term has smaller total degree even before reducing $`z_i^2=z_i`$. Consequently the product does not vanish identically on the Boolean cube, by uniqueness of multilinear representation. An extra unused temporary direction may be added and its variable set to 1 to ensure a nonempty product. Set all top coefficients involving that spare index to zero and all its external bits to zero. Substitution then leaves the specified top terms unchanged.

Take $`d_*`$ to be the product of the selected temporary directions. Since they have disjoint support, this is a new admissible direction. All its required bits are the sums of those on the selected directions. The vertices with the new direction present have $`B_d=0`$ and $`V_d=V`$, hence $`V_k=V`$. The other vertices are the original family. This proves the extension assertion.

## 7. Obtaining the specified pairing

Start at $`k=1`$ on the base alone. Whenever the base has $`V_k=V`$, the extension assertion builds a family good through $`k`$ with arbitrary degree-$`k`$ coefficients of the entries of $`B_k`$. Construct one disjoint block of $`k`$ variables per basis pair and require the coefficient on that block to be 1 for that entry, all other top coefficients for it zero. This is done sequentially as in item 2 of §6, now using the extension assertion at $`k`$. The product-of-indicators argument shows that any target matrix is attained on some vertex, regardless of all lower coefficients. Use again a spare variable fixed to 1 if the vertex must be nonempty.

Take zero as the target until the required layer, each time replacing the base by the selected twist. Include its prime support in the exceptional set and require splitting there throughout subsequent steps. The original $`M`$, rational 2-Selmer space and basis classes are still the same. The new base has $`V_{k+1}=V`$; this alone is needed to restart the construction. At layer $`j`$ take the given target $`D`$. This proves the proposed (1).

In even dimension one may take $`D`$ nonsingular. The resulting twist would have algebraic rank zero and
```math
\mathrm{Ш}(A_d)[2^\infty]\simeq(\mathbb Z/2^j)^m.           \tag{9}
```
Indeed $`V_{j+1}=0`$ excludes both rational rank and a divisible part, and every earlier layer has dimension $`m`$. This implication from (1) uses no low-rank analytic input. The induction does not control the odd-primary part. In odd dimension a form of radical dimension one only forces two-power Selmer corank at most one; the low-corank rank and finiteness input then gives rank one and $`m-1`$ cyclic factors of order $`2^j`$, by parity.
