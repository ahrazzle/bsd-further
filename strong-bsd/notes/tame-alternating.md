# Prescribing an alternating pairing in cyclic extensions

Let $`A/\mathbb Q`$ have rank $`r`$ and let $`p`$ be an odd prime. Assume full image on $`A[p^2]`$, all geometric component orders prime to $`p`$, and
```math
\mathrm{Ш}(A/\mathbb Q)[p^\infty]=0.
```
Take a basis $`P_1,\ldots,P_r`$ of the rational free point lattice. We use the ordinary Kummer conditions, local Tate duality, Poitou–Tate duality, and the finite-level description of the Cassels–Tate pairing by lifts from $`A[p]`$ to $`A[p^2]`$.

**Proposed theorem.** For every even $`k\ge0`$ with $`r+k>0`$ there are infinitely many cyclic extensions $`F/\mathbb Q`$ of degree $`p`$, ramified at exactly $`r+k`$ good primes away from $`p`$, such that
```math
\operatorname{rank}A(F)=r,\qquad
  \mathrm{Ш}(A/F)[p^\infty]\simeq(\mathbb Z/p)^k
                     \quad\text{with trivial Galois action}.          \tag{1}
```
The ramified primes can avoid any fixed finite set. One can prescribe an invertible alternating matrix on the displayed group in the basis of local classes specified below. The construction gives the same conclusion for every degree-$`p`$ character ramified at all the chosen primes and nowhere else. Before the invertibility condition one can prescribe an arbitrary alternating matrix, also in odd dimension, on a quotient of invariant Selmer classes by the base points.

No hypothesis on the complex leading coefficient is needed for (1). For instance the rank-two curve of conductor 19040 in [`tame-bockstein.md`](tame-bockstein.md) is available at every odd prime for which the vanishing of the base primary Sha has been checked, subject to the inputs there.

## 1. Two sorts of primes

Write $`T=A[p]`$, $`T_2=A[p^2]`$ and $`W=A[p^\infty]`$. Choose $`r`$ primes $`b_j`$ and a further $`k`$ primes $`q_i`$, all different, good and away from $`p`$. We prescribe their Frobenius on $`T_2`$ up to conjugacy as
```math
U=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
```
Thus each is $`1\bmod p^2`$ by the determinant, and each residue-field point group has cyclic $`p`$-primary part of order at least $`p^2`$. Indeed the fixed spaces on $`T,T_2`$ are cyclic of orders $`p,p^2`$, respectively. Impose
```math
\begin{aligned}
  A(\mathbb Q)/pA(\mathbb Q)&\xrightarrow{\ \sim\ }
                   \bigoplus_{j=1}^r A(\mathbb F_{b_j})/p A(\mathbb F_{b_j}),\\
                   P_j&\in p^2 A(\mathbb Q_{q_i})
                                \quad\text{for every }i,j.            \tag{2}
 \end{aligned}
```
The $`b_j`$ detect the rational point classes. The $`q_i`$ will supply the alternating matrix. We will justify the simultaneous choices in §4.

Take $`F`$ as in the theorem. Such a field exists by multiplying nontrivial order-$`p`$ characters, one modulo each selected prime. Every selected prime is totally ramified. Write $`G=\operatorname{Gal}(F/\mathbb Q)`$. Full image implies $`A(F)[p]=0`$, since the commutator subgroup on $`T`$ contains the elementary transvections.

At a selected prime $`l`$ with unique place $`w`$ over it, the local restriction kernel on Weil–Châtelet classes is
```math
L_l=\ker\big(H^1(\mathbb Q_l,A)\to H^1(F_w,A)\big)
             \ \simeq\ (A(\mathbb F_l)/p A(\mathbb F_l))^\vee.         \tag{3}
```
Use local Tate duality with the point norm. On reduction the norm is multiplication by $`p`$, and every formal point over the base is a norm since $`p`$ is a unit at $`l`$. Thus $`L_l`$ has order $`p`$ and equals the whole local $`H^1(\mathbb Q_l,A)[p]`$. At unramified places the restriction kernel on $`p`$-primary classes is zero. This is the connected integral model argument of [`tame-towers.md`](tame-towers.md) §1, using Lang on the special fiber, trace on successive congruence quotients and prime-to-$`p`$ geometric component orders, also at $`p`$. Infinity contributes nothing.

## 2. Invariant classes

Set
```math
S=\operatorname{Sel}_{p^\infty}(A/F),\qquad
    D_0=\operatorname{res}\big(A(\mathbb Q)\otimes\mathbb Q_p/\mathbb Z_p\big).
```
Inflation–restriction identifies the full $`H^1(\mathbb Q,W)`$ with $`H^1(F,W)^G`$ since $`A(F)[p]=0`$. The preimage of $`S^G`$ consists of classes whose local images in the Weil–Châtelet groups are zero outside the selected primes and lie in (3) there. The kernel of this local map is the base Selmer group, identified with $`D_0`$ by the base Sha assumption. In particular $`D_0`$ is divisible of corank $`r`$.

The global Weil–Châtelet image of such a class is killed by $`p`$, since its multiple by $`p`$ lies in the base primary Sha. By reciprocity its local entries annihilate $`A(\mathbb Q)/pA(\mathbb Q)`$ under the sum of local point pairings. The $`q_i`$ entries automatically do so by (2). Hence the $`b_j`$ entries all vanish by the first isomorphism of (2). We have an injection
```math
S^G/D_0\hookrightarrow\bigoplus_i L_{q_i}.
```

To realize every entry, choose a generator $`\beta_i`$ of $`L_{q_i}`$. In the local Weil–Châtelet group it admits a $`p`$-division $`\beta_i'`$ of order $`p^2`$, since the local $`p`$-primary point group is cyclic of order at least $`p^2`$. Use Poitou–Tate in the form
```math
H^1(\mathbb Q,T_2)\longrightarrow
      \bigoplus_v H^1(\mathbb Q_v,A)[p^2]\longrightarrow
                          \operatorname{Sel}_{p^2}(A/\mathbb Q)^\vee.
```
The tuple supported just at $`q_i`$ with value $`\beta_i'`$ pairs trivially with the last Selmer group, since that group consists of the rational points modulo $`p^2`$ and all these points are locally $`p^2`$-divisible at $`q_i`$. Choose a global preimage $`c_i'\in H^1(\mathbb Q,T_2)`$ and put $`c_i=p c_i'\in H^1(\mathbb Q,T)`$, using $`p:T_2\to T`$.

Then $`x_i=\operatorname{res}c_i`$ belongs to $`\operatorname{Sel}_p(A/F)=S[p]`$. The identification follows from no $`p`$-torsion in $`A(F)`$ and the Kummer descriptions at all places. By construction its local image on the base is the tuple with entry $`\beta_i`$ at $`q_i`$. Thus
```math
S^G=D_0\oplus H,\qquad
                  H=\langle x_1,\ldots,x_k\rangle\simeq\mathbb F_p^k. \tag{4}
```
The choices of the global preimages may change these lifts by point classes. We have made no assertion about ranks over $`F`$ yet.

## 3. Computing the Cassels–Tate pairing

Use the principal polarization, and pull the Cassels–Tate pairing back to $`S`$ via the map to Sha. Use coordinates $`j/p\mapsto j`$ on the values killed by $`p`$. For $`i\ne j`$, write
```math
c_j|_{\mathbb Q_{q_i}}=\kappa_p(P_{j,i}),\qquad
                     P_{j,i}\in A(\mathbb Q_{q_i})/p A(\mathbb Q_{q_i}).
```
This notation uses the local Kummer isomorphism onto the finite condition there. These classes do not depend on global lift choices, by the second condition of (2). Up to the common sign convention for the Cassels–Tate pairing, we have
```math
\boxed{\ \langle x_i,x_j\rangle_F
                         =\langle\beta_i,P_{j,i}\rangle_{q_i}\ }.       \tag{5}
```
The right side is the local Tate pairing of a Weil–Châtelet class with a point. The pairing is alternating, so its diagonal is zero.

Here is the finite-level calculation. For $`x,y\in\operatorname{Sel}_p(A/F)`$ having a global lift $`\widetilde x\in H^1(F,T_2)`$ of $`x`$, take local Kummer lifts $`\widetilde x_w`$ at each place. The Cassels–Tate lift formula sums the local invariant of the Weil cup product of $`y_w`$ with a class in $`H^1(F_w,T)`$ mapping to $`\widetilde x-\widetilde x_w`$ under inclusion $`T\to T_2`$, with a fixed order of the factors. Equivalently, by compatibility of the Kummer and Tate pairings, one pairs the local Weil–Châtelet image of $`\widetilde x`$ with the point representing $`y_w`$ modulo $`p`$. That image is killed by $`p`$, and changing the local lift changes the residual difference only by a Kummer class. This is the special case of the ordinary Cassels–Tate construction in which the global lift exists, so its cochain differential is zero. No finiteness of the full Sha is needed.

Take $`x=x_i,y=x_j,\widetilde x=\operatorname{res}c_i'`$. The local Weil–Châtelet image vanishes except at the unique $`w\mid q_i`$, where it is $`\operatorname{res}\beta_i'`$. Pair there with the restricted point $`P_{j,i}`$, choosing any representative in the local point group. By adjunction with the norm the pairing equals
```math
\langle\beta_i',pP_{j,i}\rangle_{q_i}
                       =\langle\beta_i,P_{j,i}\rangle_{q_i}.
```
This proves (5). Equivalently the right side is the ordinary invariant of $`c_i\cup c_j`$ at $`q_i`$ via the Weil pairing, up to the same sign. At $`q_j`$ the complementary term is its negative by reciprocity, since the degree-one cup with alternating coefficients is symmetric and at the remaining places both ordinary classes are locally Kummer. This also checks the skew symmetry.

## 4. Choosing the entries by Chebotarev

We give the argument including the two layers of point Kummer classes. Suppose the first $`i-1`$ primes $`q_j`$ have already been chosen and the classes $`c_j`$ constructed. On
```math
H_2=\operatorname{Gal}(\overline{\mathbb Q}/
                                                  \mathbb Q(T_2))
```
the combined homomorphism given by the point Kummer classes $`\kappa_{p^2}(P_l)`$ and the $`c_j`$ is surjective onto
```math
T_2^r\oplus T^{i-1}.                  \tag{6}
```
For the reduction modulo $`p`$, the $`\kappa_p(P_l)`$ and $`c_j`$ are independent in global cohomology. Indeed the $`c_j`$ have independent local Weil–Châtelet images and the rational point classes are independent. Restriction to $`H_2`$ stays injective on their span since $`H^1(\mathrm{GL}_2(\mathbb Z/p^2),T)=0`$ by the central element $`-I`$. The joint image modulo $`p`$ is an equivariant submodule of $`T^{r+i-1}`$. Any proper one would be killed by a nonzero equivariant linear combination of the coordinates, by simplicity of $`T`$, scalar endomorphisms and semisimplicity of a direct sum of simple modules. This contradicts independence. Nakayama over $`\mathbb Z/p^2`$ now gives (6).

All the cocycles factor through a finite extension together with the action on $`T_2`$. Given a lift of $`U`$, multiply by elements of $`H_2`$ to adjust all the values at that lift independently by (6). Chebotarev realizes it as arithmetic Frobenius outside any fixed finite list and all old ramification, with a choice of prime over the new prime giving the specified representative.

First use just the point classes to choose the $`b_j`$. At a good prime $`l\ne p`$ with this Frobenius the residual unramified quotient $`T/(U-1)T`$ is one-dimensional and identifies with $`A(\mathbb Q_l)/p A(\mathbb Q_l)`$ by Kummer. Indeed the Kummer condition is unramified and has this dimension. Prescribe the matrix of local point classes to be the identity after choosing the Frobenius coordinates. This gives the first condition of (2).

Next at $`q_i`$ prescribe zero values for the point cocycles on $`T_2`$. They are unramified there, so the local $`p^2`$-Kummer classes vanish, giving the second condition of (2). For each old $`c_j`$, independently prescribe its Frobenius value in $`T/(U-1)T`$. Normalize $`\beta_i`$ by the functional on this quotient which reads the chosen coordinate via local Tate duality. Formula (5) then gives exactly the desired entries against all previous classes, after accounting for the common sign convention. The new global class $`c_i'`$ exists by §2, independently of the future choices and of $`F`$, since $`L_{q_i}`$ is the entire local group killed by $`p`$. This completes the induction.

## 5. Factoring out the divisible point contribution

Assume the prescribed matrix on $`H`$ is invertible, with the empty matrix allowed when $`k=0`$. Put $`S'=H^\perp`$ in $`S`$. The pairing on $`H`$ identifies it with its full dual to $`\mathbb Q_p/\mathbb Z_p`$, so $`S=H\oplus S'`$. This is a $`G`$-stable splitting. The base points $`D_0`$ map to zero in Sha, hence lie in $`S'`$. From (4),
```math
(S')^G=D_0.
```
Taking invariants in a quotient by $`D_0`$ requires another argument.

Suppose $`S'/D_0\ne0`$. It is $`p`$-primary, so its subgroup killed by $`p`$ contains a nonzero invariant vector, by the fixed-vector property for a finite $`p`$-group applied to the span of an orbit. Lift such a vector to $`y\in S'`$, and subtract a member of $`D_0`$ to arrange $`py=0`$, by divisibility of $`D_0`$. For a generator $`\sigma`$ of $`G`$ we then have
```math
(\sigma-1)y=\operatorname{res}\kappa_p(P)\in D_0[p]
```
for some $`P\in A(\mathbb Q)/p A(\mathbb Q)`$, using $`S[p]=\operatorname{Sel}_p(A/F)`$. At the place over each $`b_j`$, the class $`y`$ is in the ordinary Kummer condition. Its point group modulo $`p`$ is exactly $`A(\mathbb F_{b_j})/p A(\mathbb F_{b_j})`$ since the formal group is uniquely $`p`$-divisible. Total ramification makes the $`G`$-action there trivial and restriction on the base point group modulo $`p`$ an isomorphism. Thus $`P`$ has zero image at every $`b_j`$, and (2) gives $`P=0`$. For $`r=0`$ the same conclusion holds without places $`b_j`$.

We obtain $`y\in(S')^G=D_0`$, contradicting its nonzero quotient class. Hence $`S=D_0\oplus H`$. Its divisible part is precisely $`D_0`$, which lies in the point subgroup. As the full point subgroup is divisible, it equals $`D_0`$. This proves (1).

More generally for a prescribed matrix with radical $`J\subset H`$, split off a nondegenerate complement of $`J`$ in $`H`$. For the orthogonal summand $`S''`$ the same argument shows
```math
\dim_{\mathbb F_p}\big((S''/D_0)[p]^G\big)=\dim J.
```
Indeed a fixed quotient class killed by $`p`$ lifts to an invariant by the argument at the detecting primes. The norm kills $`S''/D_0`$, since it factors through the base Selmer group. Thus its dual is a module over $`\mathbb Z_p[\zeta_p]`$ with exactly $`\dim J`$ minimal generators, by reduction modulo the generator minus one and Nakayama. Finite generation follows from the usual cofiniteness of the Selmer group. This need not determine its higher elementary divisors.

## 6. The remaining analytic question

For the even nondegenerate case write $`M=\prod_j b_j\prod_i q_i`$, and let $`\chi`$ cut out $`F`$. With $`\omega`$ the connected real period and $`\pi=\zeta_p-1`$, the expected valuation is
```math
v_\pi\!\left(\frac{\tau(\bar\chi)L(A,\chi,1)}
                                                  {\omega}\right)=r+k.
```
Indeed if the two analytic ranks equal the point ranks, the nonconstant character orbit contributes this valuation to the relative analytic factor before dividing by the extra regulator $`p^r`$, up to $`p`$-units. The free point index is a $`p`$-unit by absence of $`p`$-torsion over $`F`$, and the component numbers, torsion orders and the period and Gauss sum corrections in the relative comparison are $`p`$-units. Formula (1) accounts for $`k`$. This predicts a relative comparison only.

The cohomological construction does not by itself give that valuation. Every new prime here satisfies $`p\mid\#A(\mathbb F_l)`$, so the division by $`a_l-2`$ in the compatible leading form for the other family of primes is unavailable. A separate comparison with the modular symbols is needed.
