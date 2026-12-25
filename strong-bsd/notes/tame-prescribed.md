# Primary groups, pairings and maps at every step of a cyclic tower

There is a way to prescribe different ramification orders in one cyclic extension and still compute all the cyclic factors in the new Tate–Shafarevich group. One can also compute restriction, corestriction and the alternating pairing in the same coordinates. The construction below combines the prime selection of [`tame-alternating.md`](tame-alternating.md) with a choice of complementary local conditions. The arithmetic argument uses finite Galois cohomology only. The last section adds a conditional comparison with complex character values.

## 1. Proposed theorem

Let $`p`$ be odd, $`a\ge1`$, $`A/\mathbb Q`$ an elliptic curve of rank $`r`$. Assume
```math
\operatorname{im}\rho_{A,p^{3a}}=\mathrm{GL}_2(\mathbb Z/p^{3a}),
 \qquad \mathrm{Ш}(A/\mathbb Q)[p^\infty]=0
```
and assume all the geometric component numbers are prime to $`p`$. Fix **any** nonnegative even integers $`k_1,\ldots,k_a`$, with $`r+k_a>0`$. One can avoid any fixed finite list of primes.

There are infinitely many cyclic fields $`F/\mathbb Q`$ of degree $`p^a`$ with the following properties.

* There are $`r`$ distinguished primes of full ramification and $`k_t`$ further primes of ramification index $`p^t`$ for each $`1\le t\le a`$. These are all the ramified primes. Each is a good prime away from $`p`$ and has residue degree one.
* For $`0\le m\le a`$ write $`F_m`$ for the degree-$`p^m`$ field, $`G_m=\operatorname{Gal}(F_m/\mathbb Q)`$. At every level the rank is $`r`$, and the free point index over the base is prime to $`p`$.
* For a prime in group $`t`$ put
```math
h_t(m)=\max(0,m-a+t),\qquad
 H_{t,m}\subseteq G_m,\quad |H_{t,m}|=p^{h_t(m)},\qquad
 Z_{t,m}=G_m/H_{t,m}.
```
The following formula is for **paired Galois modules**. On the right $`G_m`$ permutes the positions in $`Z_{t,m}`$. At each position use $`k_t/2`$ standard symplectic planes with value of each ordered basis pair $`1/p^{h_t(m)}`$ in $`\mathbb Q/\mathbb Z`$. Distinct positions and groups are orthogonal. Omit terms with $`h_t(m)=0`$. Then
```math
\boxed{\displaystyle
 \mathrm{Ш}(A/F_m)[p^\infty]\ \simeq\
      \bigoplus_{t=1}^a\left((\mathbb Z/p^{h_t(m)})[Z_{t,m}]\right)^{k_t}.}       \tag{1}
```
* In these coordinates, for $`m\le n`$, restriction on group $`t`$ is pullback along $`Z_{t,n}\to Z_{t,m}`$ followed by multiplication by $`p^{h_t(n)-h_t(m)}`$. Corestriction is sum over the fibers followed by reduction modulo $`p^{h_t(m)}`$.

For example take $`a=3,\ k_1=k_2=k_3=2`$. At degree $`p`$ there is one plane of exponent $`p`$. At degree $`p^2`$ there are $`p`$ such planes and one of exponent $`p^2`$. At degree $`p^3`$ there are $`p^2,p,1`$ planes of exponents $`p,p^2,p^3`$, respectively. All the order-$`p`$ planes at the top have zero corestriction to the preceding level. The order-$`p^3`$ plane maps onto the order-$`p^2`$ plane there.

## 2. Local coordinates and prime selection

Use $`b=3a,\ B=\mathbb Z/p^b,\ T_b=A[p^b]`$. At each selected prime $`l`$ impose arithmetic Frobenius
```math
U=\begin{pmatrix}1&1\\0&1\end{pmatrix}
                           \quad\text{on }T_b
```
in chosen coordinates. In particular $`l\equiv1\bmod p^b`$. Use two coordinates $`u,s`$ on $`H^1(\mathbb Q_l,T_b)`$.

* The unramified coordinate $`u`$ is on the Kummer line $`T_b/(U-1)T_b\simeq B`$.
* The other line consists of a tame scalar character times an invariant vector in $`T_b^U=B e_1`$, where $`e_1`$ is the first basis vector. Call this the transverse line. Its definition does not depend on the unramified part of this character, since $`T_b^U=(U-1)T_b`$. Restriction to inertia identifies it with the full singular quotient, by $`T_b^{U=l}=B e_1`$ and the unramified exact sequence.

The local invariant of the cup using the Weil pairing, in units of $`1/p^b`$, is symmetric and perfect. Both lines are isotropic, by unramifiedness on the first and the common coefficient $`e_1`$ on the second. Choose the transverse coordinate $`s`$ dual to the first, so the pairing is $`us'+su'`$. All the choices can be used modulo smaller powers by reduction, with the denominator changed accordingly.

Use $`r`$ primes called detectors. The remaining primes, called the additional primes, come in groups of sizes $`k_t`$. Fix a basis of the free rational point group. Require the matrix of its unramified coordinates on the detectors to be the identity, and on the additional primes to be zero. For each additional prime $`i`$ take a global class $`c_i`$ with singular coordinate one there and zero at every other selected prime, Kummer at all other places, and zero unramified coordinates on the detectors. Such a class exists by Poitou–Tate. Its single singular entry annihilates the base $`p^b`$-Selmer group, which consists of the rational points modulo $`p^b`$. Subtracting point classes gives the last condition and makes the choice unique.

For the additional primes impose that the columns of unramified coordinates of the $`c_i`$ there form the matrix
```math
-J,\qquad
     J=\operatorname{diag}\left(\begin{pmatrix}0&1\\-1&0\end{pmatrix},
                           \ldots,\begin{pmatrix}0&1\\-1&0\end{pmatrix}\right),
                                                                         \tag{2}
```
pairing consecutive entries within each group. This prescription is compatible with reciprocity, which makes the matrix alternating. In fact the sum of local cup invariants for $`c_i,c_j`$ is zero, and away from these primes the ordinary Kummer images are isotropic. This argument also gives the zero diagonal since $`p`$ is odd.

Here are details justifying simultaneous realization, including at $`p=3`$. Choose the detectors first. For the next additional prime prescribe the point coordinates and the unramified entries of all previously chosen $`c_i`$. These old classes are Kummer there. Their reductions modulo $`p`$, together with the point classes, are independent by the distinct singular entries and then point independence. Restriction to the subgroup fixing $`T_b`$ remains injective on this span by the central element $`-I`$ acting by negation on $`A[p]`$. The joint homomorphism there onto a product of copies of $`T_b`$ is surjective. Indeed modulo $`p`$ a proper image in a direct sum of simple natural modules would be killed by a nonzero scalar combination of the coordinates, contradicting independence. Now use Nakayama. This allows the prescribed values at a lift of $`U`$, just as in [`tame-alternating.md`](tame-alternating.md) §4. At each new prime first fix its unramified coordinate, then normalize the transverse coordinate by duality before constructing the new global class. Reciprocity supplies the other half of (2).

Also impose that any two selected primes are $`p^a`$-th powers in each other's residue fields. To see the compatibility put $`K=\mathbb Q(\mu_{p^b})`$. Take the compositum $`D`$ over $`K`$ of the $`p^a`$-th roots of the earlier primes and the cyclic degree-$`p^a`$ fields of those prime conductors. The normal subgroup generated by inertia at those primes in $`\operatorname{Gal}(D/\mathbb Q)`$ is $`\operatorname{Gal}(D/K)`$. Indeed the latter embeds by restriction in a product of two cyclic coordinates per prime. Inertia at each earlier prime projects onto both of its coordinates, by total ramification and complete splitting in $`K`$, and trivially onto all the others. Complex conjugation negates the radical coordinate and fixes the cyclotomic one under conjugation. Adding and subtracting, since $`2`$ is invertible, gives both full factors separately. Thus $`\mathbb Q(T_b)\cap D=K`$, since the division field is unramified at all the earlier primes and contains $`K`$.

Consequently $`(U,1)`$ and $`(-I,1)`$ both act on the compositum of the division field and $`D`$. Restricting the joint homomorphism above further to the subgroup fixing $`D`$ as well loses no image. The quotient lost would be acted on by $`-1`$ under $`(-I,1)`$ from the module action and trivially from the action on $`D`$. Apply Chebotarev to a lift of $`(U,1)`$ adjusted by this joint homomorphism. This gives the mutual power conditions and all the required cohomology coordinates. The same argument with just the point classes applies to the detectors.

Multiply primitive characters of order $`p^a`$ at the detectors and order $`p^t`$ at the primes of group $`t`$. This gives a character of order $`p^a`$ by $`r+k_a>0`$. Its field is $`F`$. The mutual power conditions make the decomposition and inertia groups equal at every selected prime, including after passing to any $`F_m`$. Infinitely many systems, giving distinct fields, are obtained by varying the last prime.

## 3. The graph at a finite level

Use the Kummer condition outside the selected places. At all selected places over any $`F_m`$ keep both coordinates. Denote this relaxed group by $`R_m`$. Label positions using compatible primes through the tower and transport coordinates by conjugation. These are permutation coordinates. The stabilizer acts trivially because the extensions are totally ramified locally, inertia acts trivially on the torsion coefficients, and the two coordinate lines are intrinsic. In more detail, choose the same unramified generator at every level, using a Frobenius lift in the local subgroup. The transverse line is obtained from the tame inertia homomorphisms times $`e_1`$. Its restriction to a deeper field is still transverse since an unramified term in $`B e_1`$ is a coboundary. Dualizing the unramified coordinate fixes the transverse normalization. Thus local restriction across a step of ramification index $`d`$ is
```math
(u,s)\longmapsto(u,d s).                    \tag{3}
```
For the second coordinate use adjunction to corestriction on the unramified line, which is multiplication by $`d`$ by the point norm on reduction. This formula also follows by using a compatible tame generator. Globally one repeats these coordinates at all the places above a given place.

The map from $`R_m`$ onto the list of all $`u`$-coordinates is an isomorphism. Its kernel is the Selmer group with the transverse conditions at the selected primes. At the base the relaxed classes are generated by the rational points and the $`c_i`$. Indeed reciprocity with the rational points forces every detector singular entry to vanish, and one can remove every other singular entry by the $`c_i`$. The claimed isomorphism at the base now follows from (2).

If the transverse Selmer group over $`F_m`$ were nonzero it would have a nonzero $`G_m`$-fixed element. Such an element descends to rational cohomology by inflation–restriction, since $`A(F_m)[p]=0`$ by full image and abelianity. By (3) the descended class is transverse at the selected primes. At every other prime the Kummer condition descends. Indeed the kernel of restriction on the $`p`$-primary local Weil–Châtelet group is dual to the corresponding point norm quotient. The extension is unramified there. Norms are surjective on the connected integral subgroup by Lang on the reduction and surjectivity of trace on the successive formal quotients, using completeness. For the connected reduction with Frobenius $`f`$ and extension degree $`d`$, use $`N(f-1)=f^d-1`$ with Lang for $`f^d`$. The norm is surjective on geometric points and every preimage of a rational point is fixed by $`f^d`$. The component groups have order prime to $`p`$. The real places give no odd-primary term. We would obtain a nonzero base transverse Selmer class, a contradiction. Finally local self-duality of the transverse conditions and Poitou–Tate give surjectivity onto the $`u`$-coordinates. This proves the isomorphism. The argument applies at all coefficient levels from $`1`$ to $`b`$, so the resulting matrices reduce compatibly.

Hence the localizations of $`R_m`$ are the graph
```math
s=M_m u .
```
The matrix is equivariant and alternating by global reciprocity. Each detector has one place, and the point columns show that all detector columns are zero. By alternation the rows there are zero as well. Delete the detectors from the matrix, keeping their $`B^r`$ separately as rational points. In particular $`M_0=J`$ on the additional primes since the matrix in (2) is its inverse. The ordinary Selmer group is the kernel of the graph matrix together with the point summand.

## 4. A single matrix above all the graphs

Write $`G=G_a,\ C=B[G]`$ and $`C_m=B[G_m]`$. Subscripts $`i,j`$ refer to individual additional primes and $`t_i`$ to the group containing $`i`$. Put $`H_i=H_{t_i,a}`$, and use the maps
```math
\pi_i:C\longrightarrow B[G/H_i],\qquad
    \iota_i:B[G/H_i]\longrightarrow C,\qquad
                         gH_i\longmapsto\sum_{h\in H_i}gh
```
where $`\pi_i`$ is projection and the displayed rule is for $`\iota_i`$. In the group bases these maps are transpose to one another. Use diagonal sums $`\pi,\iota`$ and similarly $`\pi_m,\iota_m`$ at level $`m`$.

We claim there is a skew-Hermitian matrix $`W`$ over $`C`$, with involution on scalars $`g\mapsto g^{-1}`$, such that
```math
M_a=\pi W\iota,\qquad
 \operatorname{aug}W\equiv J\bmod p,\qquad
 M_m\equiv\pi_m W_m\iota_m\pmod{p^{2a}}                              \tag{4}
```
where $`W_m`$ is the group projection of $`W`$. In particular the last precision holds even at the bottom of the tower.

For the first equality, evaluate a column $`i`$ on the position $`H_i`$ over the top field. This unramified test vector comes by restriction from the fixed field of $`H_i`$, since the corresponding place has a single place above it. By the graph isomorphism its entire relaxed class comes by restriction. At each target position $`j`$, (3) now makes the entry divisible by
```math
|H_i\cap H_j|=p^{\min(t_i,t_j)} .
```
The entry as a vector on $`G/H_j`$ is constant on $`H_i`$-orbits by equivariance. Each orbit sum multiplied by $`|H_i\cap H_j|`$ is $`\pi_j g\iota_i(H_i)`$ for some $`g\in G`$, and these span all the allowed vectors. This gives a lift of every entry, without cancelling a nonunit. Replacing the lift by half its difference from its conjugate transpose gives $`W^*=-W`$, since $`M_a`$ is alternating.

For the last equality let $`R_i`$ be pullback of position vectors from level $`m`$ to $`a`$, and let $`\nu:C_m\to C`$ sum all lifts. Then
```math
\iota_i R_i=\nu\iota_{i,m},\qquad
 \pi_j\nu=p^{t_j-h_{t_j}(m)}R_j\pi_{j,m},\qquad W\nu=\nu W_m .
```
The first equality follows by summing the whole inverse image of a coset. The second counts the lifts in each coset. Applying (3) to the same graph column gives
```math
p^{t_j-h_{t_j}(m)} R_j
       \left(M_m-\pi_m W_m\iota_m\right)_{ji}=0 .
```
Since pullback of vectors is a split injection of $`B`$-modules, the precision lost is at most $`a`$. This proves (4), including the augmentation assertion by taking $`m=0`$.

## 5. Simultaneous reduction of the matrices

Order the groups by increasing $`t`$. There is an invertible block upper triangular matrix $`V`$ over $`C`$ such that
```math
V^* W V=J.                              \tag{5}
```
Indeed $`C`$ is a commutative local ring with nilpotent maximal ideal $`\mathfrak m=(p,g-1:g\in G)`$. By (4) the diagonal blocks modulo $`\mathfrak m`$ are standard alternating matrices and the off-diagonal ones vanish there. The first diagonal block is invertible. Subtract its orthogonal projections from the later columns and do the conjugate row operations. This splits off that block without changing the remaining matrix modulo $`\mathfrak m`$. Proceed in order. For a diagonal block $`J_t+D`$ with $`D^*=-D`$ in $`\mathfrak m^j`$, change basis by $`1-\tfrac12 J_t^{-1}D`$. Direct expansion puts the new error in $`\mathfrak m^{2j}`$. Iteration terminates, proving (5).

The upper triangular shape matters. For $`t_j\le t_i`$, one has $`H_{t_j,m}\subseteq H_{t_i,m}`$ at every level since $`G_m`$ is cyclic. Thus the submodule of $`C_m`$ of vectors constant on the larger cosets lies in the submodule for the smaller cosets. The images of the various $`\iota_{i,m}`$ are exactly these submodules. Therefore $`V_m`$, the projection of $`V`$, preserves the image of $`\iota_m`$, as does $`V_m^{-1}`$. We get an automorphism $`B_m`$ of the position coordinates by
```math
\iota_m B_m=V_m\iota_m.
```
Here and below, transpose on position coordinates uses the ordinary dot product. Combining (4)–(5) and using $`\iota_m^t=\pi_m`$ gives
```math
B_m^t M_m B_m
                      \equiv \bigoplus_t p^{h_t(m)}J_t
                                 \pmod {p^{2a}} .                    \tag{6}
```
The $`J_t`$ pair matching positions in each consecutive pair of primes. The identification of positions is made using the choices preceding (3).

The operators $`B_m`$ commute with pullback of unramified coordinates. Indeed apply the first identity for $`\nu`$ in §4 between the two levels, commute transfer with $`V`$, then use injectivity of the target $`\iota`$. This proves compatibility using one basis change at the top. Choosing arbitrary Smith bases at each level separately would leave compatibility undetermined.

## 6. Reading the group and its pairing

Take coefficients modulo $`p^{2a}`$ in (6). The kernel at a position of group $`t`$ is
$`p^{2a-h_t(m)}(\mathbb Z/p^{2a})`$.
The detector slots are exactly the rational $`p^{2a}`$-Kummer summand. This summand injects at every coefficient level since restriction on the full $`H^1`$ is injective by the absence of $`p`$-torsion. It also gives a saturated lattice in the completed point group. Indeed if a multiple by $`p`$ lies in the base point group, its conjugate differences are $`p`$-torsion. The same argument modulo torsion works since multiplication by $`p`$ is an automorphism of the finite torsion subgroup.

Consequently
$`\operatorname{Sel}_{p^{2a}}(A/F_m)`$
modulo the rational summand is killed by $`p^a`$. There is no space for a larger rank, since any new free generator would give an element of order $`p^{2a}`$ in that quotient by saturation. Thus this quotient is $`\mathrm{Ш}(A/F_m)[p^{2a}]`$. A $`p`$-primary group whose subgroup killed by $`p^{2a}`$ has exponent dividing $`p^a`$ is itself killed by $`p^a`$, by taking multiples of any element of larger order. This proves the group and rank conclusions, including finiteness of the entire specified primary part.

For the pairing use the same matrices at precision $`p^a`$. A position vector $`x`$ with components in $`\mathbb Z/p^{h_t(m)}`$ corresponds to a Selmer class with zero detector coordinates and unramified coordinates
```math
u=B_m\big(p^{a-h_t(m)}x_t\big)_t
                                       \pmod{p^a}.
```
The singular coordinates vanish by (6). For a second such vector $`y`$ use $`v`$ analogously. Lift the first class to the relaxed group modulo $`p^{2a}`$ by lifting $`u`$ arbitrarily to $`\tilde u`$ and using the graph isomorphism. This gives a global cohomology lift, with local Weil–Châtelet entries zero off the selected primes and singular coordinates $`M_m\tilde u`$ at them. These entries are divisible by $`p^a`$ in the chosen coordinates. The finite Cassels–Tate lift formula gives, up to the uniform sign convention,
```math
\frac{\tilde v^{\,t}M_m\tilde u}{p^{2a}}
              =\sum_{t:h_t(m)>0}
                       \frac{y_t^t J_t x_t}{p^{h_t(m)}}
                              \quad\text{in }\mathbb Q/\mathbb Z.     \tag{7}
```
To spell out the first expression, the global lift has zero cochain differential. At each place subtract a Kummer lift of the first class. The remaining class comes from $`A[p^a]`$ by inclusion into $`A[p^{2a}]`$. Pairing it with the second class at level $`p^a`$ is the same as pairing its Weil–Châtelet image with the representing local point, by compatibility of the Weil and Kummer pairings. In coordinates this pairs the singular entry at level $`p^{2a}`$ with any unramified lift of the point and divides by $`p^{2a}`$. The ambiguity in a cohomological preimage under inclusion of the torsion modules comes from a local Kummer boundary, so it pairs to zero with the second Kummer class. This is the calculation of [`tame-alternating.md`](tame-alternating.md) §3 with $`p^a`$ in place of $`p`$. Changes by $`p^a`$ in either lift do not affect (7), by alternation and the two kernel conditions. Now lift using $`B_m`$ at level $`p^{2a}`$ and apply (6). Interchanging the two basis vectors of every plane if necessary gives the specified ordered signs.

Pullback commutes with $`B_m`$, so the unramified scaling $`p^{a-h_t(m)}`$ gives exactly the restriction asserted in §1. Corestriction follows by adjunction for (7), or from the point norm of (3) on each unramified entry. This proves all the simultaneous assertions.

## 7. The conditional analytic comparison at eleven

For $`A:y^2=x(x-10)(x-17)`$ use $`p=11,\ r=2`$, the point and image facts of [`tame-height.md`](tame-height.md), and the proposed compact specialization and ideal comparison of [`tame-transfer.md`](tame-transfer.md). In particular those hypotheses include the vanishing of the rational 11-primary group, which also follows in that argument from the residual cyclotomic calculation. For $`F_m`$ as above and a character $`\chi`$ of exact order $`p^m`$ with $`m\ge1`$, put $`\varpi=\zeta_{p^m}-1`$ and normalize $`v_\varpi(\varpi)=1`$. Write $`\omega_A`$ for the connected period. Then
```math
v_\varpi\left(\frac{\tau(\bar\chi)L(A,\chi,1)}{\omega_A}\right)
          = r + \sum_{t:h_t(m)>0} k_t p^{m-h_t(m)} .                 \tag{8}
```
In particular all these primitive central values are nonzero.

Here are the details of the mixed-order test. The conductor consists of both detectors and the groups with $`h_t(m)>0`$. The residual Selmer group with transverse conditions on this support vanishes by §3 at the base, applied just to these groups. Indeed the classes $`c_i`$ for them already satisfy the ordinary conditions elsewhere and their retained matrix in (2) is a sum of full pairs. The residual strict group also vanishes. By (11) of [`tame-transfer.md`](tame-transfer.md) the residual kernel of the compact two-term differential at this character has one local invariant column per conductor prime. The residual cokernel has the same dimension.

At an active prime $`l`$ of local character order $`p^h`$, set $`s_l=p^{m-h}`$. The character is trivial modulo $`\varpi^{s_l}`$ on its decomposition group and has exact difference of that order on tame inertia. Lift the local invariant column to this precision with global cochain zero. The obstruction at the next order is the connecting image of the transverse class
```math
v_l\cdot\frac{\chi-1}{\varpi^{s_l}}\bmod\varpi ,
```
where $`v_l`$ generates the local invariant line. Indeed this is the coboundary of the chosen local trivialization divided by $`\varpi^{s_l}`$, up to the cone sign. The calculation takes place in characteristic $`p`$, since $`s_l+1\le \varphi(p^m)`$. Each such class spans its transverse line. A relation among these obstruction columns would lift to a global class satisfying precisely the transverse conditions by the localization sequence, contradicting vanishing. For equal local orders this specializes to the argument of §6 of [`tame-transfer.md`](tame-transfer.md).

In a minimal square matrix over the character integers one can therefore choose a basis of lifted columns divisible in the image by the respective $`\varpi^{s_l}`$. After those factors are removed the images are a basis modulo $`\varpi`$. The valuation of the determinant is the sum of the $`s_l`$. The ordinary stabilization factors are units by $`a_{11}=-4`$ and $`\chi(11)\equiv1\bmod\varpi`$. The proposed ideal comparison gives (8).

In the notation of [`tame-plane.md`](tame-plane.md) §3, assuming also the analytic rank on the base, (8) gives the exact rational valuation
```math
v_p(\mathcal B_{F_m}/\mathcal B_{\mathbb Q})
             =\sum_t k_t h_t(m)p^{m-h_t(m)}
             =v_p\#\mathrm{Ш}(A/F_m)[p^\infty].                            \tag{9}
```
Indeed each character orbit of exact order $`p^j`$ contributes the right side of (8) at $`j`$ to the valuation of the product. Each group $`t`$ occurs in $`h_t(m)`$ such orbits, always contributing $`k_t p^{a-t}`$. The $`rm`$ from the detectors cancels the free regulator scaling, by the rank and saturation in §6. All local component factors are $`p`$-units. The base differential stays minimal, the discriminant has support away from $`p`$, the Gauss sums pair to conductors and the torsion and real component factors are $`p`$-units. This also gives rationality of the relative quotient by taking complete character orbits and inverse pairs. The base leading coefficient cancels in (9). Its exact value in rank two remains open.

The companion calculation is in [`tame-prescribed.py`](../checks/tame-prescribed.py).
