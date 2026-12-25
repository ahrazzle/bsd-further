# Lifting the elementary divisors of a nontrivial base Sha

The cyclic construction of [`tame-prescribed.md`](tame-prescribed.md) extends to a finite nonzero $`p`$-primary base group. A place detecting a residual Selmer class coming from Sha has a different effect from one detecting a rational point. In the construction here, each old cyclic exponent increases by one at every step. Independent pairs with smaller inertia can still be prescribed.

## 1. Statement

Let $`p`$ be odd, $`A/\mathbb Q`$ an elliptic curve of rank $`r`$, and assume
```math
\mathrm{Ш}(A/\mathbb Q)[p^\infty]\simeq
          \bigoplus_{j=1}^u(\mathbb Z/p^{e_j})^2,\qquad e_j\ge1 .
```
Thus only finiteness of this primary part is required for its paired decomposition, by Cassels–Tate. Assume that the orders of all geometric component groups are prime to $`p`$. Take $`a\ge1`$, $`E_0=\max(\{0\}\cup\{e_j\})`$, $`c=a+E_0,\ b=3c,\ d=r+2u`$, and assume
```math
\operatorname{im}\rho_{A,p^b}=\mathrm{GL}_2(\mathbb Z/p^b).
```
Let $`k_t\ge0`$ be even integers for $`1\le t\le a`$, with $`d+k_a>0`$.

There are infinitely many cyclic fields $`F/\mathbb Q`$ of degree $`p^a`$, unramified outside $`d`$ distinguished good primes of full inertia and $`k_t`$ additional good primes of inertia order $`p^t`$ for each $`t`$. All these primes are away from $`p`$, have residue degree one and can avoid any fixed finite list. For $`p\ge5`$ any fixed finite set of rational primes can also be required to split completely.

At $`F_m`$ of degree $`p^m`$, $`0\le m\le a`$, the rank stays $`r`$ with free point index prime to $`p`$. Use $`G_m=\operatorname{Gal}(F_m/\mathbb Q)`$ and
```math
h_t(m)=\max(0,m-a+t),\qquad
    Z_{t,m}=G_m/H_{t,m},\qquad |H_{t,m}|=p^{h_t(m)}.
```
As paired Galois modules the proposed formula is
```math
\boxed{\displaystyle
 X_m:=\mathrm{Ш}(A/F_m)[p^\infty]\simeq
  \bigoplus_{j=1}^u(\mathbb Z/p^{e_j+m})^2\ \oplus\
  \bigoplus_{t=1}^a\left((\mathbb Z/p^{h_t(m)})[Z_{t,m}]\right)^{k_t}.}       \tag{1}
```
The first summands have trivial action, and the other summands carry the permutation action. Each ordered pair of factors of exponent $`p^v`$ at one position has standard alternating value $`1/p^v`$ in $`\mathbb Q/\mathbb Z`$, with orthogonality between planes. Terms with $`v=0`$ vanish.

These coordinates can be chosen at once through the tower. On a first summand, restriction from level $`m`$ to $`n\ge m`$ is multiplication by $`p^{n-m}`$, and corestriction is reduction. On the other summands use pullback times $`p^{h_t(n)-h_t(m)}`$ and summation followed by reduction, respectively. In particular, with only the distinguished primes, all of $`X_m`$ is invariant and $`X_m^{G_m}/\operatorname{res}X_0`$ has order $`p^{2um}`$. No leading-term hypothesis enters (1).

## 2. Select primes at residual precision

Use the local lines $`u_l,s_l`$ of §2 of the prescribed tower note at primes $`l`$ where Frobenius on $`A[p^b]`$ is the indicated nonidentity unipotent matrix $`U`$. Use $`B=\mathbb Z/p^b`$. At the base choose a basis of
```math
S=\operatorname{Sel}_p(A/\mathbb Q),
                \qquad \dim_{\mathbb F_p}S=d ,
```
starting with a basis of the rational point classes. Choose the $`d`$ distinguished primes, called detectors below, with the residual unramified evaluation matrix on this basis equal to the identity. Choose the additional primes to have zero evaluation on $`S`$.

As in the prescribed tower note, a global residual class $`c_i`$ with singular entry one at a new additional prime $`i`$, Kummer elsewhere and zero unramified evaluations on the detectors exists by Poitou–Tate. Its singular entry annihilates $`S`$, and the detector isomorphism allows subtraction of a unique element of $`S`$. Choose the successive evaluations on the $`c_i`$ so their unramified matrix at the additional primes is $`-J`$ as in (2) there. This is a sum of complete alternating pairs within each group. The opposite entries and the diagonal follow by reciprocity. These simultaneous prescriptions use only cohomology at $`p`$, including for the old $`c_i`$. An element of $`S`$ need not lift to the Selmer group at $`p^b`$.

For clarity, the Chebotarev step over the field fixing $`A[p^b]`$ uses injection on the residual cohomology by the central $`-I`$. The joint image on the independent residual classes is the full product of copies of $`A[p]`$ by simplicity and scalar endomorphisms for the residual image. Retain the mutual power conditions of §2 of the prescribed tower note. When $`p\ge5`$, also adjoin to the field $`D`$ there the $`p^a`$-th roots of the fixed primes required to split. Over $`\mathbb Q(\mu_{p^b})`$ this enlarged $`D`$ is abelian. Its intersection with the division field is exactly the cyclotomic field since the special linear group over $`\mathbb Z/p^b`$ is perfect. Indeed the elementary matrices generate by row operations, and conjugating by $`\operatorname{diag}(z,z^{-1})`$ for $`z^2-1`$ a unit realizes each elementary matrix as a commutator. For $`p=3`$ with no extra conditions the original inertia argument applies. In either case $`(-I,1)`$ acting on the compositum shows that adjoining $`D`$ loses none of the residual evaluations. Thus a lift of $`(U,1)`$ can be adjusted to realize them. Chebotarev supplies the new prime and the primitive local characters produce the tower as before.

## 3. Vanishing at every coefficient level

At residual precision the base Selmer group with transverse conditions at all the selected primes vanishes. In fact any relaxed class has zero singular coordinates on the detectors by reciprocity against $`S`$. It is then a linear combination of the $`c_i`$ and $`S`$. Requiring the detector unramified entries to be zero kills the $`S`$ part, and $`-J`$ kills the remaining coefficients. This works also if the additional primes are restricted to a union of complete pairs.

Over $`F_m`$ the residual transverse group still vanishes. A nonzero fixed class would descend by inflation–restriction. Outside the selected primes the Kummer conditions descend by unramified norm surjectivity on the $`p`$-part as in §3 of the prescribed tower note. At a selected prime restriction preserves the unramified coordinate by total ramification locally. Thus the descended class would be transverse at the base. Since the group of the extension is a $`p`$-group, this proves vanishing. Global residual invariants vanish at every layer since the commutator subgroup contains $`-I`$, also for $`p=3`$ by the elementary matrices in the commutator subgroup of the full general linear group.

Now fix a layer and a coefficient level $`1<j\le b`$. A nonzero transverse group with $`A[p^j]`$ coefficients would contain a class of order $`p`$. Such a class comes uniquely from $`H^1(F_m,A[p])`$. Indeed for multiplication by $`p`$ onto $`A[p^{j-1}]`$, the subsequent inclusion on first cohomology is injective by absence of global $`p`$-torsion. Off the selected primes a residual class mapping into the Kummer condition is Kummer by the commutative diagram with the Weil–Châtelet group. At a selected prime inclusion multiplies the unramified coordinate by $`p^{j-1}`$, which injects $`\mathbb F_p`$ into $`\mathbb Z/p^j`$. This uses that the Frobenius coinvariant module for $`U`$ is free of rank one at every precision. Consequently this residual class would be transverse everywhere, a contradiction.

By local duality and Poitou–Tate the relaxed groups are therefore graphs $`s=M_m u`$ at all coefficient levels through $`b`$. Their matrices are compatible under coefficient reduction. At the base the matrix modulo $`p`$, with the detectors last, is $`\operatorname{diag}(J,0_d)`$.

## 4. Simultaneous reduction with a nonunit block

Keep *all* detector coordinates. In the matrix construction of §§4–5 of the prescribed tower note, assign inertia exponent $`a`$ to them and place them after the additional groups. The lift $`W`$ of $`M_a`$ is skew-Hermitian over $`B[G_a]`$. Its reduction modulo the maximal ideal is $`\operatorname{diag}(J,0_d)`$. The projection formula gives
```math
M_m\equiv\pi_m W_m\iota_m\pmod{p^{2c}}                \tag{2}
```
at every level since the precision lost is at most $`a\le c`$.

Split off the additional groups one at a time by upper triangular congruence as in (5) of that note. Each pivot is invertible modulo the maximal ideal, so no inverse of a detector block is needed. Reduce the pivot blocks to $`J_t`$ by the same iteration. The result is
```math
V^*WV=\operatorname{diag}(J,W_D).
```
Here $`W_D`$ is skew-Hermitian with zero reduction modulo the maximal ideal. The upper triangular condition again ensures the basis changes descend to the position modules and commute with pullback on the tower. As the detectors are fully ramified, every detector position module is just $`B`$. The maps $`\pi_m,\iota_m`$ there are augmentation and multiplication of the position vector by the group sum. Thus their block in (2) becomes precisely
```math
p^m D,\qquad D=\operatorname{aug}W_D\bmod p^{2c}
```
with $`D`$ alternating. All other blocks are the matrices $`p^{h_t(m)}J_t`$ of (6) of the prescribed tower note, one per position.

At level zero modulo $`p^{2c}`$ the kernel is the ordinary Selmer group, since the additional blocks are invertible. Its module structure is
```math
(\mathbb Z/p^{2c})^r\oplus
                      \bigoplus_j(\mathbb Z/p^{e_j})^2 .
```
This is the Kummer sequence, with the free point summand split over this finite ring, for example by the detector coordinates of the rational points. The projected point columns remain independent modulo $`p`$ in the detector block after the congruence. Indeed at the base they have zero entries in the now invertible additional blocks, and the basis change was invertible. Extend these columns to a basis of the detector module. Their rows and columns of $`D`$ vanish. On the remaining part use alternating Smith form over $`\mathbb Z/p^{2c}`$. It follows that after one more constant detector basis change the block is
```math
0_r\ \oplus\ \bigoplus_j p^{e_j}
                              \begin{pmatrix}0&1\\-1&0\end{pmatrix}. \tag{3}
```
Indeed split off a pair with minimum entry valuation, clear its cross terms and continue. The exponents of the kernel determine the valuations since all $`e_j<2c`$. This single basis change works in $`p^mD`$ at every level. The rational points in these coordinates are still the first $`r`$ detector columns by pullback compatibility.

## 5. Reading the groups and pairings

The kernel at level $`m`$ modulo $`p^{2c}`$ outside the rational point columns has cyclic lengths $`e_j+m`$ and $`h_t(m)`$, all at most $`c`$. As $`A(F_m)[p]=0`$, the inclusion of rational points is $`p`$-saturated. Indeed a $`p`$-division of a rational point over $`F_m`$ is fixed since any Galois difference would be $`p`$-torsion. Any further free rank would contribute a factor of length $`2c`$ to the quotient, impossible. Hence the quotient is $`X_m[p^{2c}]`$ and $`X_m=X_m[p^c]`$, by taking multiples of any hypothetical element of larger order.

For a block $`p^vJ_2`$ at level $`m`$, a pair $`x`$ modulo $`p^v`$ has Selmer coordinates $`p^{c-v}x\bmod p^c`$. Lift to relaxed coordinates modulo $`p^{2c}`$. By the finite Cassels–Tate formula (7) of the prescribed tower note the value on $`x,y`$ is, up to one choice of sign,
```math
(p^{c-v}y)^t p^v J_2(p^{c-v}x)/p^{2c}
                                =y^tJ_2x/p^v\bmod\mathbb Z.
```
It is zero between different blocks. The sign can be normalized simultaneously by switching the ordered coordinates. The unramified coordinates pull back under restriction, giving the asserted scalings. Corestriction follows from adjunction, proving (1).

The finite tests in [`tame-lifting.py`](../checks/tame-lifting.py) compare matrix kernels with (1) under changes of basis and check the norm and pairing identities. They concern the finite linear algebra. The Chebotarev and Selmer arguments require the cohomological inputs above.

## 6. Relative order

Let $`\ell_p`$ denote base-$`p`$ logarithm of a finite $`p`$-group order. Formula (1) gives
```math
\ell_p X_m-\ell_p X_0
         =2um+\sum_t k_t h_t(m)p^{m-h_t(m)} .                       \tag{4}
```
If the cyclotomic comparison of §7 of the prescribed tower note applies to the new curve, with residual dimension $`d`$ and unit ordinary factors, the same right side occurs on the analytic side. The character of order $`p^m`$ now has $`d`$ fully ramified detector columns. The residual strict and transverse groups vanish on its conductor by §3 here. Thus the leading valuation at that character is $`d+\sum_{h_t(m)>0}k_t p^{m-h_t(m)}`$ in uniformizer units, by the same obstruction argument. The free regulator cancels $`rm`$ over the first $`m`$ levels. The excess $`(d-r)m=2um`$ is exactly the first term of (4). A conditional example with $`u=1`$ is worked out in [`tame-13790.md`](tame-13790.md).
