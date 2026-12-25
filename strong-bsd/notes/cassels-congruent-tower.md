# The exact two-primary group in towers for the congruent number curve

Proof attempt. The proposed formula uses finite descent, quadratic transfer, Chebotarev and elementary linear algebra. It does not use an analytic nonvanishing theorem, a Selmer distribution theorem, a leading term conjecture or finiteness of the odd part of Sha. The key point for review is §4, where a condition imposed before choosing the higher primes must still work after twisting by any product of later blocks.

## 1. Statement

Put $`E:y^2=x^3-x`$, $`E_d:y^2=x^3-d^2x`$. Choose successively squarefree positive integers $`n_1,\ldots,n_h`$ of disjoint prime support by §2. Every prime used is $`3\bmod8`$; they come in pairs. Put
```math
F_i=\mathbb Q(\sqrt{n_1},\ldots,\sqrt{n_i}),\quad
        F_0=\mathbb Q,\quad k_i=\omega(n_i)\ (i>0),\quad k_0=4 .
```
The value $`k_0`$ is just a convention in the formula. Then $`[F_h:\mathbb Q]=2^h`$, and the claim is
```math
\boxed{\displaystyle
 E(F_h)=E[2],\qquad
 \mathrm{Ш}(E/F_h)[2^\infty]\simeq
       \bigoplus_{j=1}^{h}
       (\mathbb Z/2^j)^{\,2^h(k_{h-j+1}-k_{h-j})+2^{j+1}} .}       \tag{1}
```
In particular each exact exponent from 2 to $`2^h`$ can have arbitrarily many cyclic factors at once. At every step any sufficiently large even $`k_i`$ is allowed, where the threshold may depend on earlier choices. The first step can use any positive even $`k_1`$.

The proof will give the same formula at height $`i\le h`$, with $`i`$ in place of $`h`$, on **every** $`E_d/F_i`$ where $`d`$ is a product of any subset of $`n_{i+1},\ldots,n_h`$, including the empty one.

## 2. Choosing a block

Suppose the preceding blocks have been chosen. Let $`F=F_{i-1}`$, a totally real multiquadratic field in which 2 splits. For each $`0\le l\le i-1`$, take the finite group
```math
\mathcal A_l=\{x\in F_l^\times/F_l^{\times2}:
                        v(x)\equiv0\bmod2\text{ at every }v\nmid2\infty\}.
```
Finiteness follows from the class group and units with the primes over two inverted. Adjoining square roots of representatives gives a finite Galois extension of $`\mathbb Q`$, since $`F_l/\mathbb Q`$ is Galois and the group is stable. These extensions are unramified over $`F_l`$ at odd places. For the matching condition below let $`\mathcal H`$ be the compositum of the extensions for $`0\le l\le i-2`$ with $`F`$ and $`\mathbb Q(\zeta_8)`$. The group for $`l=i-1`$ is needed for detection, but matching its characters in this block is unnecessary. In §4 a later block is used only for matching at levels strictly below its predecessor.

The new block is a list of successive pairs $`(q,q')`$. Use different primes throughout. For each pair impose the following.

* Both primes split completely in $`F`$ and are $`3\bmod8`$.
* They have the same Frobenius conjugacy class in $`\mathcal H`$. In particular at suitable places over the two primes, all the characters of every $`\mathcal A_l`$ for $`l\le i-2`$ have matching evaluations.
* For every prime $`p`$ in any preceding pair, including earlier pairs of this block, $`(q'/p)=(q/p)`$ in Legendre symbols.

Choose the first entries $`q`$ of enough pairs to detect every nonzero element of $`\operatorname{Sel}_2(E/F)`$. Detection means that at some place over one of these primes the localization is nonzero. Then include further pairs as desired. Given $`q`$, the second entry exists by Chebotarev applied to the class of $`q`$ in the compositum with the cyclotomic field for the preceding primes. In this existence argument even equality of residue classes can be required. The fields are unramified at $`q`$ by construction. Reciprocity implies that $`q q'`$ is a square modulo each preceding prime and that the Legendre symbols of every preceding prime at $`q,q'`$ agree.

Here is why the required first entries exist with the splitting condition. Use the usual full two-descent coordinates on $`E`$, given by $`(x,x-1)`$ away from the roots and the product of the other two factors at a vanishing coordinate. The two-torsion classes $`(-1,-1),(1,2)`$ come from the roots 0 and 1. Every Selmer pair belongs to $`\mathcal A_{i-1}^2`$ by good reduction away from two. Over any place above two the Kummer image equals the span of
```math
(-1,-1),\qquad (1,2),\qquad (1,-3/4).
```
Indeed the last class is obtained from $`x=1/4`$, since $`x^3-x=-15/64`$ is a square in $`\mathbb Q_2`$. The three are independent, and the dimension is three by the local point group structure. At a real place the coordinates have the same sign.

The Frobenius elements over the split field $`F`$ with rational prime $`3\bmod8`$ prescribe values 1 on each of $`-1,2`$ in additive bit notation. They exist since $`\sqrt{-1},\sqrt2,\sqrt{-2}`$ are all absent from $`F`$, the first and last by reality and the second by splitting at 2. In the dual of $`\mathcal A_{i-1}`$ this affine slice annihilates exactly the span of $`-2`$, by binary linear algebra and Kummer theory. Every choice in the slice occurs on some place above a rational split prime by Chebotarev, taking a conjugate place if necessary. This can be done outside any fixed finite set. A pair invisible throughout must therefore have each entry either 1 or $`-2`$. The real condition excludes different signs. The pair $`(-2,-2)`$ fails the constraint on the first coordinate at 2. Thus only the trivial class is invisible. One can choose the primes greedily, lowering the remaining dimension at every choice. At $`F=\mathbb Q`$ the two torsion generators alone span the Selmer group, by the calculation in §3 for parameter one, and a single prime $`3\bmod8`$ detects them simultaneously.

## 3. The rational descents

Let $`d`$ be the product of any collection of whole pairs in the given order, including $`d=1`$. Then $`d\equiv1\bmod8`$. In the common two-Selmer coordinates use $`(x,x-d)`$ for $`E_d`$. Its rational torsion classes from the first two roots are $`(-1,-d),(d,2)`$. Every Selmer pair is supported on $`-1,2`$ and the primes of $`d`$. Multiply by the first torsion class if necessary to make both entries positive, using the real condition. The first now has even valuation at 2 by the local description above since $`d`$ is a square there. Multiply by $`(d,2)`$ if necessary to make the second odd. Thus the pair is represented by positive divisors of $`d`$. For $`d=1`$ this already proves the assertion.

For $`p\mid d`$, the two torsion classes span the local image. They have independent valuation vectors and the local dimension is two. Index the primes of $`d`$ in the given order, write $`x,y`$ for the binary valuation vectors of a normalized pair, and use the bit matrix
```math
A_{pq}=[q/p]\quad(p\ne q),\qquad
       A_{pp}=\sum_{q\ne p}A_{pq}.
```
Brackets denote 0 for a square and 1 for a nonsquare. At $`p`$ the comparison is with
$`((-1)^{y_p}d^{x_p},(-d)^{y_p}2^{x_p})`$ in local squareclasses. Removing the valuations and using $`[-1/p]=[2/p]=1`$ gives
```math
A x=y,\qquad A y=y+x .                      \tag{2}
```

The matrix $`I+A+A^2`$ is invertible. For the last pair $`q,q'`$, rows at these two primes agree on earlier columns and the earlier rows agree in the two last columns. The subspace of vectors equal on the pair is invariant, and the quotient is one-dimensional. On the invariant subspace the earlier coordinates transform by the matrix for the shorter list, since the two extra entries cancel in every earlier row sum and in its diagonal. The kernel of the map to the shorter list is one-dimensional. On the two one-dimensional quotients $`A`$ acts by scalars in $`\mathbb F_2`$, where $`1+t+t^2`$ never vanishes. Induct on the number of pairs. The argument is unchanged after deleting any whole pairs.

Therefore (2) has only the zero solution. The rational two-Selmer group is exactly the two-dimensional torsion image. The torsion classes are independent already at the real place and at 2. This proves rank zero and vanishing of two-primary Sha on the rational constituents, without an analytic argument.

## 4. Why later twists preserve the zero intersections

Fix $`i`$ and write $`F=F_{i-1}`$, $`G=\operatorname{Gal}(F/\mathbb Q)`$. Let $`d`$ be a product of blocks strictly after $`i`$, possibly empty. The assertion is
```math
\operatorname{Sel}_2(E_d/F)\cap
               \operatorname{Sel}_2(E_{d n_i}/F)=0               \tag{3}
```
in the common cohomology. A nonzero intersection would have a nonzero $`G`$-fixed vector $`z`$, since $`G`$ is a two-group acting on a finite binary vector space. Equivalently, count the orbits of its nonzero elements, an odd-sized set.

The primes of $`d`$ split completely in $`F`$. At every place above a given $`p\mid d`$ the two valuation bits of $`z`$ are the same by invariance. Denote them by $`x_p,y_p`$. Remove their rational representatives:
```math
z=(a_0,b_0)
             \left(\prod_{p\mid d}p^{x_p},\ \prod_{p\mid d}p^{y_p}\right)
                         \quad\text{in }(F^\times/F^{\times2})^2 .
```
The pair $`z_0=(a_0,b_0)`$ belongs to $`\mathcal A_{i-1}^2`$, since $`E_d`$ is good at all odd places off $`d`$. In particular the ramification at primes of $`n_i`$ from the other curve introduces no new allowed support in $`z_0`$.

For each pair in $`d`$ choose the two places of $`F`$ supplied by the matching Frobenius condition of §2. At these places the unramified evaluations of $`a_0`$ match, as do those of $`b_0`$. The full local equation for $`z`$ on $`E_d`$, at these chosen places, becomes
```math
A x+y=\alpha,\qquad A y+y+x=\beta ,           \tag{4}
```
where $`\alpha,\beta`$ are the unramified evaluation vectors of $`a_0,b_0`$. This is exactly the local comparison in §3 with the unit contributions retained. Each right side is constant on each pair.

The subspace $`P`$ of vectors constant on each pair is $`A`$-stable. For a vector in $`P`$ the contributions from later pairs in each row cancel along with their diagonal corrections. The two rows of a given pair see identical earlier coordinates and identical sums over earlier primes in the diagonal, and the internal off-diagonal term cancels its own diagonal contribution. Since $`I+A+A^2`$ is invertible on the full space, its restriction maps $`P`$ onto $`P`$. Eliminating $`y`$ in (4) now puts $`x`$ in $`P`$, and the first equation puts $`y`$ there too. Thus both rational representatives removed from $`z`$ are products of whole pairs.

The removed factors are positive and are squares at 2 and at all primes of $`n_i`$, by the ordering and reciprocity in §2. The same holds for $`d`$ at 2. Consequently $`z_0`$ is locally Kummer for $`E`$ at 2 and infinity. Here the twist identification in descent coordinates multiplies $`x,x-1`$ by the square $`d`$, so the local images agree. At all odd places $`z_0`$ is unramified, which is the Kummer condition for $`E`$. Thus $`z_0\in\operatorname{Sel}_2(E/F)`$.

At primes of $`n_i`$ the two local conditions of (3) are transverse. This can also be seen directly from the valuations of the two torsion generators for the ramified twist, while the good curve has the unramified condition. Hence the localization of $`z`$, and therefore of $`z_0`$, is zero there. Detection in block $`i`$ gives $`z_0=0`$ in binary notation. Equation (4) is now homogeneous, forcing $`x=y=0`$. For the empty $`d`$ there are no coordinates to remove and detection alone gives the conclusion. This contradicts the choice of $`z`$ and proves (3).

## 5. The exact orders

All fields $`F_i`$ are totally real and split at two. For every indicated $`d`$,
```math
E_d(F_i)=E_d[2].
```
Indeed the rational points have rank zero over $`F_i`$ by the character decomposition over $`\mathbb Q`$ and §3 on all the rational constituents. There is no odd torsion on any rational constituent. For an odd prime $`\ell`$, reduce at a good prime $`p\equiv3\bmod4,\ p\equiv1\bmod\ell`$ prime to $`2d\ell`$, applying this with the parameter of that constituent. The point count is $`p+1`$ by pairing $`x`$ and $`-x`$ in the cubic character sum, so it is prime to $`\ell`$. Odd torsion over $`F_i`$ splits into the rational twist components by the character projectors since $`[F_i:\mathbb Q]`$ is a power of two. There is no four-torsion since the local torsion generators have independent two-Kummer images at a place over two. Higher two-power torsion is excluded as well.

Write $`S_{2^a}(E_d/F_i)=\#\operatorname{Sel}_{2^a}(E_d/F_i)/\# E_d(F_i)[2^a]`$, so this is now $`\#\mathrm{Ш}(E_d/F_i)[2^a]`$. The quadratic count in [`cassels-tower.md`](cassels-tower.md) (1), with (3) above, gives for every $`a\ge0`$
```math
S_{2^{a+1}}(E_d/F_i)
   =2^{\,2^i k_i-4}
        S_{2^a}(E_d/F_{i-1})S_{2^a}(E_{d n_i}/F_{i-1}).             \tag{5}
```
Indeed each prime of $`n_i`$ splits into $`2^{i-1}`$ places of $`F_{i-1}`$, giving norm dimension two at each place. Primes of $`d`$ split completely in $`F_i`$. The archimedean places and the places above 2 split in the quadratic step. The other places give zero by good reduction and unramifiedness. The correction for the two copies of rational two-torsion is $`-4`$.

Starting from the trivial group at height zero, (5) proves inductively that the same cardinalities occur for every allowed later product $`d`$, and that their logarithms stabilize at level $`a=i`$. Thus the whole two-primary group is finite. If $`s_i(a)`$ denotes its log count at $`2^a`$, then
```math
s_i(a+1)=2^i k_i-4+2s_{i-1}(a),\qquad s_i(0)=0 .
```
The first difference $`s_h(j)-s_h(j-1)=2^h k_{h-j+1}-2^{j+1}`$ for $`1\le j\le h`$ counts the factors of order at least $`2^j`$. For $`j>h`$ the difference is zero. Subtracting consecutive differences, with $`k_0=4`$, gives exactly (1).

## 6. The precise number of pairs needed for detection

For $`l\ge1`$ put $`s_l=k_1+\cdots+k_l`$ and
```math
a_l=s_l-l+\binom l2 .
```
The minimum number of first entries of pairs required by the detection condition in block $`l+1`$ is exactly $`a_l`$. Thus every even $`k_{l+1}\ge2a_l`$ can be used. This sharpness statement concerns this construction with matching prime pairs.

Write $`G=\operatorname{Gal}(F_l/\mathbb Q)`$, $`W=\mathcal A_l^G`$. I claim
```math
\dim W=2+a_l,\qquad
              \dim \operatorname{Sel}_2(E/F_l)^G=2a_l.            \tag{6}
```
For the first assertion use inflation–restriction with coefficients $`\mathbb F_2`$ and identify $`H^1`$ with squareclasses. The image in $`W`$ from rational squareclasses has dimension $`2+s_l-l`$. Indeed the support is restricted to $`-1,2`$ and the $`s_l`$ odd ramified primes, and the relations are the $`l`$ block products. Every such rational class has even valuation over each odd ramified prime.

In $`H^2(G,\mathbb F_2)`$ use the basis of degree-two monomials in the block characters $`\chi_i`$, including squares. At a prime of block $`i`$, inertia maps onto the $`i`$-th coordinate subgroup. Transgression of a class unramified above that prime restricts to zero on this subgroup by naturality for the inertia groups. Thus the image has no square terms.

Every mixed product $`\chi_i\cup\chi_j`$ occurs. Its inflation is the quaternion class of $`(n_i,n_j)`$, zero by local reciprocity and the Brauer local-global theorem. Indeed the two parameters are positive, squares at 2, and each is locally square at every prime dividing the other by the two splitting conditions of §2. Elsewhere both are units at odd primes. Hence there is an invariant class over $`F_l`$ transgressing to this product. At each odd ramified prime of $`F_l/\mathbb Q`$ it is already unramified over $`F_l`$. To see this, a nontrivial invariant character cuts out a quadratic extension over $`F_l`$ Galois over $`\mathbb Q`$ with central kernel. Its extension class is the transgression, as seen by choosing lifts of the elements of $`G`$ and applying the character to their multiplication errors. Over the coordinate subgroup at that prime the extension splits since the mixed product restricts to zero. Thus the preimage there has exponent two. Inertia is cyclic by tameness and surjects onto that coordinate subgroup, so has order exactly two and has trivial intersection with the kernel. At an odd prime outside the blocks, any remaining ramification occurs at all places above the prime by invariance. Multiply by the rational squareclass of that prime to remove it, since the valuation of the rational prime is one there. Doing this at the finitely many remaining odd primes preserves the transgression and puts the class in $`W`$. This proves the first equality of (6).

Now $`W^2`$ already satisfies all odd local conditions for $`E`$. At the split real and two-adic places invariance means just one test of each kind. The real constraint has codimension one and the two-adic constraint has codimension three. This gives the lower bound $`2\dim W-4=2a_l`$ on the second dimension.

For an upper bound, fix one earlier prime $`p_0`$. The classes $`-1,2,p_0`$ are independent in $`W`$ by the rational relations above, since each block has at least two primes. In $`W^*`$ consider the affine slice taking the values $`1,1,0`$ there. It spans a space of dimension $`a_l`$, with annihilator
```math
B=\langle -2,p_0\rangle .
```
Choose a basis of that span from the slice. Each basis vector occurs as evaluation at a prime of the required type by Kummer theory over $`F_l`$ and Chebotarev, exactly as in §2. The restrictions to $`W`$ are the same at all places over that prime by invariance.

No nonzero element of $`B^2`$ is Selmer. In the first coordinate the valuation at 2 rules out a factor $`-2`$, and $`p_0\equiv3\bmod8`$ is neither 1 nor $`-1`$ modulo 8. Thus the first entry must be trivial. In the second coordinate reality then excludes $`-2`$ as a factor, and the allowed odd units when the first entry is trivial have residues 1 or 5, excluding $`p_0`$. Consequently the selected evaluations detect the entire invariant Selmer space, establishing the upper bound $`2a_l`$. They detect the full Selmer group as well: the kernel when **all** places above these primes are tested is $`G`$-stable and cannot be nonzero without a nonzero invariant vector.

Conversely each split prime contributes at most two bits on invariant Selmer classes, and its partner contributes the same two bits if matching is imposed on $`W`$. For the detection rule of §2 only the first entries are counted, so at least $`a_l`$ first entries are necessary regardless of what is imposed on the partners. This proves the stated minimum. No optimality for other choices of primes or towers is inferred.

## 7. A degree-four example

Use the following pairs, in order:
```math
n_1=(3\cdot11)(19\cdot43)=26961,\qquad
 n_2=(59\cdot683)(227\cdot1931)(307\cdot547)=2966241782659681 .
```
All are primes $`3\bmod8`$. The partners agree on the Legendre symbols of all preceding pairs. For the second block the additional matching requirement of §2 involves only $`\mathcal A_0=\langle-1,2\rangle`$, automatic here, and the primes split in $`F_1`$.

For the detection check one may work entirely with rational squareclasses. By §3 and the torsion calculation at a prime dividing $`n_1`$, the first trace image from $`F_1`$ is zero for $`E`$ and also for $`E_{n_2}`$. Indeed the two ground-field Selmer groups in each comparison are torsion and the good and ramified conditions at that prime are transverse, with the torsion of the ramified twist filling its local group. Thus by §3 of [`cassels-tower.md`](cassels-tower.md) the two Selmer spaces over $`F_1`$ are restrictions of the rational relaxed groups. Relax exactly the four primes of the first block. Elsewhere the local conditions agree, since $`n_1`$ is square at the second block and at 2 and infinity.

Run [`python3 -B cassels-congruent-tower.py`](../checks/cassels-congruent-tower.py). The script solves the local binary equations directly for the four rational two-Selmer groups and the two relaxed groups. On the 256 rational representatives of the first relaxed space, imposing zero localization successively at 59, 227 and 307 leaves 64, 16 and 4. The four remaining classes are precisely the restriction kernel generated by $`(n_1,1),(1,n_1)`$. The two restricted relaxed groups each have order 64 and their intersection is trivial. The script also tested the invariant-subspace calculation on 3,125 vectors across all subsets of the five whole pairs.

Here $`k_1=4,k_2=6`$. Formula (1) therefore gives
```math
\mathrm{Ш}(E/\mathbb Q(\sqrt{26961},\sqrt{2966241782659681}))[2^\infty]
          \simeq(\mathbb Z/2)^{12}\oplus(\mathbb Z/4)^8.
```
The finite computations check the rational descents, the restriction images and the local conditions. The counts at four and higher use the transfer argument. The script does not perform an independent four-descent over the biquadratic field.
