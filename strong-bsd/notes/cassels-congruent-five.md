# Paired primes starting with the congruent number 5

Proof attempt. The first quadratic field in §5 gives an explicit rank-two example with the entire two-primary subgroup of Sha determined algebraically, subject to review of the descent and transfer. The arbitrary-height construction determines the finite quotient at two without any converse. Going from that quotient to the full rank and leading term in general uses the preprint hypotheses in §4.

## 1. Parameters and claim

Write $`E_a:y^2=x^3-a^2x`$. Start with $`E_5`$. Use the fields and prime pairs of [`cassels-congruent-tower.md`](cassels-congruent-tower.md), with the following modifications.

* Enlarge each $`\mathcal A_l`$ by allowing arbitrary valuation at places above 5. Require each pair $`q,q'`$ to have the same Legendre symbol modulo 5. Then every block is locally square at 5.
* At each step detect the full two-Selmer space of $`E_5`$ over the preceding field. In the first block take one pair of each sign at 5. Other pairs may be added. In later blocks take enough pairs to detect the classes as in §2 below.

With $`k_i=\omega(n_i)`$, take **$`k_0=5`$** in the formula below. Let $`Q_2(B/F)`$ denote the quotient of $`\mathrm{Ш}(B/F)[2^\infty]`$ by its maximal divisible subgroup. The assertion is
```math
\boxed{\displaystyle
   Q_2(E_5/F_h)\simeq
       \bigoplus_{j=1}^h
       (\mathbb Z/2^j)^{\,2^h(k_{h-j+1}-k_{h-j})+2^{j+1}},
      \qquad \operatorname{corank}_{\mathbb Z_2}
                \operatorname{Sel}_{2^\infty}(E_5/F_h)=2^h.}       \tag{1}
```
If all the rational constituents have rank one, the quotient here is the whole two-primary group and the Mordell–Weil rank over $`F_h`$ is $`2^h`$. We can check this directly for the quadratic example below. The construction permits arbitrarily many cyclic factors of every exact exponent $`2,4,\ldots,2^h`$.

## 2. The descent with a fixed odd factor

For a positive parameter $`m\equiv5\bmod8`$ the local Kummer generators at two in coordinates $`(x,x-m)`$ are
```math
(-1,-5),\quad (5,2),\quad (1,5).
```
The last comes from $`x=1/4`$ since $`1-16m^2`$ is a square in $`\mathbb Q_2`$ and $`1-4m\equiv5\bmod8`$. The displayed classes are independent and the local dimension is three. In particular the first coordinate must have even valuation. At 5 for $`m=5`$ the two torsion generators span by independent valuations. For $`E_5/\mathbb Q`$ normalize a Selmer pair using torsion to be positive with odd entries as in the tower note. This leaves $`1,5`$ as the only possibilities for each entry. At 5 a first entry of 5 would require the second unit part to be nonsquare by the class $`(5,2)`$, impossible. Both remaining pairs occur, since $`(1,5)`$ passes every local test. Thus the Selmer group is spanned by the two torsion generators and $`(1,5)`$. On primes $`3\bmod8`$ the torsion generators and this last class evaluate to
```math
(1,1+[5/p]),\quad ([5/p],1),\quad (0,[5/p])
```
in the same order. Using both values of $`[5/p]`$ detects the whole space.

For later blocks the argument of §2 of the tower note applies to the enlarged squareclass space. The only possible invisible coordinates are 1 and $`-2`$. Different signs are ruled out by reality, and the pair $`(-2,-2)`$ by the first valuation at 2. Therefore the greedy procedure terminates. When choosing a partner one includes the modulus 5 in the cyclotomic conditions. The enlarged governing fields may ramify above 5, which is never a candidate prime.

Let $`d`$ be a product of whole pairs. The rational two-Selmer group of $`E_{5d}`$ still has dimension three. To see this, remove from a representative the rational factors of its valuations $`x_p,y_p`$ at $`p\mid d`$, leaving $`z_0`$ supported at $`-1,2,5`$. At each such $`p`$ compare with
```math
((-1)^{y_p}(5d)^{x_p},\,(-5d)^{y_p}2^{x_p}).
```
Thus (4) of the tower note holds with its matrix $`A`$ replaced by
```math
A'=A+\operatorname{diag}([5/p]).
```
The added diagonal is constant on each pair. The last-pair invariant filtration and the subspace of vectors constant on the pairs are both preserved. Consequently $`I+A'+(A')^2`$ is invertible and has invertible restriction to the subspace of pairwise constant vectors. The right sides are pairwise constant since $`-1,2,5`$ have matching unit evaluations. The solution $`x,y`$ exists uniquely and is pairwise constant. The removed factors are therefore squares at 2, 5 and infinity, as is $`d`$. The conditions on $`z_0`$ at these places are exactly those for $`E_5`$, and it is unramified at every other odd prime. Conversely a starting Selmer pair on $`E_5`$ extends by this unique solution, with the same local checks. This gives the claimed equality of dimensions.

With $`d`$ now a product of blocks after $`i`$, over $`F_{i-1}`$ the common Selmer space of $`E_{5d},E_{5dn_i}`$ is zero. Indeed the invariant-class proof of §4 of the tower note gives $`z_0`$ in the enlarged squareclass space and the same equations with $`A'`$. The matching condition in the later pairs applies also to the enlarged space. After solving, the removed factors are local squares at 5 as well as at 2, infinity and all primes of $`n_i`$. Thus $`z_0`$ is Selmer for $`E_5`$ over $`F_{i-1}`$, and vanishes at the detecting places. This proves the required zero intersection.

## 3. From the counts to the finite quotient

On every rational constituent the two-Selmer dimension is three with two dimensions of rational torsion. In the remaining dimension the sum of the Mordell–Weil rank, the divisible two-primary Sha corank, and the number of cyclic factors in the finite quotient is one. The last term is even by the perfect alternating form. It follows that this quotient vanishes, the Selmer corank is one and the normalized Selmer count at $`2^a`$ is $`2^a`$ for all $`a\ge0`$.

Use (5) of the tower note. Its local calculation is unchanged since 5 splits in every step and all new primes are good. Thus the logarithms of normalized counts obey the same recursion now with $`s_0(a)=a`$. Equivalently, compared to the zero initial function, $`s_h(a)`$ acquires the extra term $`2^h\max(a-h,0)`$. Hence the eventual slope is $`2^h`$, and the drops between consecutive first differences give exactly (1). This uses the structure theorem for the cofinitely generated two-primary Sha group. Its finite quotient contributes a drop of one at its precise exponent for each cyclic factor. Passing from initial slope zero to one reduces the last multiplicity by $`2^h`$, accounting for $`k_0=5`$.

## 4. The conditional leading term and the regulator factor

Assume the local two-converse statement and exact rank-one formula on these rational constituents, including rank equality and finiteness. For the converse see [Goldfelds / build/sections/00-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex), lines 14–19. Only corank one is used. Then $`E_5/F_h`$ has rank $`d=2^h`$ and finite Sha, and its leading term satisfies full BSD. Here is the scalar comparison explicitly.

Use the product formula for the $`L`$-function over the rational twists $`B`$ indexed by all block products. The free point lattice over $`F_h`$ is the direct sum of the rational free lattices of these twists. Indeed at each quadratic step the rational point quotient by the two embedded point groups injects into the zero common Selmer space by the isogeny Kummer sequence. Distinct character spaces are orthogonal by height invariance. In the number field regulator use the canonical logarithmic height with the **sum** of local contributions, equal to $`d`$ times the absolute height. Hence
```math
R_{F_h}=d^d\prod_B R_B .
```
The torsion order is four everywhere by the odd-torsion projection argument and split two-adic test of the tower note. With $`s=k_1+\cdots+k_h`$, all bad places of $`E_5`$ split, so
```math
P_{F_h}=P_{E_5}^{\,d},\qquad
           \prod_B P_B=P_{F_h}\,2^{ds}.
```
Each new prime occurs in half the twists and contributes 4 there by the ramified good-prime component calculation with full rational two-torsion. In the real period include the discriminant factor over $`F_h`$. Each new prime has tame inertia of order two and discriminant exponent $`d/2`$; there is no other ramification. The original minimal differential remains minimal since all bad places split and the others have good reduction. The rational twist periods therefore multiply to the same field factor $`\Omega_{E_5}^{d}/\sqrt{|\operatorname{disc} F_h|}`$.

The odd parts of Sha split by character projectors and restriction–corestriction. Its finiteness over the field follows also from the quadratic isogenies and finite descent. At two, (1) gives
```math
\log_2\#\mathrm{Ш}(E_5/F_h)[2^\infty]=ds-4d+4-hd .
```
Indeed sum the first differences after removing the eventual slope, for indices 1 through $`h`$. The normalized product of the rational arithmetic coefficients divided by the field coefficient **before including Sha** is exactly $`2^{ds}4^{2-2d}/d^d=2^{ds-4d+4-hd}`$. This is precisely the missing two-primary order, since the rational two-primary groups vanish under these inputs. Thus the product gives the asserted field equation. This calculation uses the rational rank-one leading term as an input and does not establish it independently.

## 5. Explicit points and two fields

Take the pairs
```math
n_1=(11\cdot19)(3\cdot67)=42009,\qquad
   n_2=(43\cdot1867)(307\cdot1627)(59\cdot971)=2297258903995201 .
```
The points
```math
(25/4,75/8)\in E_5(\mathbb Q),\qquad
  (2658225/4,4111811775/8)\in E_{210045}(\mathbb Q)
```
are nontorsion by the torsion calculation. Both curves have two-Selmer dimension three, so both ranks are exactly one and both two-primary Sha groups vanish. Thus, independently of the preprint assumptions in §4, the descent and quadratic formula give
```math
\operatorname{rank} E_5(\mathbb Q(\sqrt{42009}))=2,\qquad
   \mathrm{Ш}(E_5/\mathbb Q(\sqrt{42009}))[2^\infty]\simeq(\mathbb Z/2)^2 .
```

Run [`python3 -B cassels-congruent-five.py`](../checks/cassels-congruent-five.py), using the shared binary equations in [`cassels-congruent-tower.py`](../checks/cassels-congruent-tower.py). The point checks use exact fractions. All four rational constituents have Selmer order eight. The first entries of the first block leave respectively 2 and 1 rational classes after successive tests. The first entries of the second block leave 64, 16 and 4 representatives in the first relaxed group. Its last four are precisely the kernel of restriction to $`F_1`$. For this calculation the first relative twist pair on $`E_{5n_2}`$ also has zero intersection by §2. The first-block primes split in the sense that the parameter $`n_2`$ is locally square there, and the second-block primes split in $`F_1`$. Hence the two relevant relaxed groups again use full local conditions only in the first block. Their restrictions have order 64 each and trivial intersection.

Over $`F_2`$ the result is Selmer corank four and
```math
Q_2(E_5/F_2)\simeq
                       (\mathbb Z/2)^{12}\oplus(\mathbb Z/4)^4.
```
This last field calculation alone does not distinguish Mordell–Weil rank from a divisible subgroup of Sha in the two new constituents. The full rank-four and leading term statements for this field use the hypotheses of §4.
