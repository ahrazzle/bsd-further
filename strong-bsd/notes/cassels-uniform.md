# Varying a finite Selmer matrix in the presence of a further twist

Proof attempt, using the proposed matrix construction in [`cassels-matrix.md`](cassels-matrix.md). The new point is that one finite family can be used for every additional twist of a specified kind. The family will be chosen using finitely many pairs of primes. The argument is at fixed precision throughout. It gives no effective bounds on the primes.

## 1. Uniformity assertion

Use the curve, ordered basis, set $`S`$, auxiliary primes $`L`$, matrix $`D`$, and precision $`J`$ of the matrix note. Fix $`b\ge1`$ with $`J\ge b+2`$ and put $`a=\binom m2`$. Let $`H`$ be divisible by 8 and by every odd prime in $`S\cup L`$, and include the conductor of the sign field. Let $`\mathcal P`$ consist of all primes off $`H`$ acting as a three-cycle on $`M`$. For positive squarefree products $`u`$ of primes of $`\mathcal P`$ that are locally square at $`S\cup L`$, put
```math
f(u)=(D(A_u)_{ij}/2\bmod 2^b)_{i<j}
                          \in G=(\mathbb Z/2^b)^a .
```
Here $`D(A_u)`$ is the single-curve matrix using the fixed local coordinates. Write $`*`$ between squarefree integers for multiplication modulo squares, with the positive squarefree representative.

**Claim.** Given $`\varepsilon>0`$, there are finitely many mutually disjoint pairs of distinct primes $`p_i^0,p_i^1\in\mathcal P`$ all $`1\bmod H`$ such that for every such $`u`$, and every $`g\in G`$,
```math
\left|\Pr_\omega\!\left[f\left(u*\prod_i (p_i^0p_i^1)^{\omega_i}\right)=g\right]
                               -|G|^{-1}\right|<\varepsilon .      \tag{1}
```
The $`\omega_i`$ are independent fair bits. The primes in $`u`$ may include any of these primes. Also no mutual residue conditions on the primes of $`u`$ are needed. We can require the two primes within each pair to have ratio arbitrarily close to one. Section 4 specifies the permissible sequential choices for the counting application.

## 2. The effect of adding a direction

The group-ring argument of [`cassels-matrix.md`](cassels-matrix.md) §3 and equation (6) work when the quadratic characters of the directions are dependent, subject just to splitting at $`S\cup L`$ and support in $`\mathcal P`$. Indeed the diagonal action through the group ring is still defined and the proof of (3) there uses only a filtration with quotients $`M`$. At **all** primes in the union of supports the local first cohomology vanishes, also after specializations cancel a prime. At other places the local arguments are unchanged. In particular one may append the direction $`u`$, including when it overlaps the earlier supports.

Fix $`1\le k\le b`$. On any family of directions $`d_i`$, viewed as variables $`w_i`$, a component of
```math
f\left(u*\prod_i d_i^{w_i}\right)\bmod 2^k
```
has the following ordinary multilinear polynomial expression over $`\mathbb Z/2^k`$. A monomial $`w_I`$ of degree $`s\ge1`$ has coefficient divisible by $`2^{s-1}`$. The change in this coefficient due to the extra twist $`u`$ is divisible by $`2^s`$, by using the mixed term with its extra index in (6) there. In particular the degree-$`k`$ coefficients are independent of $`u`$, and all coefficients of greater degree vanish.

## 3. A Fourier bound independent of all lower coefficients

For every $`k=1,\ldots,b`$ build a separate family on the original base by §4 below. All primes in different families can be taken distinct. In the notation of (6) of the matrix note require $`D_I\bmod2=0`$ for $`|I|<k`$, and for each entry $`e`$ prescribe
```math
\sum_{|I|=k}(D_I\bmod2)_e w_I
                  =\sum_{\nu=1}^B w_{T_{e,\nu}},
                     \qquad |T_{e,\nu}|=k ,
```
where **all** blocks for all entries in this family are disjoint. The integer $`B`$ will be large. This construction starts each time from the same original curve, retaining the old auxiliary primes. No constancy of the vertex matrices modulo $`2^k`$ is required.

Take a nontrivial character of $`G`$, written
```math
z\longmapsto e^{2\pi i\, c\cdot z/2^k},
                \quad 1\le k\le b,\quad c\not\equiv0\bmod2.
```
Vary the $`k`$-th family, absorbing every other twist into $`u`$. Write $`P(w)=c\cdot f(u*\prod_i d_i^{w_i})/2^k`$ in $`\mathbb R/\mathbb Z`$. Its ordinary coefficients for degree $`s\ge1`$ belong to $`2^{-(k+1-s)}\mathbb Z/\mathbb Z`$. Stronger divisibility is needed for the lower terms to disappear after $`k`$ additive differences on the Boolean cube. Here this stronger divisibility holds: for $`s<k`$ the unperturbed coefficients of $`f`$ are divisible by $`2^s`$ by $`D_I\bmod2=0`$ for $`|I|=s`$, and the perturbations by $`2^s`$ by §2. Thus in $`P`$ they belong to $`2^{-(k-s)}\mathbb Z/\mathbb Z`$ when $`1\le s<k`$.

For precision, the $`k`$-fold additive difference of $`2^{-l}w_I`$ vanishes modulo one if $`|I|+l-1<k`$ and $`l\ge1`$. Replacing a bit by its flip substitutes $`1-w_i`$. In the difference the coefficient of the old full monomial is zero or $`-2`$, and the remaining terms lose degree. This proves the assertion by induction, with constants killed in one difference. Hence only the top terms of $`P`$ remain, each with coefficient $`1/2`$ on those blocks whose entry has odd $`c_e`$. For $`k`$ independent uniform directions $`h_1,\ldots,h_k`$ in the Boolean cube, the $`k`$-fold difference on one block is $`1/2`$ times the determinant over $`\mathbb F_2`$ of the matrix of those directions on that block. This follows by expanding the product, using every direction exactly once.

Repeated Cauchy–Schwarz on the finite group, or its elementary cube inequality, gives
```math
\left|\mathbb E_w e^{2\pi iP(w)}\right|^{2^k}
 \ \le\ \mathbb E_{w,h_1,\ldots,h_k}
               e^{2\pi i\Delta_{h_1}\cdots\Delta_{h_k}P(w)}
 \ \le\ (1-2\delta_k)^B,\qquad
              \delta_k=\prod_{j=1}^k(1-2^{-j}).                   \tag{2}
```
Indeed one replaces the square of an average by the average of its multiplicative differences and uses Cauchy–Schwarz in the already chosen directions at each repetition. Disjoint blocks give independent uniform matrices, with nonsingularity probability $`\delta_k`$. At least $`B`$ blocks occur. For $`k=1`$ the bound is zero. Taking $`B`$ sufficiently large works for the finite list of characters, and Fourier inversion gives (1) when choosing the constructed directions independently.

## 4. Direct construction using pairs of primes

Only §6 of [`cassels-matrix.md`](cassels-matrix.md) and the simultaneous test argument in [`cassels-induction.md`](cassels-induction.md) §5 are needed here after the matrix is constructed. In particular there is no extension induction on the exponent for this application.

For the family at $`k`$, add the $`kaB`$ variable directions successively. Each new direction is a product of just two primes. For every subset $`I`$ of previous indices with $`|I|\le k-1`$ the precision-one matrix over the group ring on $`I`$ is identically zero. Indeed all its coefficients have already been set to zero, including the constant term by the original mod-two condition. For each such $`I`$ and basis pair we can therefore use (7),(8) of the matrix note. The proof there needs only this vanishing on $`I`$ to construct the test, and gives the new mixed coefficient at precision one for **any** admissible added direction. The result is independent of any higher goodness property. Prescribe zero for the coefficients involving the new index of size less than $`k`$, and the specified coefficients of §3 for those of size $`k`$. Distinct subsets and pairs have simultaneously prescribable bits by the commutators of the induction note.

Choose two primes with all test values zero at the first and the required vector at the second, using the same fixed test data. Their product has the required bits by additivity. The imposed congruences ensure that every old prime splits quadratically at both and conversely. There is no need to arrange quadratic reciprocity between the two members of this new pair. In §6 of the matrix note the parenthesis evaluated at either prime uses only old data. In subsequent tests each other direction is split at each member of this pair. The three-cycle cohomology vanishing at the separate primes continues to hold, and the commutator argument can use inertia at either one.

This constructs all families using $`R=aB\,b(b+1)/2`$ pair choices in total. Varying one family and conditioning on the others gives exactly the situation of §3, so (1) follows. All prescribed data at a call are fixed before the two primes are selected. For each member one may use a single positive-density conjugacy class in the same fixed field at that call. The two classes can be identical. Later fields are allowed to depend on both choices.

For later use, each call may restrict to an infinite disjoint list of candidate pairs with ratio in $`[1,1+\eta]`$ in either size order, for any fixed $`\eta>0`$, and with divergent sum of reciprocals of the larger primes. Indeed in successive intervals $`[Y,(1+\eta)Y)`$ with geometric endpoints, the Chebotarev prime number theorem gives $`\gg_\eta Y/\log Y`$ disjoint pairs by matching the two classes, or by pairing consecutive members in a single class. This gives a divergent harmonic series over the intervals. Finite prior exclusions cause no problem. The bound (2) is uniform over all permitted choices. In particular one can choose such pairs sequentially in a finite branching procedure, without fixing future test fields before earlier choices are made.

The companion calculation is in [`cassels-uniform-check.cc`](../checks/cassels-uniform-check.cc).
