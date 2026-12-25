# Recovering the real coefficient from the joint tame tangents

Proof proposal for $`E:y^2=x^3+x^2-25x+39`$ over $`\mathbb Q`$, $`K=\mathbb Q(\sqrt{-151})`$, $`p=5`$. The point of the argument is that **no generator of a principal ideal needs to be chosen**. A family of labeled projective tangent spaces suffices. Every coefficient of the Euler product can be read to a specified precision by finite group operations. In particular the real leading coefficient is determined by those tangent data, without assigning a complex value to a five-adic unit.

Use the cohomological and rank inputs of [`direct-witness.md`](direct-witness.md), the local row of [`ordinary-witness.md`](ordinary-witness.md) §1, and the cup and prime prescriptions of [`leading-unit.md`](leading-unit.md) §3 at finite $`5`$-power precision. For the version from analytic principal ideals use also the proposed ordinary comparison there. These are explicit inputs under review. Equivalently the projective data can come from the common finite Heegner moments and their Kummer unit comparison. The reconstruction does not require the anticyclotomic derivative on the genuine line to be nonzero. It needs the **joint** tame directions, with their arithmetic labels. A bare one-variable ideal, a list of unlabeled dimensions, or a single conductor would not supply these data.

This argument recovers the analytic side. It does not derive an identification with the determinant of the real height pairing or with the full order of Sha.

## 1. The data and the scalar function they supply

Let $`G=G_{\mathbb Q}`$, $`G_K=\operatorname{Gal}(\overline{\mathbb Q}/K)`$, $`T=T_5E`$, and write $`\rho:G\to\operatorname{GL}(T)`$. Fix a compatible basis of the roots of unity of five-power order and denote the Weil pairing in this basis by $`e`$. Take $`S`$ over $`2,5,17`$ and infinity. For each finite $`v\in S`$ fix a generator of $`v^7`$, including conjugates in the list. Adjoin to $`K`$ all five-power roots of unity and all five-power radicals of the list. Write $`H`$ for the absolute Galois group over that field. It is normal in $`G`$, and the extension of $`K`$ used here is solvable. Write
```math
\mathcal D=\{g\in H:\det(\bar\rho(g)-1)\ne0\}.
```
The labeling data use this residual admissibility test. At primes $`q\equiv1\bmod5`$ it is exactly the good-prime condition $`5\nmid\#E(\mathbb F_q)`$.

For each finite list of elements $`g_j\in\mathcal D`$, take distinct good split primes with the corresponding Frobenius prescriptions to increasing finite precision. We retain a choice of place and compatible roots for each test. Normalize each tame logarithm by its first-place cup with the unramified unit cocycle in that root basis. Chebotarev on finite quotients and the fixed radicals give the logarithms of the required depths trivial at the fixed support. Indeed the split order kernel is $`\mathbb F_q^\times`$, the class number seven is prime to five, and the chosen principal generators are five-power residues to the required depth. At any finite test only finitely much cochain data and finitely many radicals are imposed. No prime splitting in an infinite extension is needed.

Adjoin a fixed pair of controls spanning the mixed entries residually. In the all-Kummer model on the tame slice, use the sign order $`+,+,-`$. Its alternating differential has zero constant matrix and signed column
```math
W=(J_{23},-J_{13},J_{12})^{\mathsf t}.
```
By the witness inputs the plus point lattice has rank two, the minus lattice has rank one, and there are no five-primary Sha blocks. The constant logarithm row $`\lambda`$ at $`w`$ is primitive on the plus lattice. Let $`x`$ be the Kummer cocycle of the plus vector with coordinates $`(-\lambda_2,\lambda_1)`$ in the chosen basis, and $`y`$ that of a minus generator. These are independent modulo five. Choose cocycles satisfying $`cx=x,\ cy=-y`$ by averaging.

The linear coefficient of $`\lambda W`$ in a direction is the corresponding alternating matrix entry on $`x,y`$, since $`J_{12}`$ has no linear term. Its **projective** coefficients are recovered by any one of the following inputs.

* For the strict/full principal determinant ideal, the first nonzero part on the tame slice is a nonzero scalar times the square of this linear form. The same holds for the analytic principal ideal under the ordinary comparison. A ratio to a nonzero anchor coefficient is the mixed coefficient divided by twice the anchor's square coefficient. Use an anchor primitive modulo five, so this works at every precision. Extending the coefficient DVR does not affect the ratios.
* For the jointly weighted points in a single finite tuple, localize at $`w`$ by the integral logarithm. The unit comparison $`Z=gW`$ for the point column has $`g(0)`$ a unit. Its first derivatives after localization give the same ratios. All directions must be compared inside a common tuple, retaining the same controls. At precision $`5^m`$ the first derivatives use the depth bound for degree one in the direct witness. The local and comparison basis changes multiply the leading form by a common unit.

Here is the resulting scalar function. Choose an integral cochain $`U`$ on $`G_{K,S}`$ with $`dU=x\cup y`$ in $`\mathbb Z_5(1)`$. Existence follows from local Kummer orthogonality and injectivity of scalar localization at each $`5^m`$, since the class number is prime to five. Passage to the inverse limit uses finiteness of the scalar degree-one groups at each finite level. Choose $`cU=-U`$ by averaging. On $`H`$, write $`A_g=\rho(g)`$, so $`\det A_g=1`$. The labeled ratios give the values, up to one common five-adic unit, of
```math
F(g)=U(g)-e\big((A_g-1)^{-1}x(g),y(g)\big)
                                   \qquad(g\in\mathcal D).         \tag{1}
```
Indeed at the first place the compact cup computation of the cited §3 uses the unramified primitive $`(A_g-1)^{-1}x(g)`$ and the scalar primitive $`U`$. The replacement of $`y`$ by $`cy`$ and the conjugate subtraction give the factor $`-2`$ up to a common sign. This uses that the cochains are eigenvectors for conjugation and the first-place logarithm was normalized. The same computation works over $`\mathbb Z/5^m`$ since $`A_g-1`$ is a unit matrix there. At each precision a choice of $`U`$ changes by an $`S`$-unit Kummer character, zero on $`H`$ by the radicals and the prime-to-five class number. Specializing control variables to zero returns the central Kummer basis by inflation. Consequently the same anchor can be used in every tuple, yielding a single normalized function $`F/F(g_*)`$ with $`F(g_*)`$ a unit. We keep the notation $`F`$ for (1), since all tests below are unchanged by its common unit multiple.

The data in the theorem can therefore be specified precisely as the residual admissible set and the common projective tangent table for these labeled tests at all depths. The arithmetic group law and conjugation action on the labels are part of the data. The new reconstruction starts with that table, without using $`\rho`$ beyond residual admissibility.

## 2. Two image facts for the proof

The following facts justify the decoding. At 17 the multiplicative reduction has discriminant valuation one. The Tate curve description over the unramified splitting extension gives all upper unipotents with entries in $`\mathbb Z_5`$ from inertia. The residual representation over $`K`$ is irreducible by the good-prime check of [`determinant-example.md`](determinant-example.md) §1. A conjugate therefore supplies a second unipotent subgroup whose fixed line is independent modulo five. In the basis of the two primitive lines these give all upper and lower unipotents. They generate $`\operatorname{SL}_2(\mathbb Z_5)`$ by elementary row operations. This latter group is perfect, since conjugation by $`\operatorname{diag}(2,1/2)`$ scales the upper parameters by four and the lower ones by $`1/4`$, with the differences from one units. The solvable extension defining $`H`$ cannot remove this subgroup, and the determinant is trivial there. Consequently
```math
\rho(H)=\operatorname{SL}_2(\mathbb Z_5).
```

Write $`N_0=\ker(\rho|_H)`$. The evaluation
```math
N_0\longrightarrow T\oplus T,\quad
                     \xi\longmapsto (x(\xi),y(\xi))               \tag{2}
```
is surjective. Indeed the restrictions of the two residual classes are independent. The quotient $`G_K/N_0`$ has normal subgroup $`H/N_0=\operatorname{SL}_2(\mathbb Z_5)`$, with zero invariants and zero first cohomology on the residual plane by the central scalar $`-1`$. Inflation–restriction gives the required injectivity. A proper submodule of two copies of this absolutely simple residual plane would imply a dependence of the evaluations. Finally (2) is additive with compact image, so surjectivity modulo five implies surjectivity over $`\mathbb Z_5`$.

## 3. An intrinsic test at finite precision

For $`r\ge1`$ put $`m=3r-2`$. Use only $`F\bmod5^m`$. Call $`\xi\in H`$ admissible for the following calculation if
```math
\mathcal D\xi=\mathcal D,\qquad
  \Delta_n^3 F(g\xi^n)|_{n=0}=0\bmod5^m
                                    \quad\text{for all }g\in\mathcal D,    \tag{3}
```
where $`\Delta f(n)=f(n+1)-f(n)`$. Let $`N_r^*`$ denote this set. It need not be treated as a subgroup. The claim is
```math
N_0\ \subseteq\ N_r^*\ \subseteq\
                    \{\xi\in H:\rho(\xi)\equiv1\bmod5^r\}.         \tag{4}
```
On $`H`$ the identity $`dU=x\cup y`$ says
```math
U(gh)=U(g)+U(h)-e(x(g),A_g y(h)).
```
For $`\xi\in N_0`$ the vector evaluations on $`\xi^n`$ are linear in $`n`$, its scalar evaluation is quadratic, and $`A_{g\xi^n}=A_g`$. This proves the first inclusion.

The right stabilizer of the residual admissible matrices in $`\operatorname{SL}_2(\mathbb F_5)`$ is trivial. Indeed it also stabilizes the complementary trace-two matrices. Multiplying the identity and the upper and lower unipotents by a stabilizer element forces its trace to be two and both off-diagonals to vanish. The determinant then gives identity. Thus $`C=\rho(\xi)`$ is identity modulo five for any $`\xi`$ satisfying (3).

To use the cubic test consider arbitrary $`\xi_1,\xi_2\in N_0`$ with
$`(x(\xi_1),y(\xi_1))=(v,0)`$, $`(x(\xi_2),y(\xi_2))=(0,w)`$.
They exist by (2). For $`h\in\mathcal D`$, (1) gives
```math
F(\xi_1\xi_2h)-F(\xi_1h)-F(\xi_2h)+F(h)
         =-e(v,w)-e\big((A_h-1)^{-1}v,w\big).                    \tag{5}
```
These translations are used only to prove (4). The decoder need not be told which elements are in $`N_0`$. Apply (3) to all four terms at $`h=g\xi^n`$. By nondegeneracy of $`e`$ and the image facts this forces
```math
\Delta_n^3(BC^n-1)^{-1}|_{n=0}\equiv0\bmod5^m           \tag{6}
```
for every $`B\in\operatorname{SL}_2(\mathbb Z_5)`$ with $`B-1`$ invertible.

Suppose $`C=1+5^aX`$ with $`1\le a<r`$ and $`X`$ nonzero modulo five. The residual $`X`$ has trace zero. Put $`D_B=(B-1)^{-1}B`$. Multiply (6) on the right by $`B-1`$, and expand
```math
(1+D_B(C^n-1))^{-1}
```
through order three in $`5^a`$. Terms of orders zero, one and two are polynomials in $`n`$ of degree at most two. The third difference at order $`5^{3a}`$ is
```math
-D_BX^3+3D_BX D_BX^2+3D_BX^2D_BX-6(D_BX)^3.               \tag{7}
```
If $`X`$ is invertible modulo five, take $`B=-1`$. Then $`D_B=1/2`$ and (7) is $`X^3/4`$. Otherwise $`X`$ is nonzero nilpotent modulo five. In a basis in which it is strictly upper triangular choose $`B`$ reducing to the lower Jordan matrix with diagonal $`-1,-1`$ and lower entry one. Then $`\operatorname{tr}(D_B X)\ne0`$. The first three terms in (7) vanish and the last is nonzero because the rank-one matrix $`D_BX`$ has nonzero trace. Such $`B`$ lifts in $`\operatorname{SL}_2(\mathbb Z_5)`$. Thus (6) fails modulo $`5^{3a+1}`$, which contradicts $`3a+1\le3r-2`$. This proves (4).

## 4. Reading the traces

Fix an anchor $`g_*\in\mathcal D`$. For $`\xi,\eta\in N_r^*`$, and also with either replaced by any $`G`$-conjugate, the elements act trivially on $`T/5^r`$ by (4). Define
```math
C_r(\xi,\eta)=F(g_*[\xi,\eta])-F(g_*)\pmod{5^r}.
```
Evaluation on the commutator, with $`[\xi,\eta]=\xi\eta\xi^{-1}\eta^{-1}`$, gives
```math
C_r(\xi,\eta)=-e(x(\xi),y(\eta))+e(x(\eta),y(\xi))
                                              \pmod{5^r}.        \tag{8}
```
Indeed both vector evaluations vanish on that commutator modulo $`5^r`$ and the scalar change follows by comparing the two product orders in the cochain identity. If the table is normalized by the anchor, the right side is multiplied by the same unit everywhere. This is a perfect alternating form on the target of (2).

Choose four elements $`\xi_i\in N_r^*`$ such that
$`C=(C_r(\xi_i,\xi_j))_{i,j=1}^4`$ is invertible modulo five. Existence follows from (2) and (4). For any $`\sigma\in G`$ set
```math
C(\sigma)_{ij}=C_r(\xi_i,\sigma\xi_j\sigma^{-1}),
               \qquad h_r(\sigma)=\operatorname{tr}(C^{-1}C(\sigma)).
```
The evaluations of the four elements form a basis of $`(T/5^r)^2`$, by (8). On elements trivial on the coefficient plane the Kummer cocycle transformation rule for $`\sigma\in G_K`$ is simply conjugation by $`\rho(\sigma)`$ on the values. For complex conjugation the signs of $`x,y`$ are plus and minus. Consequently these matrices compute the action of
```math
T\oplus (T\otimes\chi_K)
```
modulo $`5^r`$, with $`\chi_K`$ the quadratic character of $`K`$. In particular the common unknown unit has disappeared.

Choose $`\sigma_0`$ in inertia at 151 inducing the nontrivial automorphism of $`K`$. The curve has good reduction at 151, so $`\rho(\sigma_0)=1`$. Thus for every $`\sigma\in G`$
```math
\boxed{\displaystyle
     \operatorname{tr}\rho(\sigma)
           \equiv\frac{h_r(\sigma)+h_r(\sigma\sigma_0)}2
                                                    \pmod{5^r}.}   \tag{9}
```
This removes the quadratic twist ambiguity even on the other coset of $`G_K`$.

## 4a. A test at the same precision

There is a stronger variant if one allows a search over normal subgroups of the finite quotient in §5. It recovers the trace modulo $`5^r`$ using the projective table modulo $`5^r`$, with no precision loss. Keep $`r\ge1`$. For $`v,w`$ preserving the domain put
```math
P_{v,w}(g)=F(vwg)-F(vg)-F(wg)+F(g).
```
Look for normal subgroups $`U_0`$ of $`H`$ satisfying the following tests, or apply them in the finite group at that precision.

1. $`\mathcal D U_0=\mathcal D`$. By normality the domain is also preserved by left multiplication.
2. For some four elements of $`U_0`$ the commutator matrix of §4 is nonsingular modulo five.
3. For all $`u,v,w\in U_0`$ and $`g\in\mathcal D`$,
```math
P_{v,w}(gu)=P_{v,w}(g)\bmod 5^r .
```

The unique largest such subgroup is $`\ker(\rho\bmod5^r)|_H`$. Indeed that kernel passes the tests by (2), (8), and the following form of (5). Whenever $`v,w`$ act trivially on $`T/5^j`$, one has
```math
P_{v,w}(g)=-e(x(v),y(w))
            -e(M_gx(v),y(w))-e(M_gx(w),y(v))\bmod5^j,\qquad
 M_g=(A_g-1)^{-1}.                                               \tag{11}
```
This follows by expanding (1) just as in (5).

Conversely the first test forces $`\rho(U_0)\equiv1\bmod5`$ by the residual stabilizer calculation. Thus (8) applies modulo five to its elements and the second test implies surjectivity of the pair of vector evaluations modulo five. Suppose $`1\le a<r`$ is the least matrix depth on $`U_0`$, so all its elements act trivially modulo $`5^a`$ and at least one fails modulo $`5^{a+1}`$. The map
```math
u\longmapsto
     \big((A_u-1)/5^a\bmod5,\ x(u)\bmod5,\ y(u)\bmod5\big)
```
is additive. Its image is stable under conjugation by a lift in $`H`$ of the residual scalar $`-1`$. This fixes the matrix component and negates the two vector components, by the cocycle rule and trivial residual action of $`U_0`$. Subtracting and dividing by two in this image gives every residual vector pair with **zero** matrix component. In particular one can choose $`v,w\in U_0`$ acting trivially modulo $`5^{a+1}`$ and with residual vector pairs $`(v_0,0),(0,w_0)`$ for arbitrary $`v_0,w_0`$.

Now take $`u\in U_0`$ with $`(A_u-1)/5^a=X\ne0\bmod5`$. For any $`g\in\mathcal D`$,
```math
M_{gu}-M_g\equiv-5^a M_g A_g X M_g\bmod5^{a+1}.
```
The coefficient of $`5^a`$ is nonzero modulo five since the outside factors are invertible. Choose $`v_0,w_0`$ with $`e(M_g A_g X M_g v_0,w_0)\ne0\bmod5`$. The difference of (11) at $`gu,g`$ then contradicts the third test modulo $`5^{a+1}`$. This proves the largest-subgroup assertion. The commutator basis formula (9) now applies directly at the input precision to any subgroup passing the tests. All three tests use only the table and the group law.

## 5. A finite sampling prescription

The compact-group formulation above is convenient for simultaneous tangent ideals. For each precision the functions and tests factor through a finite quotient of $`H`$ with its conjugation action by $`G`$, since (1) is locally constant modulo $`5^m`$. The following larger finite prescription avoids assuming that one has somehow identified a sufficient sample. It uses the common finite-moment comparison of §1.

Write $`F_m^0`$ for the extension of $`K`$ obtained from the fixed list of generators by adjoining $`5^m`$-th roots and $`\mu_{5^m}`$. Let $`L_m`$ be the compositum of $`F_m^0`$ and **all** extensions Galois over $`K`$ of degree at most $`5^{9m}`$ unramified outside $`S`$. This is a finite normal extension of $`\mathbb Q`$. Indeed the degree bound and the finite ramification set bound each discriminant by the local different bound, so Hermite–Minkowski gives finiteness. The list is invariant under conjugation. The definition does not use the higher torsion representation.

To see that the field is sufficient, write the reduced cochain data as a tuple
$`(A,v,w,u)=(\rho(g),x(g),y(g),U(g))\bmod5^m`$.
These tuples form a representation by the law
```math
(A,v,w,u)(A',v',w',u')=
 (AA',\,v+Av',\,w+Aw',\,
              u+\det(A)u'-e(v,Aw')) .
```
Associativity follows from $`e(Av,Aw)=\det(A)e(v,w)`$. The group has at most $`5^{4m+2m+2m+m}`$ elements. The representation is unramified outside $`S`$ and hence factors through $`L_m`$. The scalar primitive is chosen on the same restricted-ramification group as in §1.

Use $`\operatorname{Gal}(L_m/F_m^0)`$ in place of $`H`$ for the calculation modulo $`5^m`$. Its matrices have determinant one at that precision, and the image includes all of $`\operatorname{SL}_2(\mathbb Z/5^m)`$ by §2. The true translations from (2) still supply all vector pairs modulo $`5^m`$. These are precisely the image facts needed in (3)–(9), so the calculation applies verbatim with the cochains and matrices reduced to this modulus. The conjugation action comes from $`\operatorname{Gal}(L_m/\mathbb Q)`$.

For each element of this finite group over $`F_m^0`$ choose one distinct good rational prime and a place with that Frobenius, using Chebotarev in the normal extension and avoiding any finite set. These primes split in $`K`$, are $`1\bmod5^m`$, and allow the normalized logarithms of order $`5^m`$. The residual point-count test selects the admissible elements. Take the joint tuple of those primes, retaining all the normalizations and reading its projective logarithmic first moments. The mixed linear coefficients on this tuple span both mixed entries modulo five. Indeed (2) and the commutator identity (8) apply equally to any nonzero plus class in place of $`x`$, and a proper span would annihilate such a class against $`y`$. Alternatively add the independent controls of §1. The finite unit comparison uses depth only $`m`$ for first derivatives. This gives the finite table, including a primitive anchor. If desired use smaller tuples sharing the anchor and the controls. Every required Frobenius action in (9) can then be taken inside the normal extension. This prescription is a finiteness bound, far too large to suggest computational efficiency.

## 6. The real coefficient

For each good $`\ell\ne5`$, choose $`5^r>4\sqrt\ell`$ and put $`\sigma=\mathrm{Fr}_\ell`$ in (9), with arithmetic Frobenius. Hasse's bound recovers the unique integer $`a_\ell`$ in $`[-2\sqrt\ell,2\sqrt\ell]`$ with this residue. The fixed local inputs are $`a_2=0,\ a_5=-4,\ a_{17}=-1`$. These and the usual multiplicative Hecke recurrence recover every $`a_n`$. This determines $`L(E,s)`$ by its Euler series and continuation.

For a direct convergent version put $`Q=\sqrt{1088}/(2\pi)`$ and $`W_2(x)=\frac12\int_x^\infty e^{-u}\log^2(u/x)\,du`$. Then
```math
\frac{L''(E,1)}2=2\sum_{n\ge1}\frac{a_n}{n}W_2(n/Q).
                                                                    \tag{10}
```
Here $`L(E,1)=0`$ by positive point rank and the analytic rank-zero implication. The global sign is plus. For a direct sign check, $`q=e^{-2\pi/\sqrt{1088}}`$ lies between $`0.8265`$ and $`0.8266`$. Summing $`a_n q^n`$ to $`160`$ using these two rational endpoints according to sign gives an upper bound below $`-2.75`$. The remaining absolute sum is less than $`10^{-9}`$ using $`|a_n|\le d(n)\sqrt n\le2n`$. The form does not vanish at the Fricke fixed point, so its Fricke eigenvalue is $`-1`$ and its functional equation sign is plus. Splitting the completed Mellin integral at that fixed point and taking the quadratic coefficient gives (10). The tail after $`L`$ is bounded by
```math
4 Q^2\sum_{n>L}e^{-n/Q}/n^2,
```
since $`\log(u/x)\le(u-x)/x`$ for $`u\ge x`$. Thus by §4a only the tangent table modulo $`5^r`$ for $`5^r>4\sqrt L`$ is needed in that truncation, together with the three fixed local coefficients. The elementwise variant in §3 instead uses modulus $`5^{3r-2}`$. The sign check itself can use direct point counting.

The companion script [`tangent-check.py`](../checks/tangent-check.py) tests the residual right stabilizer, (7) at three precision levels for all 124 nonzero residual trace-zero matrices, and the sign and CM arithmetic checks. It does not check the Kummer inputs or generate a labeled Galois table.

The result gives a second real recovery that uses precisely the joint tangent information preserved by the proposed unit comparison. In contrast with reconstruction from the full ordinary single series, its unknown generator cancels by construction. It leaves open the comparison of (10) with $`\Omega_E\operatorname{Reg}_E\#\mathrm{Ш}(E/\mathbb Q)\prod c_\ell/\#E(\mathbb Q)_{\rm tors}^2`$.
