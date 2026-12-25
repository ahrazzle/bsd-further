# Combining the Selmer determinants for all three Frobenius types

Proof attempt. This extends [`cassels-symbol.md`](cassels-symbol.md) to the admissible spaces of [`shifted-moments.md`](shifted-moments.md), retaining the full mod-two image and odd multiplicative prime hypotheses of [`cassels-matrix.md`](cassels-matrix.md). The comparison uses the full rank-zero formula on the twists or its weaker square-unit consequence. The main steps for review are the auxiliary prime choice in §2, the local condition in §3 and integrality in §5. This produces a sum of determinants, with one relaxed presentation on each part of the character space.

## 1. Notation and target

Take $`A/\mathbb Q`$ with $`T_1=A[2]`$ of image $`S_3`$, and at least one odd multiplicative prime with odd minimal discriminant valuation. Assume positive algebraic rank and $`L(A,1)=0`$. Put $`m=\dim\operatorname{Sel}_2(A)`$, without any parity restriction. Let $`M`$ be odd squarefree and prime to the conductor. Let $`B`$ be the set of odd multiplicative primes with odd minimal discriminant valuation. Let $`X`$ be any subspace of the positive divisors $`D\mid M`$ under multiplication modulo squares such that $`D\equiv1\bmod8`$ and the twist is locally split at all bad places outside $`B`$. Set $`H=X^\vee,\ \Lambda=\mathbb Z_2[H]`$ with augmentation ideal $`I`$, and take the raw projected symbol $`Z_M`$ normalized by $`P_A=\prod_\ell c_\ell(A)`$, as in [`cassels-symbol.md`](cassels-symbol.md) §1. Fix $`b\ge0`$ with $`2^b Z_M`$ integral.

For $`p\mid M`$ put $`e_p=\dim T_1^{F_p}`$, so the values $`0,1,2`$ correspond to three-cycle, transposition and identity. Write
```math
e_D=\sum_{p\mid D}e_p,\qquad s_D=\sum_{i\ge1}\dim V_i(A_D),\qquad
 \nu_D=e_D+\sum_{p\mid M/D}v_2(a_p-2\chi_D(p)).
```
Use infinity for a zero Euler factor or a divergent layer count. Let $`a`$ be any nonnegative integer with $`a\le\min_{D\in X}(s_D+\nu_D)`$. One may always take $`a=m`$. Indeed the kernel in the original Selmer group of localization at all $`p\mid D`$ has dimension at least $`m-e_D`$ and survives on the twist, by the local conditions in §2 of the shifted moments note. At primes of $`B`$ both mod-two Kummer groups are the unramified line.

I construct $`\mathcal L\in I`$ from finite Selmer presentations and local factors. With the rank-zero inputs of [`cassels-symbol.md`](cassels-symbol.md) §2 the proposed comparison is
```math
2^b Z_M\equiv 2^b\mathcal L
                              \pmod{I^{a+b+3}}.                   \tag{1}
```
No higher-rank leading coefficient formula is being assumed or deduced.

## 2. The parts of the character space and auxiliary primes

First prescribe membership in the support of $`D`$ at every $`p\mid M`$ with $`e_p>0`$. In each nonempty resulting part, prescribe also, for each **included** $`p`$ with $`e_p=2`$, the unramified sign
```math
g_p(D)=\prod_{q\mid D,\ q\ne p}(p/q).
```
Each final part is an affine subspace $`C=D_0 X_C\subset X`$. The direction space $`X_C`$ is supported at three-cycle primes only, and is split at each included identity prime. Its codimension $`r_C`$ satisfies
```math
r_C\le \#\{p\mid M:e_p>0\}
                   +\#\{p\mid D_0:e_p=2\}.                       \tag{2}
```
In the part containing 1 take $`D_0=1`$. Here and below products of twists use their squarefree representatives.

For one part put $`E=A_{D_0}`$ and $`T=E[2^J]`$ with $`J\ge a+4`$. It still has the multiplicative prime required in the matrix note, since the twist was unramified there, and the same $`T_1`$. Use the auxiliary construction of that note §2 for this curve and its own ordered mod-two Selmer basis. Require all auxiliary primes to avoid $`2MN_A`$ and to split in every quadratic field from $`X_C`$.

There is an extra disjointness issue here because the new base may be bad at some of the very primes supporting $`X_C`$. In the field of $`T`$ the image contains $`{\rm SL}_2(\mathbb Z/2^J)`$ as in the matrix note, and the determinant is the full cyclotomic character. Thus the image is the full general linear group. The kernel over this field in the simultaneous Selmer cocycle extension consists of all translations $`T_1^{m_C}`$ with $`m_C=\dim\operatorname{Sel}_2(E)`$. These translations lie in the commutator subgroup, since a three-cycle minus 1 acts invertibly. Every abelian quotient thus factors through the division image. At any three-cycle prime of $`M`$ the inertia image on $`T`$ is contained in $`\{1,-1\}`$, by good reduction of the original $`A`$. The scalar $`-1`$ belongs to the commutator subgroup of the division image. Indeed commutation of $`{\rm diag}(-1,1)`$ with $`1+e_{12}`$ yields $`(1+e_{12})^{-2}`$; its conjugates generate the determinant-one kernel of reduction modulo two by the layer calculation of §2 of the matrix note. In particular every abelian subfield is unramified at these primes. Every nontrivial quadratic subfield from $`X_C`$ ramifies at one of them. This proves disjointness and the required auxiliary prime assertion.

## 3. Local conditions on a single part

Use $`O=\mathbb Z/2^J,\ R=O[X_C^\vee]`$, and the module $`T\otimes_O R`$ with diagonal action as in the matrix note. At auxiliary primes use the same hyperbolic coordinates, with the relaxed condition. At three-cycle primes of $`M`$ local $`H^1`$ vanishes for the entire module by the mod-two filtration, regardless of whether the twist has good reduction there. At all split places needing a local condition use the Kummer groups of the base in the separate ring coordinates. At the remaining good odd places the module is unramified and one uses unramified cohomology. In particular this handles every omitted prime of $`M`$ with $`e_p>0`$.

The remaining places where the direction space is locally nontrivial are of two kinds.

1. An old multiplicative prime in $`B`$, still multiplicative of odd discriminant valuation.
2. An included transposition prime, where $`E`$ is the ramified twist of a good curve.

In both cases the local direction image is unramified of order two. Write $`K/F`$ for the unramified quadratic extension of the local field $`F`$. The group basis of $`R`$ splits into pairs under the local permutation. Each pair of copies of $`T`$ is the induced module from $`G_K`$ of $`T`$ restricted to $`G_K`$, with Shapiro cohomology $`H^1(K,T)`$. Impose the Kummer subgroup of $`E(K)/2^JE(K)`$ in every such pair. The local condition is invariant under the whole group ring, since the remaining permutations of the pairs act by the identity or by the local Galois involution. It is self-annihilating. The coefficient-of-identity pairing on each induced pair uses the sum of the component Weil pairings, so its cohomology pairing is the invariant after corestriction of the pairing over $`K`$, equal to the local invariant there. One may see this by the projection formula for Shapiro and the trace pairing on the permutation module.

Specialization at any character of $`X_C^\vee`$ preserves these local conditions. On each pair one obtains corestriction, up to sign, after identifying the specialized twist over $`K`$ with $`E`$. For the nontrivial local character the map in the original coordinates is the signed sum of the two components, which becomes ordinary corestriction in twisted coordinates. A norm of a Kummer class is Kummer.

To descend from the diagonal $`T_1`$ in the injectivity argument of §3 of the matrix note, the map locally is restriction to $`K`$ followed by coefficient inclusion on each pair. If this class is Kummer at precision $`J`$, then the restriction is Kummer at precision one, by the map to cohomology of $`E`$. To conclude the original class was Kummer it suffices that
```math
N:E(K)/2E(K)\longrightarrow E(F)/2E(F)
                            \quad\text{is onto}.                  \tag{3}
```
Indeed test by local Tate duality against every Kummer class over $`F`$, using restriction-corestriction adjunction. At a prime of $`B`$, (3) follows from unique 2-divisibility on the formal kernel, odd component indices and surjectivity of norm on the connected residue torus, as in [`double-theta.md`](double-theta.md) §1.

At an included transposition prime inertia acts by the nontrivial scalar sign on all geometric two-power torsion. Thus $`E(K)[2^\infty]`$ is killed by two, and over $`K`$ the whole $`T_1`$ is rational since $`F_p^2=1`$ there. Over $`F`$ the rational subgroup is $`T_1^{F_p}`$. These torsion groups map isomorphically onto the respective point groups modulo two because of the open pro-$`p`$ subgroup at odd $`p`$. The norm is $`1+F_p`$ from the plane to its invariant line, which is onto for a transposition. If $`F_p=1`$ the norm would be zero on the plane. This is precisely the reason for the extra sign partition at an included identity prime.

## 4. The relaxed global matrix

Take the group of global classes with the preceding local conditions. Projection to the $`m_C`$ unramified coordinates at the auxiliary primes is an isomorphism onto $`R^{m_C}`$. Here are the checks needed to use §3 of the matrix note. The module has the filtration by the powers of the maximal ideal of $`R`$ with factors copies of $`T_1`$, so the proof by the joint operator kernel and global $`H^0`$ gives the same lift of a hypothetical nonzero socle element to a $`T_1`$-class. At the two new sorts of places the local condition descends by (3), and at the split or unramified places the earlier argument applies. At the auxiliary primes inclusion still multiplies coordinates by $`2^{J-1}`$ in every component. Reciprocity with the original mod-two Selmer basis then kills the class. This proves injectivity. The order calculation by Poitou–Tate uses exactly the self-annihilating conditions just established. These arguments also work for the vacuous list when $`m_C=0`$.

Let $`\mathcal D_C`$ be the matrix of the singular coordinates in terms of these unramified ones. It is skew by the same reciprocity as in the matrix note. At each individual character the specialized classes satisfy the ordinary relaxed conditions by §3. Uniqueness of the relaxed lift on that twist follows by the same single-curve argument using its mod-two group. To check that last group, at $`B`$ the Kummer line is unchanged. At an included transposition prime the two mod-two Kummer subgroups are also the same. Indeed by (3) and the adjunction proof, the preimage under restriction of the Kummer group over $`K`$ is the Kummer group over $`F`$; (3) holds for both twists, which agree over $`K`$. Elsewhere one uses splitting, good unramified conditions or three-cycle vanishing. The fixed basis evaluations therefore suffice for every character of the part.

For $`D=D_0 D'`$ in this part the specialization at $`D'\in X_C`$ consequently gives
```math
\ker\big(\mathcal D_C(D')\bmod2^i\big)
                          \simeq\operatorname{Sel}_{2^i}(A_D)
                        \qquad(1\le i\le J).                      \tag{4}
```
Here specialization at smaller exponents can be taken directly from precision $`J`$, since the specialized classes with prescribed unramified coordinates reduce to classes with those same coordinates, and the individual relaxed lift is unique at every exponent. In particular the specialized determinant has valuation $`s_D`$ truncated at $`J`$ and is a square modulo $`2^{J-1}`$, as in §2 of the symbol note. Use determinant 1 for the empty matrix. Choose any integral group-ring lift $`L_C`$ of the determinant on the part. For the part through 1 take augmentation zero as permitted by positive rank.

## 5. Combining the parts integrally

For each $`C`$ choose a section of $`H\to X_C^\vee`$ as binary vector spaces. Embed its group ring in $`\Lambda`$ by this section, and twist the result by the automorphism $`[h]\mapsto h(D_0)[h]`$. Write $`\widetilde L_C`$ for the resulting lift of $`L_C`$. At $`D=D_0D'\in C`$ it evaluates to $`L_C(D')`$. The rational idempotent
```math
e_C=2^{-r_C}\sum_{h\in X_C^\perp} h(D_0)[h]
```
has evaluation 1 on $`C`$ and zero elsewhere.

For the primes in $`B`$ let $`U_B`$ be the product of the factors evaluating to $`c_\ell(A_D)/c_\ell(A)`$. They are integral units of $`\Lambda`$. Indeed each local factor has two odd unit values $`1,v`$ according to the unramified sign $`h(D)`$, and is represented by $`(1+v)/2+(1-v)[h]/2`$. At $`p\mid M`$ with $`e_p=0`$ use the unit $`U_p`$ of §1 of the symbol note, interpolating 1 at inclusion and the Euler correction at omission. Set
```math
U=U_B\prod_{\substack{p\mid M\\e_p=0}}U_p,\qquad
 W_C=2^{e_{D_0}}
             \prod_{\substack{p\mid M/D_0\\ e_p>0}}(a_p-2[g_p]).
```
The function $`g_p`$ defined in §2 is a sign character on all of $`X`$ and equals the quadratic evaluation at $`p`$ on the characters omitting $`p`$.

The proposed integral element is
```math
\boxed{\displaystyle
        \mathcal L=U\sum_C e_C W_C\widetilde L_C .}                \tag{5}
```
Indeed at an omitted prime with $`e_p>0`$, $`a_p`$ is even and the **whole group-ring factor** belongs to $`2\Lambda`$. Each included prime with $`e_p>0`$ gives $`2^{e_p}`$. Thus $`W_C`$ is divisible in $`\Lambda`$ by two to the power on the right of (2), clearing the entire denominator of $`e_C`$. The augmentation vanishes by the choice on the part containing 1. The section introduces no ambiguity after multiplying by $`e_C`$, since the evaluations are fixed on its support and the rational character decomposition is faithful.

Finally, at $`D`$ the correction factors in (5) multiply to
```math
(P_{A_D}/P_A)\prod_{p\mid M/D}(a_p-2\chi_D(p)).
```
This uses $`c_p(A_D)=2^{e_p}`$ at a prime of $`D`$, the local $`I_0^*`$ calculation from [`shifted-moments.md`](shifted-moments.md) §2. It is the exact Euler correction $`a_p-2\chi_D(p)`$ in that note's (3), with no use of an unramified determinant $`p+1-a_p\chi_D(p)`$. The same factors multiply $`L(A_D,1)/(P_{A_D}\Omega_{A_D})`$ in the evaluation of $`Z_M`$. For finite $`s_D<J-1`$ the latter normalized central value and $`L_C(D')`$ have equal valuations and odd square units modulo the available precision. Their difference has valuation at least $`\min(s_D+3,J-1)`$. For larger or infinite $`s_D`$ both vanish modulo $`2^{J-1}`$. After the local factors, the difference always vanishes modulo $`2^{a+3}`$ by the defining inequality on $`a`$ and $`J\ge a+4`$. The character criterion of [`shifted-moments.md`](shifted-moments.md) (2) proves (1).

The presentation on a part uses the Selmer data of its base $`A_{D_0}`$. The result does not identify a single perfect complex across all parts or give a determinant of rational-point heights. The full rank-zero formula in this last step can again be replaced by the valuation result plus the square-unit assertion modulo eight.

## 6. A denominator consequence and finite checks

Put $`n=\dim X`$. The proof gives the evaluation congruence modulo $`2^{a+3}`$ **before** any denominators are cleared. Since $`\mathcal L`$ is integral, inversion on the $`2^n`$ sign characters shows that
```math
b=\max(0,n-a-3)
```
suffices for integrality of $`2^b Z_M`$. In particular $`a=m`$ gives $`b=\max(0,n-m-3)`$. The latter bound works for every proper transfer as well. On restricting to $`X'=\{D\in X:D\mid M'\}`$ for $`M'\mid M`$, the same hypotheses hold with the same original $`m`$ and a smaller or equal dimension. The transfer multiplies evaluations on $`X'`$ by $`\prod_{p\mid M/M'}(p-1)`$ and extends by zero. Its multiplier is divisible by $`2^{\operatorname{codim} X'}`$ because the omitted membership conditions cut out $`X'`$. This clears the projector denominator just as in (5).

The finite program [`cassels-patch-check.cc`](../checks/cassels-patch-check.cc) passed with GCC 16.2.1, C++20, optimization level two, the extra and pedantic warnings and the undefined behavior sanitizer. It checked the mod-two Kummer preimage under unramified restriction on all 48 transposition lifts and 16 identity lifts of Frobenius modulo four. In the latter case the preimage was always strictly larger. It checked 903,562 Fourier coefficients of individual terms in a finite model of (5) over 10,505 parts, of which 2,909 had equality in the denominator count (2). The latter tests use synthetic local signs and membership bits, with a single character in place of the lifted determinant by linearity. They do not test the existence or specialization of the global relaxed groups.
