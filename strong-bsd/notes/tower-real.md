# A real comparison on the conductor 1088 tower

Take the data and proposed arithmetic conclusions of [`ordinary-witness.md`](ordinary-witness.md), with
```math
E:\ y^2=x^3+x^2-25x+39,\qquad K=\mathbb Q(\sqrt{-151}),\qquad
 A=E^{(-151)}.
```
Let $`D/K`$ be any finite subextension of the tower with group $`\Gamma\times B`$, for the order-five tame factor $`B`$ at 11. Let $`G=\operatorname{Gal}(D/K)`$, $`c`$ be complex conjugation, $`F=D^{\langle c\rangle}`$, $`d=|G|=[F:\mathbb Q]`$ and $`m=(d-1)/2`$. Write $`\epsilon=1`$ if $`D`$ contains the exceptional degree-five field of §8 of that note, and $`\epsilon=0`$ otherwise.

For $`X=E,A`$, write $`C_{X,F}`$ for the first nonzero Taylor coefficient of the uncompleted $`L(X/F,s)`$ at $`s=1`$, with all finite Euler factors. Let $`\Omega_{X,F}`$ be its BSD period, including the inverse square root of the absolute discriminant, and $`R_{X,F}`$ the determinant of the full free lattice in the relative Poincaré height pairing $`d B_{\rm abs}`$. Here $`B_{\rm abs}`$ has diagonal the canonical limit of the absolute logarithmic $`x`$-height. Thus the height pairing on points over $`\mathbb Q`$ is that in the October 7 low-corank manuscript. Write
```math
M_{X,F}=\frac{C_{X,F}}{\Omega_{X,F}R_{X,F}},
```
and omit the subscript $`F`$ for $`\mathbb Q`$.

## 1. Results and hypotheses

The purely arithmetic comparison is
```math
\frac{R_{E,F}}{R_{A,F}}=5^{2\epsilon}\frac{R_E}{R_A}.
                                                                    \tag{1}
```
It uses the rank, character, point-localization and 5-primary Sha results of [`ordinary-witness.md`](ordinary-witness.md), including their hypotheses. The arithmetic input over number fields is finite isogeny duality at 5, spelled out below. No assertion on the finiteness of an entire Sha group is needed for (1).

By Artin formalism the same nontrivial $`L`$-factors occur in both signs. In particular
```math
\frac{M_{E,F}}{M_{A,F}}
                    =5^{-2\epsilon}\frac{M_E}{M_A}.               \tag{2}
```
There is a further absolute calculation in the twist sign. For it use the following two additional inputs.

* Apply the October 7 low-Selmer-corank formula only to $`A/\mathbb Q`$. The rank-one and trivial 5-primary Sha calculation at the base gives $`s_5(A/\mathbb Q)=1`$. This supplies analytic rank one and $`M_A\in\mathbb Q_{>0}`$, with $`v_5(M_A)=0`$.
* Use the primitive split ring-class Gross–Zagier formula in the precise normalization (6) below. This is a separate analytic input for nontrivial characters. The local source checks and their limits are listed at the end.

Subject to these inputs, write $`c_E`$ for the differential multiplier of the parametrization and $`J_X`$ for the positive rational lattice indices in §4. Then
```math
\boxed{\displaystyle
           \frac{M_{X,F}}{M_X}
                      =\left(\frac{J_X}{d\, c_E^m}\right)^2,\qquad
           v_5(J_E)=v_5(d),\qquad v_5(J_A)=v_5(d)+\epsilon .}       \tag{3}
```
In particular the twist $`A/F`$ has analytic and algebraic rank $`m+1`$, and
```math
M_{A,F}\in\mathbb Q_{>0},\qquad
    v_5\left(M_{A,F}
             \frac{\#A(F)_{\rm tors}^2}{\prod_{\nu\nmid\infty}c_\nu(A/F)}
         \right)
      =2\epsilon=v_5\bigl(\#\mathrm{Ш}(A/F)[5^\infty]\bigr).             \tag{4}
```
The rank is unbounded as $`F`$ varies. This is a proposed 5-primary formula. It gives no other prime valuation over these fields and does not require an analytic rank assumption on $`E/\mathbb Q`$.

## 2. Local factors and the isogeny

The extension $`D/\mathbb Q`$ has group $`G\rtimes\langle c\rangle`$ with $`c`$ acting by inversion. Thus $`F`$ has signature $`(1,m)`$. Write $`A_X^{\rm area}=\int_{X(\mathbb C)}|\omega_X\wedge\overline{\omega_X}|`$ for a rational minimal differential. We claim
```math
\Omega_{X,F}=
          \frac{\Omega_X (A_E^{\rm area})^m}{\sqrt{|{\rm disc}(F)|}}
                                    \quad(X=E,A).                 \tag{5}
```
The minimal differential for $`E`$ stays minimal since the only bad primes are 2 and 17, both unramified in this tower. For $`A`$ the comparison of differentials over $`K`$ changes the complex measure by $`1/151`$. Indeed the twist isomorphism has differential multiplier, expressing $`\omega_A`$ in terms of $`\omega_E`$, equal to $`1/\sqrt{-151}`$ up to a sign. This follows by taking the twist of a short equation locally at 151, where the model with discriminant valuation six is minimal. At the other primes the ratio is a local unit after passing to $`K`$, by split isomorphism at the bad primes and good reduction elsewhere. The multiplier is anti-invariant, so these valuations determine it up to sign.

The ramified prime over 151 in $`K`$ splits completely in $`D/K`$, since its ideal square is rational principal and $`G`$ has odd order. The completions of $`F`$ over 151 are one copy of $`\mathbb Q_{151}`$ and $`m`$ copies of $`K_{151}`$, by the orbit lengths of a reflection on $`G`$. At each of the latter places the rational differential $`\omega_A`$ is $`1/\sqrt{-151}`$ times a local minimal differential up to a unit. Its local absolute value factor in the period is therefore 151. These factors cancel the complex measure changes, proving (5).

The ratio of the finite component products for $`E/F`$ and $`A/F`$ is exactly the base ratio. The two curves are locally isomorphic at 2 and 17. At 151 only the single rational completion contributes, since the others have good reduction after twist identification. All component numbers here are 5-units. At 2 and 17 this also follows from the component groups over an algebraic closure of the residue field, of orders four and one. At 151 the ramified quadratic twist of the good curve has type $`I_0^*`$ over $`\mathbb Q_{151}`$.

There is a $`\mathbb Q`$-isogeny of 5-power degree
```math
U=\operatorname{Res}_{F/\mathbb Q}E_F\times A
        \longrightarrow
      V=\operatorname{Res}_{F/\mathbb Q}A_F\times E .
```
To construct it use $`P=\mathbb Z[1/5][G]`$ with $`G`$ acting regularly and $`c`$ by inversion, and write $`\eta`$ for the quadratic sign of $`K`$. The required map of lattices after inverting 5 is $`P\oplus\eta\simeq(P\otimes\eta)\oplus1`$. The two trivial-$`G`$ directions match by exchange. On the remaining part group the characters by kernel $`H`$. The projector onto those with this exact kernel has entries in $`\mathbb Z[1/5]`$, by summing conjugate character idempotents. For each such $`H`$, choose $`g_H`$ generating the nontrivial cyclic quotient $`G/H`$. Multiplication by $`g_H-g_H^{-1}`$ intertwines the two $`c`$-actions and is invertible on this part. Its eigenvalues are differences of a primitive 5-power root and its inverse, whose norms are powers of five. Clearing 5-power denominators in the map and its inverse gives integral matrices with composites powers of five. Applying these matrices to the copies of $`E`$ over $`D`$, with the twist identified over $`K`$, gives the asserted isogeny by descent. Its existence also gives the base ratio for torsion orders, since none of the point groups has 5-torsion.

For precision about the finiteness hypothesis, let $`f:U\to V`$ denote this isogeny and $`f^t`$ its dual using the product principal polarizations. Write $`i(f)`$ for the free point index and $`t_U,t_V`$ for rational torsion orders. The finite isogeny Selmer ratio from Poitou–Tate duality gives
```math
\prod_v\frac{\#\operatorname{coker}f_v}{\#\ker f_v}
   =\frac{i(f)}{i(f^t)}
        \left(\frac{t_V}{t_U}\right)^2
            \frac{\#\mathrm{Ш}(U)[5^\infty]}{\#\mathrm{Ш}(V)[5^\infty]} .
```
Here $`v`$ ranges over all rational places. Indeed the finite Selmer groups are extensions of the rational point cokernels by the Sha kernels. The ratio of the two Sha kernels equals the ratio displayed by adjointness under the finite primary Cassels–Tate pairings. This is where finiteness at 5 suffices. The index ratio is $`R_U/R_V`$ by height adjunction. The left side is the ratio of the period and finite component products for $`V`$ and $`U`$, by local change of variables and the product formula for the rational top differential multiplier. At a finite prime the remaining identity-component point counts agree by isogeny. Equivalently one can use the local Tamagawa measures. Under restriction of scalars the factors combine to the field period with inverse square-root discriminant, the relative height, the local components, and the direct Shapiro identification of the primary groups. Thus the two arithmetic volumes using only 5-primary Sha agree.

For $`U`$ the primary orders multiply to one. For $`V`$ they multiply to $`5^{2\epsilon}`$ by §10 of the ordinary comparison. The period, component and torsion ratios just checked give (1).

## 3. Analytic factors

Let $`\chi`$ run over the nontrivial characters of $`G`$, viewed as ring class characters of minimal conductor $`f_\chi`$, and use $`\{\chi,\bar\chi\}`$ for inversion pairs. The conductor is the product of $`5^{a+1}`$ when the genuine component has order $`5^a>1`$, and 11 when the tame component is nontrivial. Omit an absent factor. The induced two-dimensional representation from $`K`$ has Artin conductor $`151 f_\chi^2`$, by induction of the character conductor $`f_\chi\mathcal O_K`$. The permutation representation on the embeddings of $`F`$ is the trivial representation plus these inductions, once per pair. Twisting by $`\eta`$ replaces the trivial representation by $`\eta`$ and fixes each induced representation. Thus
```math
|{\rm disc}(F)|=151^m\prod_{\{\chi,\bar\chi\}} f_\chi^2,\qquad
      L(X/F,s)=L(X/\mathbb Q,s)
                   \prod_{\{\chi,\bar\chi\}} L(E/K,\chi,s) .
```
All finite Euler factors are retained. The two products are identical, so the ratio of the respective leading coefficients is $`C_E/C_A`$. This proves (2) by (1) and (5).

Let $`P_\chi`$ be the unnormalized CM sum
```math
P_\chi=\sum_{\rho\in\operatorname{Gal}(H_{f_\chi}/K)}
                             \chi(\rho)^{-1}\phi(X_{f_\chi})^\rho
                      \quad\text{in }E(D)\otimes\mathbb C .
```
Inclusion in this space follows by grouping the weights into cosets and tracing first to the field of $`\chi`$. Let $`H_\chi=B_{\rm abs}(P_\chi,\overline{P_\chi})`$, with the bilinear extension of the height pairing. The analytic input used from here on is
```math
L(E/K,\chi,1)=0,\qquad
           L'(E/K,\chi,1)=
             \frac{2 A_E^{\rm area}}{c_E^2\sqrt{151}\,f_\chi}H_\chi .
                                                                    \tag{6}
```
In these data the discriminant and the conductor are prime to the level, all level primes split, and all orders have units $`\{\pm1\}`$. In particular no factor from extra units or shared level primes occurs. Each $`P_\chi`$ is nonzero by §§5–8 of [`ordinary-witness.md`](ordinary-witness.md) and the indicated finite-character interpolation, as detailed again in §5 below. Thus (6) gives simple zeros. In the twist sign the October rational input now gives analytic rank $`m+1`$ over $`F`$. In the other sign the analytic rank is the analytic rank over $`\mathbb Q`$ plus $`m`$.

## 4. The two rational lattice indices

Complex conjugation of points is denoted by $`c`$, acting linearly on the complexified point space. The analytic rank-one input over $`\mathbb Q`$ for $`A`$ gives root number $`-1`$ there. The split quadratic twist relation gives root number $`+1`$ for $`E`$, whose Fricke eigenvalue is therefore $`-1`$. On each CM orbit, complex conjugation is Fricke followed by an ideal translation. The cusp correction is torsion. In the image of each odd-order quotient we can absorb this translation by changing the origin of the orbit, since squaring is bijective. Use the same origin for all Galois conjugates of a character. Then
```math
cP_\chi=-P_{\bar\chi}.
```
These changes multiply the sums by roots of unity and preserve all heights and the valuations of their local logarithms.

The character sum
```math
Y=\frac1d\sum_{\chi\ne1}P_\chi
```
belongs to $`E(D)\otimes\mathbb Q`$ by coefficient Galois invariance. It has zero trace and lies in the minus sign. Take representatives $`g`$ of the $`m`$ inverse pairs of nonidentity elements of $`G`$. Define two rational lattices by adjoining to a full free basis over $`\mathbb Q`$ for the indicated curve the following vectors.
```math
\begin{array}{c|c}
     E/F & (g-g^{-1})Y\\
     A/F & (g+g^{-1}-2)Y
 \end{array}
```
Use the twist identification over $`D`$ for the second row. These vectors belong to the indicated rational point spaces, since $`cgc=g^{-1}`$. Define $`J_E,J_A>0`$ as their respective covolume ratios to the full free point lattices over $`F`$. Equivalently take the absolute determinant of the columns in a full free basis. These are rational indices, allowing denominators.

These indices have no denominator prime to five. For each cyclic quotient indexed by a character kernel, use the same CM point and the same translation for all faithful characters. Group the orbit sums by that kernel after first tracing the point to its fixed field. The sum of the faithful character values on each element of the quotient is a rational algebraic integer, hence integral. Thus $`dY`$ is represented by a point $`Y_0\in E(D)`$. The relation $`cY_0=-Y_0`$ is needed only modulo torsion. Indeed the exact point combinations
```math
(1+c)gY_0,\qquad (1-c)(g-1)Y_0
```
are respectively fixed and negated by $`c`$, and represent $`d(g-g^{-1})Y`$ and $`d(g+g^{-1}-2)Y`$ modulo torsion. The latter combination corresponds to an actual point of $`A(F)`$. Consequently multiplying each new column by $`d`$ suffices on both sides, even at two, and $`d^m J_X\in\mathbb Z_{>0}`$.

For the determinant calculation give $`\mathbb R[G]`$ the orthonormal group basis, with the Hermitian extension after complexification. The vectors $`g-g^{-1}`$ have Gram determinant $`2^m`$, while the vectors $`g+g^{-1}-2`$ have Gram matrix $`2I+4\mathbf1\mathbf1^{\mathsf t}`$ of determinant $`2^m d`$. Under $`x\mapsto xY`$ the character idempotent $`e_\chi`$ of squared norm $`1/d`$ maps to $`P_\chi/d`$. Its squared norm for the relative height $`dB_{\rm abs}`$ is $`H_\chi/d`$. Distinct character spaces are orthogonal for the Hermitian extension. The two signs therefore acquire the same determinant multiplier $`\prod_{\{\chi,\bar\chi\}}H_\chi`$, with one line per pair in each sign. This also proves the asserted full ranks. The old directions are orthogonal to the new ones and contribute $`d^2R_E`$ and $`dR_A`$, respectively. Hence
```math
J_X^2 R_{X,F} =
                 2^m d^2 R_X\prod_{\{\chi,\bar\chi\}}H_\chi
                              \quad(X=E,A).                       \tag{7}
```
In particular (1) gives $`J_A/J_E=5^\epsilon`$. Combining (5), (6) and (7) with the conductor-discriminant formula gives the real identity in (3). No rationality of $`M_E`$ enters this cancellation.

## 5. The 5-adic valuation of the product of the indices

Let $`\mathfrak i`$ be the base-five logarithm of the compact point localization index at the places over $`w`$. In the cyclic cases $`\mathfrak i=0`$. Indeed the strict degree-two torsion is zero for the nonexceptional cases, by the simple first coefficient, and has order 25 in the exceptional case, already accounted for by Sha. For the first assertion, evaluation of the strict entry in the cyclic regular representation gives the augmentation variable times a unit, since the constant is zero. In the exceptional case the argument of §8 of the ordinary comparison shows that no finite kernel remains in passing from strict/finite to Sha. As in §9 there, the Smith indices of localization are exactly that finite kernel. For $`D=D_n`$ noncyclic we have $`\mathfrak i=4n`$ by the same §9.

Write $`Z_\chi=\log_{\omega_E}P_\chi`$ at one fixed embedding over $`w`$, with the coefficients of the character embedded into $`\overline{\mathbb Q}_5`$. Simultaneous inversion of the labels permutes the characters and has no effect on the products below. We claim
```math
v_5(J_EJ_A)+\mathfrak i
  =v_5(d)+\sum_{\chi\ne1}v_5(Z_\chi)
                   -\frac12\sum_{\chi\ne1}v_5(f_\chi).              \tag{8}
```
Here is a lattice proof. At five the two signs split integrally and the old point lattices give the compact point group over $`K`$. The elements $`g-g^{-1}`$ and $`g+g^{-1}-2`$ together span the entire augmentation ideal in $`\mathbb Z_5[G]`$, as 2 is invertible. Thus $`J_EJ_A`$ measures the combined index in the compact point lattice over $`D`$ of the old points plus the augmentation ideal applied to $`Y`$. The localization kernel is contained in the old points. It has rank two and the new character spaces have nonzero localization by the logarithmic formulas. The old compact lattice is saturated since it is the invariants of the torsion-free compact point module. The localized old points give the diagonal $`\mathbb Z_5`$ with a unit logarithm by §1 of [`ordinary-witness.md`](ordinary-witness.md).

Pass to the $`d`$ embeddings above $`w`$, indexed by $`G`$. The determinant valuation of the diagonal vector of ones and the standard augmentation basis $`g-1`$ for $`g\ne1`$ is $`v_5(d)`$. Applying the logarithmic orbit matrix of $`Y`$ on the augmentation part adds $`\sum_{\chi\ne1}v_5(Z_\chi)`$. Indeed the matrix has entries $`\log_{\omega_E}(h g Y)`$ at row $`h`$, column $`g`$. Up to inversion of the column labels it is a convolution with eigenvalues the unnormalized Fourier sums, which are $`Z_\chi`$ by the factor $`1/d`$ in $`Y`$. The original height-sign bases differ from this augmentation basis by a 5-unit determinant.

The logarithm lattice in each local field over $`w`$ has the same covolume as its integer ring. These local fields are totally ramified over $`\mathbb Q_5`$ with residue field $`\mathbb F_5`$, allowing degree one. There is no local 5-torsion. On a sufficiently deep formal subgroup the logarithm is an isometry onto the matching maximal-ideal power. The index from that subgroup to all local points has 5-part $`5^j`$ for depth $`j`$, since the residue point count is ten and each intervening formal quotient has order five. The same index holds for that maximal-ideal power in the integer ring. Finally the determinant valuation of the product of the integer rings in these embeddings is half the local discriminant exponent. The local conductor-discriminant formula makes it $`\frac12\sum_{\chi\ne1}v_5(f_\chi)`$, also when the local decomposition group is proper in $`G`$. Subtracting this valuation proves (8).

For the sums $`Z_\chi`$, let $`b_\chi`$ denote the specialization of $`b^0_{w,B}`$ from §7 of [`ordinary-witness.md`](ordinary-witness.md). At a nontrivial genuine component, the primitive formula there gives
```math
v_5(Z_\chi)=v_5(b_\chi)+v_5(\tau_\chi),
```
where $`\tau_\chi`$ is the local Gauss sum at 5. The factors $`c_E`$ and the CM translations are units. If the tame component is trivial the extra conductor 11 is removed by a unit, because its trace factor has central value $`-4`$. For a purely tame nontrivial character, the center formula gives the same identity with $`\tau_\chi=1`$, since $`P_5(1)=2`$. The two Gauss sums for inverse characters have product of valuation $`v_5(f_\chi)`$. This cancels the local discriminant term in (8), giving
```math
v_5(J_EJ_A)
                    =v_5(d)+\sum_{\chi\ne1}v_5(b_\chi)-\mathfrak i .
                                                                    \tag{9}
```

For a cyclic quotient of order $`5^a>1`$ other than the exceptional line, the valuation of $`b_\chi`$ for a faithful character is $`1/\varphi(5^a)`$. For the exceptional quotient it is $`2/4`$. These are the first- and second-coefficient calculations of the ordinary comparison. In particular all these specializations, and therefore all $`Z_\chi`$, are nonzero.

In a cyclic field of degree $`5^a`$ the sum in (9) is $`a+\epsilon`$, counting one contribution per nontrivial order with one extra for the exceptional case. In the noncyclic $`D_n`$, the 24 order-five characters contribute $`5+2=7`$. Each of the orders $`5^j`$ with $`2\le j\le n`$ contributes five. Thus the sum is $`5n+2`$. Subtracting $`\mathfrak i=4n`$ in the latter case gives in all cases
```math
v_5(J_EJ_A)=2v_5(d)+\epsilon .
```
Together with $`J_A/J_E=5^\epsilon`$, this proves the two index assertions of (3). Formula (4) follows since $`c_E`$, $`M_A`$, the torsion orders and the finite component products are all 5-units.

The denominator bound of §4 now shows that a single positive integer $`h`$ prime to five suffices for both signs. Explicitly
```math
J_E=dh,\qquad J_A=5^\epsilon dh,\qquad
           \frac{M_{E,F}}{M_E}=\left(\frac{h}{c_E^m}\right)^2,\qquad
           \frac{M_{A,F}}{M_A}=\left(\frac{5^\epsilon h}{c_E^m}\right)^2 .
                                                                    \tag{10}
```
Integrality of the determinants here does not assert that the unscaled individual columns are integral points.

## 6. Congruences between layers

Write $`h_D=h`$ in (10). Suppose $`D\subset D'`$ and that every character of $`\operatorname{Gal}(D'/K)`$ which does not factor through $`G`$ has order divisible by $`5^a`$, for $`a\ge1`$. Use primes on $`F',d',\epsilon'`$ for the corresponding larger-field data. Then
```math
h_D\mid h_{D'},\qquad
                   h_{D'}/h_D\equiv\pm1\pmod{5^a}.
```
Consequently the rational number
```math
\frac{M_{E,F'}}{M_{E,F}}
           =5^{-2(\epsilon'-\epsilon)}
                 \frac{M_{A,F'}}{M_{A,F}}
           \ \in\ 1+5^a\mathbb Z_5                                      \tag{11}
```
is defined without assigning a 5-adic value to the unknown $`M_E`$.

To prove the index assertion use the $`E`$-row of §4 at a prime $`\ell\ne5`$, where all its columns are integral. Both the full point lattice over $`F'`$ and the column lattice are stable under $`g+g^{-1}`$ for each $`g\in\operatorname{Gal}(D'/K)`$. Indeed these operators preserve the $`c`$-fixed points and the span of the differences applied to $`Y`$. The rational character projectors grouped by exact kernel have symmetric coefficients in $`\mathbb Z[1/5]`$. Thus they give direct summands over $`\mathbb Z_\ell`$, even at two. The old summands give exactly the old index there. For the subgroup $`H=\operatorname{Gal}(D'/D)`$, the averaging projector $`|H|^{-1}\sum_{g\in H}g`$ takes the full lattice onto the old full lattice by the norm on points. It sends $`Y_{D'}`$ to $`(d/d')Y_D`$, a unit rescaling at $`\ell`$. Here the CM translations can be chosen once on the minimal cyclic field of each character orbit, independently of the ambient field. The differences then project onto the old column lattice.

On a new summand belonging to a cyclic quotient of order $`5^j`$, choose $`g`$ generating the quotient. The operator $`g+g^{-1}`$ satisfies the monic integral polynomial with roots $`\xi+\xi^{-1}`$, once for each inverse pair of primitive $`5^j`$-th roots $`\xi`$. The same polynomial acts by zero on the successive mod-$`\ell`$ layers of the finite lattice quotient. Its reduced roots are distinct and each has degree
```math
f=\min\{i\ge1:\ell^i\equiv\pm1\bmod 5^j\}.
```
Indeed Frobenius fixes the sum precisely when it fixes or interchanges the two inverse roots. Each layer therefore has dimension a multiple of $`f`$. Thus $`v_\ell(h_{D'}/h_D)`$ is nonnegative and each new summand contributes a power of $`\ell`$ congruent to $`\pm1\bmod5^a`$. There is no contribution at 5 by (10). This proves both assertions.

The number $`d'-d`$ counts the new characters. They come in rational orbits of size $`\varphi(5^j)`$ with $`j\ge a`$, so $`c_E^{d'-d}\equiv1\bmod5^a`$. Formula (10) now gives (11). In particular the relative quantities $`M_{E,F}/M_E`$ and $`5^{-2\epsilon}M_{A,F}/M_A`$ have the same limit in $`1+5\mathbb Z_5`$ along every increasing cofinal sequence of finite layers. For each fixed $`a`$ the tower has only finitely many characters of order less than $`5^a`$, so all later quotients are one modulo $`5^a`$ once these characters have appeared.

## 7. What remains of the rational leading term

These identities isolate the missing real normalization as one common scalar. Even after inserting the absolute twist values from (3) and (4), equation (2) reads
```math
M_E=5^{2\epsilon} M_A\,\frac{M_{E,F}}{M_{A,F}} .
```
The right side still needs an independent determination of $`M_{E,F}`$ in the original sign. Every nontrivial induced representation in §3 has disappeared. In particular, multiplying $`C_E`$ and all $`C_{E,F}`$ by the same positive constant preserves the leading-coefficient identities, all nontrivial Gross–Zagier values and the arithmetic results of the tower. This limitation concerns only the comparison identities. The actual analytic functions are fixed. It is the fixed rational constituent obstruction of the [descent note](descent.md) in this specific family. The relative result (3) does not prove a 5-adic valuation of $`M_E`$ before its rationality is known.

## Sources and scope

The source checks use the preprints at https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771 .

* The height, total real period, full lattice and rational rank-at-most-one formula are in the October 7 exact formula, §§1–2. The theorem on $`s_q\le1`$ is used only over $`\mathbb Q`$ for $`A`$. The isogeny statement there is for finite Sha. The finite-isogeny Selmer argument in §2 above keeps only the 5-primary groups, and relies on ordinary arithmetic duality and the restriction-of-scalars volume comparison.
* The split conductor-one normalization in the same §2 is $`2A_E^{\rm area}H_{\rm abs}(P_K)/(c_E^2\sqrt{151})`$. The October 6 two-primary manuscript, §2, identifies the factor two as the conversion from the absolute Poincaré pairing to its relative version over $`K`$. The modular degree cancels by $`(\deg\phi)A_E^{\rm area}=8\pi^2c_E^2(f,f)_N`$.
* The October 7 Goldfeld manuscript, §3, and the October 7 pointwise 2-converse manuscript, the height comparison in its pointwise section, both use [Cai–Shu–Tian, Theorem 1.1](https://doi.org/10.2140/ant.2014.8.2523). They specify unnormalized character sums and the conductor multiplier $`f_\chi\sqrt{151}`$ on solving for the height. Their displayed applications are to quadratic characters. The full primitive formula for the higher-order characters in (6) is an additional theorem input. The [degree-five calculation, §§1 and 9](tame-quintic.md) checks the conventions against [Cai–Shu–Tian, Theorems 1.1 and 1.5, Special case 1](https://arxiv.org/pdf/1408.1733v2). In particular the conductor-one equality alone would not verify the constants at nontrivial characters, since the conductor-one derivative in this example vanishes.
* If (6) uses an extra rational factor that is a unit at 5 for each inversion pair, the corresponding product must be inserted on the right of the real identity in (3). The index assertions and the valuation (4) remain unchanged under that modification. The conductor and discriminant factors in §5 cannot be changed by a nonunit without revisiting (4).

The computations of this note are conditional on the earlier arithmetic and modular proofs. They are not a proof of the rational rank-two formula.
