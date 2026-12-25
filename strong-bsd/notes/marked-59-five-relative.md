# A rank-three formula over the quintic field of discriminant 14161

**Research draft, 20 December 2026.** The proposed rank-three formula concerns a twist over a quintic field. It uses the preceding [order-five argument](marked-59-five.md). The last row of the table retains the rational rank-two input. The finite checks leave the formula for the leading term and the descent for review. The note has no Lean verification or external review.

Retain the notation of [`marked-59-five.md`](marked-59-five.md), including
```math
\begin{gathered}
 E:y^2=x(x-10)(x-17),\qquad A=E^{(-119)},\qquad K=\mathbb Q(\sqrt{-119}),\\
 F=\mathbb Q(t),\qquad t^5-t^4-t^2+3t-1=0,\qquad
 L=FK,\qquad G=\operatorname{Gal}(L/K)=\langle\sigma\rangle .
 \end{gathered}
```
Use the additional rational twist $`J=E^{(13209)}`$, where $`13209=119\cdot111`$. Write $`C_{X,k}`$ for the first nonzero Taylor coefficient at 1 of the uncompleted $`L`$-function with all finite factors, $`R_{X,k}`$ for the regulator on the full free point group with **relative** height, and $`\Omega_{X,k}`$ for the full BSD period including the inverse square root of the absolute discriminant. Put $`M_{X,k}=C_{X,k}/(\Omega_{X,k}R_{X,k})`$ and omit the rational base field. Heights have absolute diagonal $`H_X(P)=\lim 4^{-n}h_x(2^nP)`$, and the relative pairing is the absolute pairing multiplied by $`[k:\mathbb Q]`$.

Here is a proposed calculation of the following table, including arithmetic determinations of the Tate–Shafarevich groups.

| Curve and base | analytic and point rank | $`M`$ | torsion order | component product | $`\mathrm{Ш}`$ |
|---|---:|---:|---:|---:|---|
| $`J/\mathbb Q`$ | 0 | 256 | 4 | 1024 | $`(\mathbb Z/2)^2`$ |
| $`A/\mathbb Q`$ | 1 | 4 | 4 | 64 | 0 |
| $`A/F`$ | 3 | 64 | 4 | 1024 | 0 |
| $`E/F`$ | 4 | $`16M_E`$ | 4 | 256 | $`\mathrm{Ш}(E/\mathbb Q)`$ |

The last line retains the rational analytic rank-two input. The first three lines do not use the real leading coefficient of the rank-two curve or assume finiteness of its full Tate–Shafarevich group. Besides the inputs of [`marked-59-five.md`](marked-59-five.md), this calculation uses the split and ramified explicit Gross–Zagier formulas specified below, Cassels's two-descent pairing, the Cassels–Tate pairing and standard duality and restriction-of-scalars facts. The argument requires independent review.

## 1. Rational twists and their real coefficients

Use the short minimal models
```math
X_d:y^2=x^3-73d^2 x+72d^3,\qquad
                 A=X_{-119},\qquad J=X_{13209}.
```
Tate's algorithm gives the data below in prime order $`2,5,7,17`$ and then $`3,37`$ when present. The two signs are the signs of the functional equations.

| Curve | conductor | sign | types | component numbers |
|---|---:|---:|---|---|
| $`A`$ | 2265760 | $`-1`$ | $`III,I_2,I_2^*,I_2^*`$ | $`2,2,4,4`$ |
| $`J`$ | 27916428960 | $`+1`$ | $`III,I_2,I_2^*,I_2^*,I_0^*,I_0^*`$ | $`2,2,4,4,4,4`$ |

Both have torsion exactly the four rational two-torsion points. The odd residual images exclude odd torsion, and no root has both differences from the other roots square, by testing $`d=-119,13209`$ in $`(-9d,d,8d)`$. Write $`w_+,iw`$ for the periods of $`E`$ with $`w_+,w>0`$, as in [`marked-59-five.md`](marked-59-five.md). Thus
```math
\Omega_A=2w/\sqrt{119},\qquad \Omega_J=2w_+/\sqrt{13209}.
```
The coefficient sequence of $`X_d`$ is $`a_n(E)\chi_d(n)`$, including at bad places by the local types and traces.

The rational point
```math
R=(12206961/289,\ 42636851676/4913)
```
is primitive modulo torsion on $`A`$. We give the details along with the rank bounds. Use two-descent on $`X_d`$ as in [`marked-59-descent.md`](marked-59-descent.md) §5. The two squareclasses of the first two root differences have support in the sign and the bad primes. The local images on $`A`$ are generated at every tested place by the first two root points and $`R`$. For $`J`$ use the first two root points, adding the abscissa 4 at 2. The script verifies the local image orders $`2,8,4`$ at real, two-adic and odd places, respectively. Starting with all pairs on the given support, the numbers remaining after the real and then the finite tests in the indicated prime order are
```math
A:\quad512,64,32,8,8,\qquad
     J:\quad8192,1024,256,64,32,16,16 .                              \tag{1}
```
Thus $`A`$ has rank one by the nontorsion point $`R`$ of [`marked-59-five.md`](marked-59-five.md), and $`\mathrm{Ш}(A/\mathbb Q)[2]=0`$. The two-adic image proves indivisibility by two modulo torsion. At 13 the group has order 12 and $`[4]R=(1,11)`$ in reduction, so three is also excluded.

For the remaining index bound, write $`a=-1033753,b=-121331448`$ for the coefficients of $`A`$. The numerator $`x^4-2ax^2-8bx+a^2`$ in duplication is at least $`\max(1,|x|^4)`$ over the reals by completing the square. The two forms have coefficient absolute sums below $`e^{28}`$. For every rational point $`S`$ of infinite order, $`2S`$ reduces nonsingularly everywhere because all the component groups have exponent at most two. Hence for $`m\ge 1`$
```math
h_x(2^mS)\le 4^m H_A(S)\le h_x(2^mS)+28/3 .
```
At $`m=5`$ the finite test gives $`15.982<H_A(R)<15.993`$. If the free index were at least four, there would be $`S`$ of height less than one, so the abscissa of $`2S`$ would have primitive size below $`e^4<55`$. But the cubic is negative throughout $`[-55,55]`$. This proves primitivity.

The real intervals in §6 give
```math
\begin{aligned}
    &10.152<L'(A,1)<10.154,\quad
       0.15880<\Omega_A<0.15883,\quad 3.99<M_A<4.01,\\
    &\left| L(J,1)/\Omega_J-256\right|<0.02 .
 \end{aligned}                                                       \tag{2}
```
For the exact central value apply the quadratic Gauss sum to the modular primitive of $`E`$ at $`a/13209`$ with primitive numerator. These cusps are all equivalent at level 19040. Their denominator invariant is 119, coprime to $`19040/119`$. The weights sum to zero. Therefore the integral multiplier $`c_\phi\in\{1,2\}`$ of [`marked-59-five.md`](marked-59-five.md) gives a real closed period
```math
c_\phi\sqrt{13209}\,L(J,1)\in w_+\mathbb Z .
```
It follows that $`M_J=L(J,1)/\Omega_J=256`$. The analytic rank-zero theorem gives rational rank zero for $`J`$.

For the rational derivative use $`K'=\mathbb Q(\sqrt{-111})`$, split at every prime of the conductor of $`A`$. The map to $`A`$ obtained from the $`\chi_{-119}`$-weighted translates by $`a/119`$ of $`\phi`$ followed by twisting has differential multiplier $`c_\phi`$ up to sign. Indeed $`2265760=\operatorname{lcm}(19040,119^2)`$, and the matrix identity and Gauss sum in [`marked-59-calibration.md`](marked-59-calibration.md) §2 apply with fundamental discriminant and twisting parameter both $`-119`$. This checks the actual level at the two common bad primes.

Let $`T`$ be the unnormalized maximal-order Heegner trace for this map over $`K'`$. With $`\mathcal A_X=\int_{X(\mathbb C)}|\omega_X\wedge\overline{\omega_X}|`$, the classical split conductor-one Gross–Zagier formula as in [`marked-59-calibration.md`](marked-59-calibration.md) §4 gives
```math
L'(A,1)L(J,1)=
               \frac{2\mathcal A_A}{c_\phi^2\sqrt{111}}H_A(T).
```
Here $`\mathcal A_A=2w w_+/119`$ and $`\Omega_A\Omega_J=2\mathcal A_A/\sqrt{111}`$. The anti-invariant point rank over $`K'`$ is zero by $`J`$, so twice the trace agrees modulo torsion with an integral multiple $`m R`$. We obtain
```math
256 M_A=\frac{H_A(T)}{c_\phi^2 H_A(R)}
                         =\left(\frac m{2c_\phi}\right)^2 .
```
By (2) this forces $`|m|=64c_\phi`$ and $`M_A=4`$. In particular $`T`$ has nonzero Kummer class at **every odd prime** over $`K'`$. Divisibility there would imply divisibility of the rational trace $`T+\overline T`$.

The one- and two-prime descent in [`marked-59-descent.md`](marked-59-descent.md) §§2–4 applies to $`A/K'`$. The residual argument is unchanged under quadratic twist, the class number is eight and all geometric component orders are powers of two. It gives plus Selmer dimension one and minus dimension zero at every odd prime. Restriction and quadratic descent give
```math
\mathrm{Ш}(A/\mathbb Q)=0,\qquad
         \mathrm{Ш}(J/\mathbb Q)[p^\infty]=0 \quad(p\ne2).                 \tag{3}
```

## 2. A rank-zero pairing

For $`J`$ take the two triples
```math
D=(21,-21,-1),\qquad D'=(2,-222,-111).
```
Their products are squares. The script checks membership in (1) and independence modulo the rational torsion using the first squareclasses. Thus they give a basis of $`\mathrm{Ш}(J/\mathbb Q)[2]`$. To check the exponent, apply Cassels's explicit conic tangent formula as in [`cassels-full-pair.md`](cassels-full-pair.md) §2. Use $`r=(-9d,d,8d)`$ for $`d=13209`$, with the covering equations
$`D_i z_i^2=x-r_i t_0^2`$. For $`t_0=1`$ the conics omitting $`z_1,z_2,z_3`$, respectively, are
```math
z_3^2-21z_2^2=7d,\qquad z_3^2+21z_1^2=17d,\qquad
                      z_1^2+z_2^2=10d/21 .
```
Take $`(z_2,z_3)=(49,378)`$, $`(z_1,z_3)=(23,462)`$, and $`(z_1,z_2)=(7,79)`$ on the three conics. The resulting tangent forms, scaled rationally, are
```math
-49z_2+18z_3-4403t_0,\qquad
       23z_1+22z_3-10693t_0,\qquad 7z_1+79z_2-6290t_0 .
```
The table gives $`x`$, residues $`z`$ modulo $`q^n`$ with $`t_0=1`$, and the three Hilbert symbols of the forms against $`D'_i`$.

| $`q`$ | $`x`$ | $`n`$ | $`z`$ | symbols |
|---:|---:|---:|---|---|
| 2 | 4 | 4 | $`9,15,2`$ | $`+,-,+`$ |
| 3 | 12 | 2 | $`4,8,3`$ | $`+,+,+`$ |
| 5 | 3 | 1 | $`2,1,2`$ | $`+,+,+`$ |
| 7 | 175 | 2 | $`19,7,14`$ | $`+,+,+`$ |
| 17 | 1 | 2 | $`43,172,242`$ | $`+,+,+`$ |
| 37 | 1 | 2 | $`57,435,660`$ | $`-,-,+`$ |

The lifts exist by $`v_q(z_i^2-(x-r_i)/D_i)\ge n+v_q(2z_i)`$ and $`n>v_q(2z_i)`$. The given precision determines the squareclasses of the tangent values. At infinity take $`x=0`$ and all three negative roots. The last two forms are negative, so the product there is positive. At every other finite place use a primitive local point off the tangent zeros. Each conic projection remains primitive and the conic is unimodular. The tangent value has even valuation, as seen in local coordinates $`uv=\lambda w^2`$ with unit $`\lambda`$ and tangent $`v=0`$. The product of all symbols is therefore $`-1`$. The alternating pairing on the two-dimensional quotient is perfect, excluding any nonzero two-torsion class divisible by two. Together with (3) this gives $`\mathrm{Ш}(J/\mathbb Q)\simeq(\mathbb Z/2)^2`$.

## 3. Odd-primary transfer to the dihedral field

We give the details of the group-ring argument, adapting [`tame-quintic.md`](tame-quintic.md) §§6–7 to the unramified extension. Write $`c`$ for complex conjugation, $`v=\sigma-1`$, $`N_G=\sum_{g\in G}g`$ and $`\theta=\sigma-\sigma^{-1}`$. Retain $`Y,\widetilde Y,B,C,W^\pm`$ from [`marked-59-five.md`](marked-59-five.md). At an odd prime $`p`$ let
```math
S=\operatorname{Sel}_p(E/L),\qquad D_0=E(L)/p\subset S,\qquad
  U=\mathbb F_p[G]\,u_1
```
with $`u_1`$ the Kummer class of $`Y`$. In particular $`cu_1=-u_1`$. We have
```math
U=W/pW\subset D_0,\qquad
             \dim U=4,\qquad N_G u_1=0 .                             \tag{4}
```
Indeed $`W`$ injects modulo $`p`$ since $`E(K)[p]=0`$. At 5 the order-five derivative check gives $`v^3u_1\ne0`$, whereas $`v^4u_1=N_Gu_1=0`$. At the other odd primes use $`\widetilde Y=\pm4c_\phi B`$, the anti-basis $`B,C`$, and the invertible operator $`\theta`$ on $`W`$ localized there. The corresponding cyclotomic integer $`\zeta_5-\zeta_5^{-1}`$ has absolute norm five and $`\theta`$ exchanges the two signs.

### The pairing over all five places

For $`s\in S^+`$ we claim
```math
vs\in U.                          \tag{5}
```
Use the auxiliary primes $`q`$ of [`marked-59-five.md`](marked-59-five.md) §1, choosing Frobenius $`c`$ on $`L`$ and on $`V=E[p]`$ at one selected place. At that place every $`c`$-equivariant linear map $`h:S\to V`$ occurs as evaluation of the finite classes on arithmetic Frobenius over $`L`$. To see this, the image over $`L`$ contains $`\operatorname{SL}_2`$. For $`p\ge5`$ its image in the common quotient with the dihedral group is trivial by perfectness and solvability. At 3 the common quotient has order at most two since $`\operatorname{GL}_2(\mathbb F_3)`$ has order 48, so the commutator remains in the image. The same central scalar and simple module argument as in [`marked-59-five.md`](marked-59-five.md) §1 gives an element $`r\in G_{L(V)}`$ realizing $`h/2`$ on all restricted classes. Then $`(cr)^2`$ realizes $`h`$ and Chebotarev gives the chosen place.

Pair $`s`$ with $`u_q`$ from (2) of [`marked-59-five.md`](marked-59-five.md) over $`L`$. Only the five places over $`q`$ contribute. Transport their labels to the chosen place by $`g\in G`$. The finite and singular coordinates pair by a common nonzero scalar times the determinant on $`V`$ by local Tate duality and the Weil pairing. Here one uses the same tame generator after transport as in (3) of that note. The singular term is $`\varphi_q^{-1} h(gu_1)=h(cg u_1)=-h(g^{-1}u_1)`$, since $`-q=1`$ in the residue field and $`\varphi_q=c`$ on $`V`$. Reciprocity gives
```math
\sum_{g\in G}\det(h(gs),h(g^{-1}u_1))=0.
```
The tensor $`\sum_g gs\otimes g^{-1}u_1`$ is negated by $`c`$ on reindexing, so its alternating projection lies in $`S^+\wedge S^-`$. Since independent linear forms on both signs are allowed by $`h`$, this projection vanishes. Projecting the symmetric tensor in its first slot to $`S/U`$ therefore gives zero. The only relation on the five second factors is their sum by (4). Hence the five $`gs`$ agree modulo $`U`$, proving (5).

For $`p\ne5`$, both $`v`$ and $`\theta`$ are invertible on the augmentation summand, the kernel of $`N_G`$. Equation (5) puts the plus part of that summand in $`U`$ and $`\theta`$ gives the minus part. All these classes are point classes. Therefore the corresponding summand of $`\mathrm{Ш}(E/L)[p^\infty]`$ vanishes, since otherwise there would be a nonzero class of order $`p`$ there. The invariant part is precisely restriction of $`\mathrm{Ш}(E/K)[p^\infty]`$ by restriction and corestriction through degree five.

### The characteristic-five calculation

At $`p=5`$, restriction identifies $`S^G`$ with $`\operatorname{Sel}_5(E/K)`$, by inflation-restriction and unramified descent of the local point conditions. This group equals $`E(K)/5`$ by [`marked-59-five.md`](marked-59-five.md), with plus dimension two and minus dimension one. Thus $`D_0^G=S^G`$. The full point quotient $`D_0`$ has dimension seven by the three base dimensions and the four trace-zero dimensions.

Take an actual point $`P_0\in E(K)`$ representing $`v^3 u_1`$ under this restriction. This invariant class is nonzero and plus because $`cvc=-\sigma^{-1}v`$. There exists $`T_0\in E(L)`$ with
```math
P_0=v^3\widetilde Y+5T_0,\qquad
                    N_GT_0=P_0 .                                    \tag{6}
```
The second identity follows by taking the norm, since there is no five-torsion. The nilpotent $`v`$ on $`D_0`$ has three blocks. Since $`v^4=N_G`$ acts nontrivially and $`v^5=0`$, their sizes are $`5,1,1`$. In particular $`N_GD_0`$ is one plus line and $`vD_0=U`$ by dimension and containment in $`W/5W`$.

From (5) we obtain $`S^+\subset D_0`$ since $`S^G\subset D_0`$. Hence $`c=-1`$ on $`S/D_0`$. This forces $`\sigma=\sigma^{-1}`$ there, so $`G`$ acts trivially. We get an injection
```math
S/D_0\longrightarrow\ker(N_G:D_0/vD_0\to D_0^G)^+,\qquad
               s\bmod D_0\longmapsto vs\bmod vD_0 .
```
The sign follows from $`cvc=-\sigma^{-1}v`$ and $`vS\subset D_0`$, and injectivity from $`S^G\subset D_0`$. The target has dimension one. Indeed the size-five block can be generated by the plus projection of $`T_0`$, since it has the nonzero plus norm in (6). Its invariant line is plus and the remaining two invariant lines have opposite signs, giving the other two blocks.

Thus $`\dim\mathrm{Ш}(E/L)[5]\le1`$. A nonzero divisible part of the five-primary group would have a Tate module of rank one by Selmer finiteness. Its $`G`$-action must be trivial since $`\mathbb Z_5^\times`$ has no element of order five. But the norm kills the whole primary group, since it factors through the zero group over $`K`$, and on a trivial Tate module it acts by five. Hence this primary group is finite. The perfect alternating Cassels–Tate pairing now rules out dimension one. We have proved
```math
\mathrm{Ш}(E/L)[5^\infty]=0.                     \tag{7}
```

### Descent to $`F`$

For odd primes take the two signs of $`c`$ over $`L`$ and $`K`$ via the quadratic norm identities, reversing the sign on the twist $`A`$. The result just proved for five and the transfer at every other odd prime give the same odd-primary groups over $`F`$ as over $`\mathbb Q`$ for both curves.

At two, the kernel bound in [`marked-59-five.md`](marked-59-five.md) §3 and $`\dim\operatorname{Sel}_2(E/\mathbb Q)=4`$ from [`marked-59-descent.md`](marked-59-descent.md) §5 bound $`\dim\operatorname{Sel}_2(E/F)`$ by six. The rank is four and the torsion contributes two dimensions, proving vanishing of the two-primary group. For $`A/F`$, use the restrictions of scalars of $`E/F`$ and $`A/F`$ from $`F`$ to $`\mathbb Q`$. Over $`L`$ their actions on the five copies of $`E`$ are the permutation action on $`G`$ and its quadratic sign twist. On the complements of $`N_G/5`$, the operator $`\theta`$ intertwines these actions and has determinant of magnitude five. These homomorphism matrices and their inverses on the complements descend over $`\mathbb Q`$ after inverting five. Thus they identify the complementary two-primary groups by functoriality and Shapiro. The base part for $`A`$ vanishes by (3). This proves the arithmetic comparisons
```math
\mathrm{Ш}(E/F)\simeq\mathrm{Ш}(E/\mathbb Q),\qquad \mathrm{Ш}(A/F)=0 .     \tag{8}
```

## 4. Regulators and the two finite corrections

Let $`\langle\ ,\ \rangle`$ be the absolute Néron–Tate pairing, with full abscissa height on the diagonal. For characters $`\chi\ne1`$ of $`G`$ put
```math
B_\chi=\sum_{j=0}^4\chi(\sigma)^{-j}\sigma^jB,\qquad
   H_\chi=\langle B_\chi,B_{\chi^{-1}}\rangle,\qquad
   \mathcal D=\prod_{\{\chi,\chi^{-1}\}} H_\chi .
```
Use the bilinear extension to complex coefficients and one factor for each of the two inverse pairs. Each $`H_\chi>0`$ since the orbit of $`B`$ spans the four-dimensional cyclotomic space.

To compute the regulator take the rational bases and add the following columns in $`W`$, using $`1\le j\le 2`$:
```math
E_j=(\sigma^j-\sigma^{-j})B,\qquad
        A_j=(\sigma^j+\sigma^{-j}-2)B .
```
They correspond to actual points on $`E(F)`$ and $`A(F)`$, respectively. The first pair is a basis of $`W^+`$. Away from five apply $`\theta`$ to the anti-basis $`B,C`$ of [`marked-59-five.md`](marked-59-five.md). This works integrally at 2 too, because $`\theta`$ and its inverse anticommute with $`c`$. At five,
$`\mathbb Z_5[G]/(N_G)\to W\otimes\mathbb Z_5`$ given by $`1\mapsto B`$ is an isomorphism by (4). In the basis indexed by the four nonidentity elements, conjugation is negative inversion and the two differences form the required plus basis. The second pair has index five in $`W^-`$, since its columns in $`B,C`$ are $`(-2,1)`$ and $`(-3,-1)`$.

There is a further index in combining the rational and trace-zero lattices. It is the size of the image of the norm to the rational point group modulo five. Indeed a base point has norm five times itself, and a trace equal to five times a rational point can be removed by subtracting that point. All torsion is rational and multiplication by five is an automorphism on it. The norm for $`F/\mathbb Q`$ is the same sum of the five translates, also on the twist after identification over $`L`$. At five the signs split, and (6) gives exactly one plus line in the norm image on $`D_0`$. The corresponding plus and minus images are those of the two fields of definition under the twist, since averaging with $`1\pm c`$ recovers the signs modulo five. Thus the additional index is five for $`E/F`$ and one for $`A/F`$. In both cases the **total index is five**.

In the coefficient space of the five translates of $`B`$ the Gram matrix for the relative pairing $`5\langle\ ,\ \rangle`$ is circulant. Its eigenvalue on a nontrivial character is $`H_\chi`$, since the ordinary squared length of the coefficient vector is five. Each reflection sign has one eigenvalue from each pair. The Euclidean Gram determinants of the columns for $`E`$ and $`A`$ are respectively 4 and 20, from the matrices $`2I`$ and $`\left(\begin{smallmatrix}6&4\\4&6\end{smallmatrix}\right)`$. The base part is orthogonal and contributes $`5^2 R_E`$ and $`5 R_A`$, respectively. Dividing by the square of the total index gives
```math
R_{X,F}=4 R_X\mathcal D \qquad (X=E,A).        \tag{9}
```

For the period use a rational minimal differential and the convention of [`tame-quintic.md`](tame-quintic.md) §8. Include its finite factors $`|\omega_X/\omega_{\min,\nu}|_\nu`$, with a uniformizer of absolute value the reciprocal of the residue field size. The two complex integrals are each $`\mathcal A_X`$, and the discriminant divisor is 119. For $`E`$ all differentials remain minimal. At 7 and 17 the completions of $`F`$ are the rational one and two copies of $`K_q`$, since the decomposition group normalizes the inertia reflection and therefore equals it. Over each quadratic completion $`A`$ becomes $`E`$ and the rational differential becomes $`1/\sqrt{-119}`$ times the minimal one up to a unit. The resulting finite product $`119^2`$ cancels the factor $`119^{-2}`$ in $`\mathcal A_A^2/\mathcal A_E^2`$. All other places are unramified. Thus
```math
\Omega_{X,F}=\frac{\Omega_X\mathcal A_E^2}{119}
                               \qquad (X=E,A).                     \tag{10}
```
At 2 and 5 the component numbers stay two over the inert degree-five extensions. At each of 7 and 17 the rational completion keeps its original component number. At each extra completion both curves have nonsplit $`I_4`$ and component number two. The total component product is therefore multiplied by 16 in both cases. The torsion order remains four by the calculation over $`L`$ in [`marked-59-five.md`](marked-59-five.md).

## 5. Ramified Gross–Zagier and the leading coefficients

Use Cai–Shu–Tian, Theorem 1.1, and Theorem 1.5, Special case 2 and its following example, https://arxiv.org/pdf/1408.1733v2 . The character $`\chi`$ inflated from $`G`$ has conductor one. No level prime is inert and the only prime whose square divides the level is split. The ideals over the common primes 7 and 17 have order dividing two in the class group, so both character values are 1, distinct from $`a_7=a_{17}=-1`$. Thus the two Heegner conditions hold, and $`\mu(N,-119)=2`$. The derivative has all finite factors, since each common prime divides the level exactly once and divides the discriminant. The unit factor is one.

The formula uses the entire Hilbert class group, so its character sum is
```math
\sum_{j=0}^4\chi(\sigma)^{-j}\sigma^jY
                         =\pm 4c_\phi B_\chi
```
in the complexified point space by (7) of [`marked-59-five.md`](marked-59-five.md). Choosing the initial CM class differently multiplies this equality by a character value that cancels in the pairing. In the normalization of [`tame-quintic.md`](tame-quintic.md) §1 the relative Poincaré height over $`K`$ is twice the absolute one, and the Petersson factor divided by the degree gives $`\mathcal A_E/c_\phi^2`$. Consequently for each inverse pair the zero is simple and
```math
L'(E/K,\chi,1)
       =\frac14\frac{2\mathcal A_E}{c_\phi^2\sqrt{119}}\,
                     16 c_\phi^2 H_\chi
       =\frac{8\mathcal A_E}{\sqrt{119}}H_\chi .                    \tag{11}
```
The factor $`1/4`$ from the common primes and the square of the actual trace multiplier both matter.

The two nontrivial inductions in the degree-five permutation representation are unchanged by the sign twist of $`K`$. Artin formalism now gives
```math
L(X/F,s)=L(X,s)
                     \prod_{\{\chi,\chi^{-1}\}} L(E/K,\chi,s),
                     \qquad X=E,A .
```
The order increases by two, and the leading coefficient multiplies by $`64\mathcal A_E^2\mathcal D/119`$. Comparing with (9) and (10) gives
```math
M_{E,F}=16 M_E,\qquad M_{A,F}=64 .
```
Together with (8), these identities prove the claimed table. In particular the absolute formula over $`F`$ for $`A`$ follows from the separately proved arithmetic order and the real calculation. For $`E`$ the unknown common base factor persists.

## 6. Replay and error budgets

Run the following in the [checks directory](../checks/) with [`marked-59-descent.py`](../checks/marked-59-descent.py) and [`marked-59-calibration.py`](../checks/marked-59-calibration.py).

```bash
python3 -B marked-59-five-relative.py
```

The script uses PARI for local curve arithmetic, Hilbert symbols and integral Fourier coefficients. It imports the squareclass routines of [`marked-59-descent.py`](../checks/marked-59-descent.py) and the scaled-integer operations of [`marked-59-calibration.py`](../checks/marked-59-calibration.py). The real error estimates are those of [`marked-59-calibration.md`](marked-59-calibration.md) §5 with the following cutoffs.

* With $`\lambda=2\pi/\sqrt{2265760}`$ between $`1/250`$ and $`1/230`$, use the folded derivative $`2\sum a_n(A)\Gamma(0,n\lambda)/n`$. There are 3833 terms through argument 16. Use the same 128-term series for the integral from $`n\lambda`$ to 16 as in the calibration. The missing $`\Gamma(0,16)`$ costs at most $`4\cdot4000\,e^{-16}/16`$ and the omitted tail at most $`4\cdot250\,e^{-15.99}/15.99`$. The total is less than $`0.0002`$. The integer approximation lies between $`10.1528`$ and $`10.1536`$.
* With $`\beta=2\pi/\sqrt{27916428960}`$ between $`1/27000`$ and $`1/26000`$, use $`2\sum a_n(J)e^{-n\beta}/n`$ through argument 21, or 558430 terms. The omitted tail is at most $`4\cdot27000\,e^{-20.99}<0.00009`$ by the decreasing integral bound. The computed ratio is within $`0.01`$ of 256 and $`\Omega_J>0.016`$.
* The scale is $`2^{144}`$, with the same AGM, exponential and logarithm bounds as in the calibration. In particular the exponential recurrence propagates a one-step error at most linearly through fewer than 570000 powers, so the accumulated error in either sum is below $`10^{-20}`$ apart from the tails just specified. The exact duplication and scaled logarithm at $`32R`$ give $`15.982<4^{-5}h_x(32R)<15.983`$ with ample room for rounding.

These checks concern the specified finite and real inputs. They do not check the imported theorems or replace independent verification of the descent and representation arguments.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).

The companion calculation is in [`marked-59-five-relative.py`](../checks/marked-59-five-relative.py).
