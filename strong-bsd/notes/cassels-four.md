# Rank four, an unramified quadratic twist and two different sources of the same Selmer classes

Proof attempt pending independent review. Put
```math
\begin{gathered}
 D=15121,\qquad E:y^2=x(x-10)(x-17),\quad A=E_D,\quad C=E_{-3},\quad B=E_{-3D},\\
 F=\mathbb Q(\sqrt D),\qquad H=\mathbb Q(\sqrt{-3}),\qquad
 K=\mathbb Q(\sqrt{-3D}),\qquad L=FH.
 \end{gathered}
```
Over $`K`$ the two curves $`E,A`$ are related by the everywhere unramified quadratic extension $`L/K`$. They have the same local two-descent conditions at every place. Nevertheless the six-dimensional common space has the following two interpretations:
```math
\begin{array}{c|cc}
       &\operatorname{rank}&\mathrm{Ш}[2^\infty]\\ \hline
  E/K &4&0\\
  A/K &0&(\mathbb Z/4)^4 .
 \end{array}                                                       \tag{1}
```
Over $`L`$ the original curve has rank four and $`\mathrm{Ш}(E/L)[2^\infty]\simeq(\mathbb Z/2)^4`$, even though the two-primary group vanishes over all three quadratic subfields.

For a curve $`J/M`$ of analytic rank $`r`$, let
```math
\mathcal B_M(J)=\frac{L^{(r)}(J/M,1)\#J(M)_{\rm tors}^2}
                          {r!\,\Omega_{J/M} R_{J/M} P_{J/M}} .
```
Use the full periods with the field discriminant factor, the regulator for the summed logarithmic $`x`$-height and the finite Tamagawa product. Omit $`M`$ for the rationals. The analytic comparison under the period arguments below is
```math
\boxed{\quad
  \mathcal B_K(E)=\mathcal B(E)\mathcal B(B),\qquad
  \mathcal B_K(A)=2304,\qquad
  \mathcal B_L(E)=144\,\mathcal B_K(E).
 \quad}                                                            \tag{2}
```
Both $`E/K`$ and $`E/L`$ have analytic rank four. Neither (1) nor (2) establishes the absolute strong formula in rank four.

## 1. Six rational descents

Use the coordinates $`x,x-10d`$ for the twist by $`d`$, identifying the rational two-torsion by the ordered roots. The arithmetic inputs for $`E,A,B`$ are [`cassels-full-two.md`](cassels-full-two.md) §5, [`cassels-odd.md`](cassels-odd.md) §1 and [`cassels-companion.md`](cassels-companion.md) §1. In order $`E,A,C,B`$, the rational Selmer dimensions are $`4,6,2,4`$. For $`C`$ the two generators are the torsion classes
```math
(170,30),\quad(-30,-70).
```
Indeed $`D`$ is a square at $`2,3,5,7,17,\infty`$, and all possible entries away from $`D`$ are local squares at $`D`$. Thus the Selmer group of $`C`$ lies in that of $`B`$ and is the subspace unramified at $`D`$. In the basis in the companion note that subspace is spanned by the two rational point classes, giving precisely the two classes displayed above. Thus $`C`$ has rank zero and trivial two-primary Sha.

The integer calculation of [`cassels-four.py`](../checks/cassels-four.py) gives the table below. Write $`\Delta`$ for the sum of the local norm dimensions, $`u`$ for the dimension of the common Selmer space, and $`j`$ for the dimension of the intersection of the rational point subspaces. The latter gives the logarithm to base two of the point index by the Kummer sequence for the sum isogeny, as in [`cassels-tower.md`](cassels-tower.md) §1.

| Curves | Norm dimensions at $`\infty,2,3,5,7,17,D`$ | $`\Delta`$ | $`u`$ | $`j`$ |
|---|---|---:|---:|---:|
| $`E,A`$ | $`0,0,0,0,0,0,2`$ |2|4|0|
| $`E,C`$ | $`1,1,2,1,0,1,0`$ |6|0|0|
| $`E,B`$ | $`1,1,2,1,0,1,2`$ |8|0|0|
| $`A,C`$ | $`1,1,2,1,0,1,2`$ |8|0|0|
| $`A,B`$ | $`1,1,2,1,0,1,0`$ |6|2|0|
| $`C,B`$ | $`0,0,0,0,0,0,2`$ |2|2|2|

For local images the program uses the original point generators on the positive twists at the fixed bad places. On the negative twists it supplements the two torsion classes of $`C`$ locally with the abscissae from the companion note. At 3 and $`D`$ the good condition is unramified and the ramified twist has the full torsion image. All local dimensions and the global binary kernels are checked. At the real place of a negative twist the second displayed class supplies the nontrivial sign pair.

For clarity, write $`s_{J,M}(a)`$ for the logarithm to base two of the normalized $`2^a`$-Selmer count. Thus
```math
s_{J,M}(a)=a\operatorname{rank} J(M)+\log_2\#\mathrm{Ш}(J/M)[2^a].
```
For a quadratic step on a curve with full rational two-torsion the count in [`cassels-tower.md`](cassels-tower.md) (1) adds $`\Delta-4+u_{a+1}+c_{a+1}`$ to the sum of the two lower counts at $`a`$ to obtain the upper count at $`a+1`$. Here $`u_i`$ is the common dimension after lifting from level $`i`$, and $`c_i`$ the radical dimension of the sum pairing there.

## 2. First route through the imaginary quadratic field

For $`E/K`$ and $`A/K`$ the rows $`E,B`$ and $`A,C`$ have zero intersection at all levels. Thus
```math
s_{E,K}(a+1)=4a+4,\qquad
         s_{A,K}(a+1)=4+4\min(a,1).
```
The rational input for the latter is $`\mathrm{Ш}(A)[2^\infty]=(\mathbb Z/2)^4`$. These counts prove (1). Both point indices are one and the torsion has order four.

The quadratic field discriminants $`D,-3,-3D`$ multiply to $`9D^2=\operatorname{disc}(K)^2`$, the discriminant of $`L`$, so $`L/K`$ is unramified. All bad primes of $`E/K`$ split since $`D`$ is a square there. Elsewhere both curves have good reduction. At the odd nonsplit places the two local conditions are the same unramified subspace, and at split places they coincide by the twisting isomorphism. Therefore $`\Delta=0`$ and the entire two-Selmer spaces coincide. In particular every common class is a point class on $`E/K`$.

The two-primary group of $`A/K`$ in (1) has all factors of exact order four. The first pairing on the common space is therefore zero. The second has rank four, leaving the two point dimensions. At every later layer only the point dimensions remain on $`A/K`$. Thus
```math
(u_i,c_i)=(6,6),\ (6,2),\ (2,2),\ (2,2),\ldots .
```
Applying the count gives $`s_{E,L}(a+1)=4(a+1)+4`$ for every $`a\ge0`$. This proves the elementary group of order sixteen over $`L`$. The point index at this step is four since the point intersection is exactly the two-dimensional torsion image on $`A/K`$.

## 3. Second route through the real quadratic field

For $`E/F`$, [`cassels-odd.md`](cassels-odd.md) §2 gives the original rational group of points and zero two-primary Sha. For $`C/F`$ the row $`C,B`$ gives $`u_i=c_i=2`$ throughout since both lower Selmer groups come entirely from points. Then $`s_{C,F}(a+1)=2a+2`$, giving the same rank two and zero two-primary Sha. Likewise the row $`E,C`$ gives $`s_{E,H}(a+1)=2a+2`$, completing the assertion for all the quadratic subfields.

There is a point index of four in $`C(F)`$. For each basis element of the common point classes the corresponding point $`R_i\in C(F)`$ can be taken with trace $`T_i`$, one of the two independent torsion points of $`C`$, and twisted difference $`P_i`$, one of the two points of $`B`$. Indeed their Kummer classes agree, so the pair is in the image of the dual isogeny of the tower note. Consequently $`2R_i=T_i+P_i`$ in the embedded groups. The two $`P_i`$ form a free basis modulo torsion by [`cassels-companion-analytic.md`](cassels-companion-analytic.md) §1. The halves already account for the whole index on the free group, so no torsion was gained. Modulo two the nontrivial automorphism sends $`R_i`$ to $`R_i+T_i`$. The fixed space on $`C(F)/2`$ consists precisely of rational torsion classes.

Any class in the common Selmer space of $`E/F,C/F`$ is fixed since all points on $`E/F`$ are rational. On the other side this leaves only the indicated rational torsion classes, every nonzero one ramified in a coordinate at 3. This ramification persists since 3 splits in $`F`$, whereas $`E`$ has good reduction there. The intersection is zero. The norm sum for $`L/F`$ is $`2\cdot6=12`$ since the places contributing to the row $`E,C`$ all split and there are no further contributions. The count gives $`s_{E,L}(a+1)=4a+8`$, in agreement with §2. The index from $`E(F),C(F)`$ into $`E(L)`$ is one. Hence $`E(L)`$ has torsion order four and its free lattice contains that from the two rational rank-two curves with index four.

As a further check, the common space in the row $`A,B`$ is spanned by $`(D,1),(1,D)`$. Modulo twisted torsion these are the two original torsion vectors in the basis of [`cassels-odd.md`](cassels-odd.md) §1. Their pairing is nonzero. The first radical and all later common spaces are zero. This gives $`s_{A,H}(1)=4`$ and $`s_{A,H}(a+1)=2a+6`$ for $`a\ge1`$, so the group over $`H`$ on that twist is a pair of order-four factors modulo its odd part.

## 4. An exact small central value

Under [`cassels-period-proof.md`](cassels-period-proof.md) §4 the positive integral Manin multiplier $`c_\phi`$ of the chosen parametrization is at most two. Indeed $`c_\phi g_0=b_0\le2`$ after the proof of the real scale there. Let $`\omega_1,i\omega_2`$ be the rectangular periods of the original minimal differential, with $`\omega_1,\omega_2>0`$, and use the primitive $`F_f(z)=\sum_{m\ge1}(a_m/m)e^{2\pi imz}`$ of the modular differential. The two cusps $`1/3,2/3`$ are equivalent since the denominator is coprime to 19040. Hence
```math
c_\phi\big(F_f(1/3)-F_f(2/3)\big)=c_\phi\, i\sqrt3 L(C,1)
                                   \in i\omega_2\mathbb Z.
```
Here the difference follows by the quadratic Gauss sum and the Abel limit. Since $`\Omega_C=2\omega_2/\sqrt3`$, the ratio $`L(C,1)/\Omega_C`$ lies in $`\tfrac14\mathbb Z`$. The exponential computation of [`cassels-base-three.gp`](../checks/cassels-base-three.gp) gives $`3.99<L(C,1)<4.01`$. The real period $`2\pi/\operatorname{AGM}(\sqrt{51},\sqrt{30})`$ is between 0.99 and 1.01 by the first geometric and arithmetic means. Thus the ratio is exactly four. In particular the normalized rank-zero term on $`C`$ is one, since $`P_C=64`$ and the torsion has order four.

## 5. Real comparison

The second derivatives on $`E,B`$ are nonzero by [`cassels-full-analytic.md`](cassels-full-analytic.md) and [`cassels-companion-analytic.md`](cassels-companion-analytic.md). By §4 and [`cassels-odd.md`](cassels-odd.md) the two rank-zero central values are $`4\Omega_C,576\Omega_A`$. The rational periods satisfy
```math
\Omega_E=2\omega_1,\quad \Omega_A=\Omega_E/\sqrt D,\quad
 \Omega_C=2\omega_2/\sqrt3,\quad \Omega_B=\Omega_C/\sqrt D .
```
All these models use minimal differentials. The complex factor at one complex place is $`2\omega_1\omega_2`$ for $`E`$, with the field discriminant treated separately. Since $`E`$ has good reduction at both ramified primes its differential remains minimal. Hence
```math
\Omega_{E/K}=\frac{\Omega_E\Omega_B}{2},
 \qquad \Omega_{E/L}=\frac{\Omega_E^2\Omega_B^2}{4}.
```
For $`A/K`$ the period is the same as for $`E/K`$. More explicitly the rational differential on $`A`$ contributes a factor $`1/D`$ at the complex place relative to that of $`E`$. At the prime above $`D`$, the ramification degree is two and scaling to the good minimal model changes the period product by $`D`$. Equivalently $`A`$ is an everywhere unramified twist of $`E`$ there with the same minimal local volumes. All other finite minimality factors are unchanged.

Of the original bad primes only 7 splits in $`K`$. The others keep two components after the unramified base change. All split again in $`L/K`$. The two curves over $`K`$ agree at these places and are good elsewhere, so
```math
P_{E/K}=P_{A/K}=32,\qquad P_{E/L}=32^2 .
```
The rational eigenspaces are orthogonal in the height pairing by Galois invariance. Using the point indices gives
```math
R_{E/K}=2^4R_E R_B,\qquad
             R_{E/L}=4^4 R_E R_B/4^2=16R_E R_B .
```
All three torsion orders are four. Finally $`L(E/K,s)=L(E,s)L(B,s)`$, $`L(A/K,s)=L(A,s)L(C,s)`$ and $`L(E/L,s)=L(E/K,s)L(A/K,s)`$. The leading coefficients with the factorials removed multiply. Substitution proves (2), using $`P_E=16,\ P_B=256`$. In particular
```math
|\mathcal B_K(E)-1|<7.6\cdot10^{-22},\qquad
             |\mathcal B_L(E)-144|<1.1\cdot10^{-19}.
```

On odd primary groups the quadratic sum isogenies split Sha into the corresponding rational groups. In particular the two independent classes on $`A`$ give a factor of nine in the sense of a subgroup on $`A/K`$ and $`E/L`$. With the separate upper bounds of [`three-bound.md`](three-bound.md) on $`A`$ and [`companion-three.md`](companion-three.md) on $`B`$, and the three-primary calculations of the base note, the three-primary groups of $`E/K,A/K,E/L`$ would be respectively zero, $`(\mathbb Z/3)^2,(\mathbb Z/3)^2`$. These further assertions depend on the stated inputs. The normalized ratios in (2) use no such upper bound.
