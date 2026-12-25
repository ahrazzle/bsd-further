# A rank-four field with a fixed class outside all lower restriction images

Keep the minimal twist models $`X_d:Y^2=X^3-73d^2X+72d^3`$ of [`marked-59-calibration.md`](marked-59-calibration.md), called the calibration. Write
```math
B=X_{-7},\quad C=X_{-70},\quad D_0=X_{-111},\qquad
       M=\mathbb Q(\sqrt{10},\sqrt{777}),\qquad
       L_u=\mathbb Q(\sqrt u)\quad (u=10,777,7770).
```
All three curves are isomorphic over $`M`$. We use the four rank-one results for $`d=-7,-70,-111,-1110`$ proved in the calibration, [`marked-59-descent.md`](marked-59-descent.md) and [`marked-59-genus.md`](marked-59-genus.md). In particular all four rational Tate–Shafarevich groups are zero, and we have primitive rational generators with the exact leading-value formulas. We also use standard isogeny invariance and Weil restriction compatibility for BSD, split two-descent, and the perfect Cassels–Tate pairing on finite elliptic Tate–Shafarevich groups with restriction and corestriction adjoint. The calculations and these inputs need independent review.

The calculation gives these results.

* The exact rank-four leading-term formula holds for $`B/M`$, with
```math
W=\mathrm{Ш}(B/M)\simeq(\mathbb Z/2)^2.
```
The action of $`\operatorname{Gal}(M/\mathbb Q)`$ on $`W`$ is trivial.
* Take restriction to $`M`$ from every quadratic subfield and both twist models that become isomorphic to $`B`$ over $`M`$. The three nonzero images are the **same line** in $`W`$. This line is also the common kernel of all six corestrictions. In particular the fixed group contains elements outside the sum of the lower restriction images.
* The source groups, restriction kernels and images are as follows. Only orders are shown, and all groups are elementary abelian. There is no other rational twist class to add to these images, as explained in §5.

| field | curve | $`\#\mathrm{Ш}`$ | $`\#\ker(\mathrm{res})`$ | $`\#\operatorname{im}(\mathrm{res})`$ |
|---|---|---:|---:|---:|
| $`L_{10}`$ | $`B`$ | 1 | 1 | 1 |
| $`L_{10}`$ | $`D_0`$ | 1 | 1 | 1 |
| $`L_{777}`$ | $`B`$ | 4 | 2 | 2 |
| $`L_{777}`$ | $`C`$ | 4 | 2 | 2 |
| $`L_{7770}`$ | $`B`$ | 4 | 4 | 1 |
| $`L_{7770}`$ | $`C`$ | 16 | 8 | 2 |

## 1. The integral point lattice

For $`a\in\{7,70,111,1110\}`$ let $`R_a`$ be the rational generator on $`X_{-a}`$ in the earlier notes. Their respective abscissae are
```math
x_7=65,\qquad x_{70}=-20795/81,\qquad
             x_{111}=1639,\qquad x_{1110}=-9932070/2809.
```
Write $`H_a^*=H_{X_{-a}}(R_a)`$ for the full absolute logarithmic abscissa height. Under the isomorphism to $`B`$, the abscissae become $`7x_a/a`$, and the ordinates are multiplied by $`(7/a)^{3/2}`$ with either consistent sign. Denote these points on $`B`$ by $`P_a`$. They are defined over $`M`$, and their Galois characters are the four distinct quadratic or trivial characters corresponding to $`1,10,777,7770`$, respectively. The sign choice has no effect.

The torsion on $`B(M)`$ is precisely the four rational two-torsion points. There is no odd torsion by §2 of [`marked-59-descent.md`](marked-59-descent.md), since $`M/\mathbb Q`$ is abelian and the image over $`\mathbb Q`$ contains the full special linear group in the commutator at each odd prime. A nonzero rational number becomes square in $`M`$ just when its squareclass is $`1,10,777`$ or $`7770`$. By the usual halving criterion on a split cubic with roots $`(-56,-7,63)`$, only the largest root can give a point divisible by two over this real field. Its differences $`119,70`$ do not become squares. Thus no four-torsion of exact order four is present.

For each group character $`\chi`$ put $`e_\chi=\sum_{g\in\operatorname{Gal}(M/\mathbb Q)}\chi(g)g`$. The point $`e_\chi X`$ for $`X\in B(M)`$ is a literal eigenpoint, hence comes from the corresponding rational twist. Since $`\sum_\chi e_\chi=4`$, the quotient of $`B(M)`$ by the $`P_a`$ and torsion is killed by four. To check saturation at two, the first two split Kummer coordinates in the indicated root order for the $`P_a`$ are the pairs
```math
(7x_a/a+56,\ 7x_a/a+7).
```
Use the standard product replacement at a vanishing factor for the two-torsion vectors, and ones at the origin. For each of the 16 subsets of the four generators and each torsion translate, multiply the pairs and test whether both components lie in the four rational squareclasses above. Only the empty subset with trivial translate passes. These 64 tests are in the replay. Thus the $`P_a`$ are a full free basis, and
```math
B(M)=B[2]\ \oplus\
                                  \bigoplus_{a}\mathbb Z P_a         \tag{1}
```
as Galois modules, with the chosen generators.

Each row of the table in the introduction similarly has the two indicated eigenpoint generators in §2, and torsion of order four. Indeed taking invariants for the corresponding subgroup of order two in (1), or taking its anti-invariants using the twist identification, gives the full group. Different character lines are orthogonal for the absolute height by Galois invariance. For any of the seven field and curve pairs $`(J,Y)`$ here, let $`n=[J:\mathbb Q]`$ and $`I`$ the index set of its rational constituents $`X_{-a}`$. With **relative** heights at the field $`J`$ one gets
```math
\operatorname{Reg}_{Y/J}=n^n\prod_{a\in I}H_a^* .
                                                                         \tag{2}
```

## 2. Local factors and the orders

The restriction of scalars of $`Y/J`$ is isogenous over $`\mathbb Q`$ to the product of the $`X_{-a}`$ for $`a\in I`$, by the usual character isogeny. This proves finiteness of the field Tate–Shafarevich groups and transfers the BSD equality by the standard isogeny and Weil restriction results. We compute their orders explicitly to account for all powers of two. The absolute field discriminants are respectively $`40,777,31080`$ for the three quadratic fields and $`31080^2`$ for $`M`$, the product of the three quadratic discriminants.

Write $`Y=X_{-b}`$. All the fields are totally real. Let $`f`$ be the product over finite places of $`|\omega_Y/\omega_{\min,v}|_v`$ for the rational minimal differential and the residue-normalized absolute values over $`J`$. With the full real periods one has
```math
\Omega_{Y/J}=\frac{f}{\sqrt{|\operatorname{disc}(J)|}}
                        \left(\frac{2\omega^-}{\sqrt b}\right)^n,
       \qquad
     \rho=\frac{\prod_{a\in I}\Omega_{-a}}{\Omega_{Y/J}}
             =\frac{\sqrt{|\operatorname{disc}(J)|\,b^n/\prod_{a\in I}a}}{f}.
```
The following table lists the products of the local component numbers above $`2,5,7,17,3,37`$ in that order.

| $`J`$ | $`Y`$ | $`I`$ | $`f`$ | $`\rho`$ | local component products | total $`c`$ |
|---|---|---|---:|---:|---|---:|
| $`L_{10}`$ | $`B`$ | $`7,70`$ | 1 | 2 | $`4,4,4,2,1,1`$ | 128 |
| $`L_{10}`$ | $`D_0`$ | $`111,1110`$ | 1 | 2 | $`4,2,2,2,16,16`$ | 8192 |
| $`L_{777}`$ | $`B`$ | $`7,111`$ | 7 | 1 | $`4,2,2,2,1,1`$ | 32 |
| $`L_{777}`$ | $`C`$ | $`70,1110`$ | 7 | 1 | $`16,4,4,2,1,1`$ | 512 |
| $`L_{7770}`$ | $`B`$ | $`7,1110`$ | 7 | 2 | $`4,4,4,4,1,1`$ | 256 |
| $`L_{7770}`$ | $`C`$ | $`70,111`$ | 70 | 2 | $`4,2,2,4,1,1`$ | 64 |
| $`M`$ | $`B`$ | all four | 49 | 4 | $`16,4,4,4,1,1`$ | 1024 |

Here are details of the local calculation, using the Tate data from the calibration and [`marked-59-genus.md`](marked-59-genus.md). For $`D_0`$, the twist $`-111`$ is locally square at $`2,5,7,17`$, so its local types there are those of $`E`$. In all the cases where a discriminant valuation drops by 12 on minimizing, the finite correction is the residue field order at that place.

* At 2 the field $`L_{777}`$ splits, so the local factors for $`B,C`$ there are the respective squares of 2 and 4. The completions of $`L_{10},L_{7770}`$ are $`\mathbb Q_2(\sqrt{10})`$, and $`M`$ has two such completions. Over this local field $`B,C,D_0`$ are all isomorphic to $`E`$. The component order is 4 and the minimal discriminant valuation is 12 by the conductor and halving argument of the calibration §8. The rational minimal valuations for $`B,D_0`$ are 6 and for $`C`$ it is 12. Thus only $`C/L_{7770}`$ in this table needs a differential factor of 2 here.
* At 5 the curve $`B`$ has split multiplicative reduction of type $`I_2`$, and $`D_0`$ is nonsplit of type $`I_2`$. The field $`L_{777}`$ is inert, and $`L_{10},L_{7770}`$ are ramified. The extension $`M`$ has one place with ramification and residue degrees both two. This gives the entries for $`B,D_0`$ by the multiplicative reduction formulas. For $`C`$ the unramified extension preserves the full component order 4 of $`I_2^*`$. Over $`L_{7770}`$ the twisting parameter becomes the unit $`-70/7770=-1/111`$ modulo squares, a square at 5. Thus the reduction is nonsplit $`I_4`$ as for the base change of $`E`$. The original valuation 8 becomes 16, dropping to 4 on minimization. This contributes 5 to $`f`$.
* At 7 the field $`L_{10}`$ is inert, so $`B`$ retains the full component order 4 of type $`I_2^*`$, and $`D_0`$ becomes split $`I_2`$. At the two ramified quadratic fields write the unit twist over $`L_u`$ as $`-b/u`$ for $`u=777,7770`$ and $`b=7,70`$. Its squareclasses in that row and column order are
```math
\begin{pmatrix}
                  \text{square}&\text{nonsquare}\\
                  \text{nonsquare}&\text{square}
              \end{pmatrix}.
```
Since $`E`$ has nonsplit multiplicative reduction, these give orders 2 and 4 respectively after ramification to type $`I_4`$. In $`M`$ there is one place with both degrees two, so the reduction is split $`I_4`$. Again the valuation drops from 16 to 4 after the ramified extension. Each ramified quadratic case contributes 7 to $`f`$, while the quartic case contributes 49.
* At 17 the fields $`L_{10},L_{777}`$ are inert and $`L_{7770}`$ splits. There are two primes in $`M`$. All the relevant multiplicative reductions have component order 2 and the extensions are unramified. Finally only $`D_0`$ has bad reduction at $`3,37`$, each of which splits in $`L_{10}`$, giving two factors 4 at each rational prime. No other bad prime occurs.

Put $`m_a=L'(X_{-a},1)/(\Omega_{-a}H_a^*)`$. In order $`7,70,111,1110`$ the preceding rank-one results give $`m_a=2,8,16,64`$. Artin factorization and (2) give the order
```math
\boxed{\displaystyle
            \#\mathrm{Ш}(Y/J)=\frac{16\rho}{n^n c}\prod_{a\in I}m_a .}      \tag{3}
```
This gives the six source orders in the introduction and $`\#W=4`$. In particular $`W\simeq(\mathbb Z/2)^2`$ by the perfect alternating pairing. For $`M`$ the real identity in the convention of (2) is $`L^*(B/M,1)=256\,\Omega_{B/M}\operatorname{Reg}_{B/M}`$.

## 3. Testing the restriction kernels by the other point lattice

Let $`L=L_{777}`$ or $`L_{7770}`$, so $`M=L(\sqrt{10})`$. Write $`Y=B`$ or $`C`$ and $`Y'`$ for the other curve. Let $`\sigma`$ generate $`\operatorname{Gal}(M/L)`$, and identify $`Y'`$ with $`Y`$ over $`M`$ by the twist isomorphism. There is a natural isomorphism
```math
H^1(\langle\sigma\rangle,Y(M))
        =\frac{Y(M)^{\sigma=-1}}{(1-\sigma)Y(M)}
        \simeq Y'(L)/2Y'(L).                                        \tag{4}
```
Indeed by (1) the denominator is exactly twice the negative free summand, and the two-torsion is fixed. The same decomposition with the signs twisted applies when $`Y=C`$.

Use the canonical identification $`Y'[2]\simeq Y[2]`$ matching the roots in the order in §4. For $`U\in Y'(L)`$, the inflation of (4) to $`H^1(L,Y)`$ is the image of its Kummer class in $`H^1(L,Y[2])`$. In fact if $`2V`$ is the image of $`U`$ on $`Y`$, the transported Kummer cocycle is $`g\mapsto\epsilon(g)gV-V`$ with $`\epsilon`$ the sign of $`M/L`$. Subtracting the coboundary $`gV-V`$ in $`Y`$ leaves zero on $`G_M`$ and the image of $`U`$ off $`G_M`$. Thus by inflation-restriction
```math
\ker(\mathrm{Ш}(Y/L)\to W)
     \ \simeq\
  \left\{ U\bmod 2Y'(L):
    \delta_{Y'}(U)_v\in\delta_Y(Y(L_v))\ \text{at every }v\right\}. \tag{5}
```
In particular no further quotient of this local test space is needed. The Kummer maps in (5) use the first two coordinates of the split two-descent.

At split places of $`M/L`$ the two Kummer conditions coincide. At odd places of simultaneous good reduction they are both the unramified condition, including the places of $`L`$ over 3 and 37. Both real places split. It therefore suffices to check $`2,5,7`$ over $`L_{777}`$, since 10 is square in the inert completion over 17, and $`5,7,17`$ over $`L_{7770}`$, since the completion at 2 already contains $`\sqrt{10}`$.

## 4. Exact local tables

Use the root orders $`(-56,-7,63)`$ for $`B`$ and $`(-560,-70,630)`$ for $`C`$. Encode an element of $`Y'(L)/2Y'(L)`$ by a four-bit integer, from least to most significant bit as follows. First take the points at the first two roots of $`Y'`$, then the two points in the appropriate row below **on $`Y'`$**. The abscissae come directly from (1).

| $`L`$ | curve of the points | first free abscissa | second free abscissa |
|---|---|---|---|
| $`L_{777}`$ | $`B`$ | $`x_7`$ | $`7x_{111}/111`$ |
| $`L_{777}`$ | $`C`$ | $`x_{70}`$ | $`70x_{1110}/1110`$ |
| $`L_{7770}`$ | $`B`$ | $`x_7`$ | $`7x_{1110}/1110`$ |
| $`L_{7770}`$ | $`C`$ | $`x_{70}`$ | $`70x_{111}/111`$ |

On the right of (5), for the local images on $`Y`$, start with the first two torsion points and the **first** free point on $`Y`$. Add the following local abscissae where indicated, writing $`t=\sqrt u`$ for $`L=L_u`$.

| $`u`$ | $`Y`$ | 2 | 5 | 7 | 17 |
|---|---|---|---|---|---|
| 777 | $`B`$ | none | $`-t`$ | $`-7t`$ | split in $`M/L`$ |
| 777 | $`C`$ | none | none | $`-21-21t`$ | split in $`M/L`$ |
| 7770 | $`B`$ | split in $`M/L`$ | $`-2-2t`$ | $`-7-7t`$ | $`1`$ |
| 7770 | $`C`$ | split in $`M/L`$ | none | $`-7t`$ | none |

The finite script verifies square values of the cubic at these abscissae and checks that the generated local images have the full orders. These are 8 at the tested two-adic places, which are rational completions, and 4 at odd places by the local index formula of the descent. At a pair of split rational places the data used are rational and give identical images and tests. At an inert place over $`p`$ use valuation parity and the residue norm to $`\mathbb F_p`$ modulo squares. At an odd ramified place use $`t`$ as uniformizer and the ordinary residue square test. For $`a+bt`$ the valuation there is $`\min(2v_p(a),1+2v_p(b))`$. At the rational two-adic completions use valuation parity and the odd part modulo 8.

The successive surviving indices in (5) are as follows. Each row is labelled by **the source of restriction $`Y`$**, so the candidates are points on the opposite row's curve.

| $`u`$ | $`Y`$ | first test | second test | third test |
|---|---|---|---|---|
| 777 | $`B`$ | $`0,1,10,11`$ | $`0,1`$ | $`0,1`$ |
| 777 | $`C`$ | $`0,3,8,11`$ | $`0,3,8,11`$ | $`0,3`$ |
| 7770 | $`B`$ | $`0,1,6,7,10,11,12,13`$ | $`0,7,10,13`$ | $`0,7,10,13`$ |
| 7770 | $`C`$ | all 16 | all 16 | $`0,2,4,6,9,11,13,15`$ |

These are in the prime orders of §3. The last row gives an elementary subgroup of order eight in a group of order sixteen. By the perfect alternating pairing a finite two-primary group has cyclic elementary divisors in pairs. Thus this group is itself elementary, as are the groups of order four. Equation (3) and these kernel tests prove all the orders in the introduction.

## 5. The common image and the fixed classes

For an isomorphism over $`M`$ identifying a lower model with $`B`$, use restriction followed by this isomorphism. Its adjoint for the perfect Cassels–Tate pairings is transport by the inverse followed by corestriction. Changing the isomorphism by a sign has no effect on $`W`$.

First, for $`L_{10}`$ and $`L_{7770}`$ the restriction on $`\mathrm{Ш}(B/L_u)`$ is zero. The two composites of corestriction followed by restriction on $`W`$ are $`1+\sigma`$ for the respective nonidentity elements fixing these fields. Both are zero. Since $`W`$ has exponent two, these two involutions act as the identity. They generate $`\operatorname{Gal}(M/\mathbb Q)`$.

Second, over $`L_{777}`$ the images from $`B`$ and $`C`$ are orthogonal. Indeed corestricting a class transported to $`B`$ from $`C`$ gives zero, since the two conjugates of the twisting map add to zero. The cancellation here can be seen by first pulling the class to $`M`$ and using the projection formula for a sum of conjugate maps on the class over $`L_{777}`$. Equivalently, on restriction of scalars the diagonal map from $`C`$, followed by the twisting isomorphism and the norm to $`B`$, is the zero morphism over $`L_{777}`$. By adjunction this proves orthogonality. In a two-dimensional symplectic space a line is its own orthogonal, so the nonzero images coincide.

For the third nonzero map, from $`C/L_{7770}`$, identify $`C`$ over $`L_{7770}`$ with $`D_0`$, since the ratio $`111/70`$ is $`7770/70^2`$. The isomorphism $`D_0\to B`$ can be taken over $`L_{777}`$, since $`111/7=777/7^2`$. Thus corestriction of this third image to $`\mathrm{Ш}(B/L_{777})`$ is zero. In fact before the latter isomorphism, the composition on $`D_0`$ is
```math
\operatorname{Cor}_{M/L_{777}}\operatorname{Res}_{M/L_{7770}}
       =\operatorname{Res}_{L_{777}/\mathbb Q}
                           \operatorname{Cor}_{L_{7770}/\mathbb Q},
```
by the two linearly disjoint quadratic fields. The middle rational group $`\mathrm{Ш}(D_0/\mathbb Q)`$ vanishes. The third nonzero image is therefore orthogonal to the first one, hence equal to it.

This proves that the sum of the six images is a single line. By adjunction the intersection of the six adjoint kernels is its orthogonal, the same line. For completeness, $`j(E)\ne0,1728`$ so the geometric automorphisms fixing the origin are just signs. The twists over each quadratic subfield becoming isomorphic to $`B`$ over $`M`$ are exactly the two classes for that subfield in our table. Over $`\mathbb Q`$ the four possibilities have trivial groups. Thus adding all these twist models to ordinary restrictions from proper subfields still leaves a one-dimensional quotient of $`W`$.

The rank-four formula here comes from four rational rank-one constituents. The calculation gives no leading-term identity on a rational irreducible rank-two constituent.

## 6. Finite replay

The companion script uses cypari2 to check all seven rows of the local factor table independently by Tate reduction over the number fields. For the quartic field it uses the minimal polynomial of the sum of the two displayed square roots. At each place it also checks the contribution to the finite differential factor in the product.

```sh
python3 -B marked-59-four.py
```

It tests the full field basis, local squareclasses and kernel lists of §4, the relevant splitting and unit tests, and the arithmetic of the factor table and (3). The underlying rational point, local reduction and rank-one results are the inputs from the three earlier notes. The pairing functoriality and isogeny-invariance arguments are independent of this finite replay.

The companion calculation is in [`marked-59-four.py`](../checks/marked-59-four.py).
