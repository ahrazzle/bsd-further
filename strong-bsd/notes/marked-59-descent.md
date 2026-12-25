# Direct descent for the real quadratic comparison

Use $`E,F=\mathbb Q(\sqrt{10}),B=X_{-7}`$ and the minimal equations
```math
X_d:\quad Y^2=X^3-73d^2X+72d^3
```
of [`marked-59-calibration.md`](marked-59-calibration.md). That note is called the calibration below. In this notation $`X_1`$ is $`E`$ with the abscissa translated by subtracting 9. The auxiliary imaginary field in this note is $`K=\mathbb Q(\sqrt{-111})`$.

We prove the following results from the classical inputs in the calibration, the finite checks here, and standard CM theory, Chebotarev, Kummer descent and local and global duality specified below. The argument needs independent review. In particular no unrestricted Selmer-corank theorem, odd-primary main conjecture or general BSD formula at small ranks is a hypothesis.

* For each $`d=10,-7,-70,-1110,777,7770`$, the Tate–Shafarevich group of $`X_d/\mathbb Q`$ is trivial and its exact leading-term equality holds. The ranks in that order are $`0,1,1,1,0,0`$.
* For $`B/F`$, the full formula holds with rank two and trivial Tate–Shafarevich group. The two independent generators are those in the calibration.
* For $`E/F`$, restriction gives an isomorphism
```math
\mathrm{Ш}(E/\mathbb Q)\simeq\mathrm{Ш}(E/F) .                  \tag{1}
```
Both two-primary groups are zero. There is no finiteness assumption in (1). The normalized analytic coefficients are equal by (13) of the calibration. The odd-primary group on the original curve and the value of its normalized coefficient remain undetermined here.

The residual argument adapts a two-prime descent over a Hilbert class field. We give the calculation in the maximal $`p`$-power parts of the ring class fields, including the prime-to-$`p`$ trace factor and the finite-singular coordinate. Both signs of the initial trace occur in the applications.

## 1. The third Heegner trace

The calibration supplies the first two pairs
```math
(X_{-7},X_{777}),\qquad (X_{-70},X_{7770})
```
of curves related by twisting by the character of $`K`$. Their conductor-one CM traces on the first member, summed over the entire class group of $`K`$, are on the rational free lines at indices $`8c_{-7},32c_{-70}`$, where $`c_d`$ denotes the differential multiplier of the twist map. The second members have nonzero central values by (5) of the calibration. We add the pair
```math
(X_{10},X_{-1110}).
```
All three first members have precisely the four level primes $`2,5,7,17`$, split in $`K`$. Their multipliers $`c_d`$ divide 4. For the third pair the trace is in the negative eigenspace modulo torsion.

Here and below $`w_d^+,iw_d^-`$ are the periods of the differential $`dX/(2Y)`$ in the convention of the calibration, and $`\Omega_d=2w_d^+`$. The new minimal models have data

| $`d`$ | conductor | product of finite component numbers | good orders at $`11,31`$ |
|---|---:|---:|---|
| $`777`$ | $`1642142880`$ | 512 | $`8,36`$ |
| $`7770`$ | $`16421428800`$ | 2048 | $`16,36`$ |
| $`-1110`$ | $`2345918400`$ | 1024 | $`16,28`$ |

The table uses Tate reduction and point counting in the companion calculation. Each torsion order is four by the last column and the three rational roots. The periods for positive $`d`$ are $`\omega^+/\sqrt d,\omega^-/\sqrt d`$ in positive lengths, interchanged for negative $`d`$ with $`\sqrt{|d|}`$ in the denominator. Thus the two rank-zero companion values from the calibration are
```math
L(X_{777},1)=32\Omega_{777},\qquad
        L(X_{7770},1)=128\Omega_{7770}.                             \tag{2}
```

Put $`d=-1110`$ temporarily. Its sign is negative by the coprime twist rule applied to $`X_{10}`$, which has sign positive. Its twist character from $`E`$ has discriminant $`-4440`$. All the Euler factors agree with the Dirichlet twist by the local checks for $`X_{10}`$ and the coprime twist by $`-111`$. We have the point
```math
R=(-9932070/2809,\ 62341624800/148877).
```
The replay gives
```math
36.69<L'(X_{-1110},1)<36.75,\qquad
           11.00<H_{X_{-1110}}(R)<11.07.
```
In particular the analytic rank is one and we use the classical rank-one theorem. For primitivity the bounds (4) of the calibration apply with the following gcd factors at $`2,3,5,7,17,37`$,
```math
64,\ 81,\ 5^6,\ 49,\ 17^2,\ 37^4 .
```
Their product has cube root below 1300000. The height error after five duplications is below $`62\log 2/(3\cdot4^5)<0.0141`$. Any odd prime divisor of the index would give a nontorsion point of primitive abscissa size at most $`1300000\exp(11.07/9)<5000000`$. The bounded enumeration finds just the three two-torsion points through that bound. Even index is excluded by the two-descent coordinates of $`R`$ and its three torsion translates, none trivial modulo rational squares. In particular $`R`$ is a free generator.

For the new derivative the program uses the scaled arithmetic of the calibration. It checks the sum $`2\sum a_n E_1(\lambda n)/n`$ with $`\lambda=2\pi/\sqrt{2345918400}`$ and coefficients of the indicated twist, through scaled argument 16. As there, the integral from 16 to infinity is omitted. Now $`\lambda>1/8000`$ and there are fewer than 128000 retained terms. Their missing $`E_1(16)`$ costs at most $`4\cdot128000 e^{-16}/16`$, the omitted tail at most $`4\cdot8000 e^{-15.99}/15.99`$. The same series and rounding estimates apply with at most $`256000/2^{144}`$ error in each scaled argument in ordinary units, and the new total error is less than $`0.004`$. The derivative before this enlargement lies in $`(36.70,36.74)`$. The five-duplication estimate lies in $`(11.02,11.05)`$, and the computed ratio of the former to 128 times $`w_{-1110}^+`$ times the latter differs from one by less than $`0.001`$. Hence
```math
\left|\frac{L'(X_{-1110},1)}
                         {128w_{-1110}^+H_{X_{-1110}}(R)}-1\right|
                         <0.004 .                                    \tag{3}
```

Let $`Y`$ be the conductor-one CM trace on $`X_{10}`$. The full height over $`\overline{\mathbb Q}`$ is written $`H_{\rm abs}`$. The rational rank of $`X_{10}`$ is zero by the analytic rank-zero theorem and the calibration. Consequently $`2Y`$ agrees up to torsion with $`Y-\bar Y`$, which identifies with an integer multiple $`kR`$ on the negative twist. The split Gross–Zagier theorem with the normalization of (6) of the calibration gives
```math
\frac{\sqrt{111}\ L(X_{10},1)L'(X_{-1110},1)}
            {4w_{10}^+w_{10}^- H_{X_{-1110}}(R)}
       =\frac{H_{\rm abs}(Y)}{c_{10}^2 H_{X_{-1110}}(R)}
       =\left(\frac{k}{2c_{10}}\right)^2 .
```
Here $`L(X_{10},1)=8w_{10}^+`$ and $`\sqrt{111}\, w_{-1110}^+=w_{10}^-`$. By (3) the displayed square is within relative error $`0.004`$ of $`256`$. Its square root belongs to $`(1/8)\mathbb Z`$ up to sign, so the square is exactly $`16^2`$. This proves
```math
L'(X_{-1110},1)=64\Omega_{-1110}H_{X_{-1110}}(R),\qquad
                                |k|=32c_{10}.                        \tag{4}
```
In all three pairs the initial trace has nonzero Kummer class over $`K`$ at **every odd prime**, once the absence of odd torsion over $`K`$ is noted below. Indeed twice the trace is a power of two times a free generator in the corresponding rational eigengroup, up to torsion, and taking $`1\pm\bar{\ }`$ tests divisibility in that group.

## 2. Residual representations

Use $`A=X_d`$ with $`d=-7,-70,10`$, and fix an odd prime $`p`$. Set $`V=A[p]`$. We record the full-image argument here because some twisting primes divide the original conductor. For $`E`$, use Mazur's prime-degree list and the following residual irreducibility checks from [`three-bound.md`](three-bound.md) §1.

| good $`q`$ | $`a_q(E)`$ | odd degrees at which $`a_q^2-4q`$ is nonsquare |
|---:|---:|---|
| 3 | 0 | $`5,11,17`$ |
| 11 | $`-4`$ | $`3,13,19`$ |
| 19 | 4 | $`7,37,43,67,163`$ |

A rational invariant line would give a rational isogeny of prime degree, excluded by the table. At any of $`5,7,17`$ different from $`p`$, inertia on the original curve supplies a transvection since the split Tate parameter over an unramified extension has valuation two. The $`p`$-th roots of unity are unramified there, and adjoining a $`p`$-th root of that parameter is totally ramified of degree $`p`$. Two conjugate transvections with distinct fixed lines give both elementary subgroups in a basis of those lines. This and the cyclotomic determinant give the full general linear group. Its commutator is $`\operatorname{SL}_2(\mathbb F_p)`$, including at 3 by commuting elementary matrices with a diagonal matrix having entries $`1,-1`$. On commutators the scalar quadratic twist disappears. Thus the image on $`A[p]`$ is also full even for these ramified twists.

The field $`K`$ is not the unique quadratic subfield of $`\mathbb Q(A[p])`$, which would be contained in $`\mathbb Q(\mu_p)`$. Thus the same image holds over $`K`$, even for $`p=3,37`$. In particular there is no nonzero $`p`$-torsion over any abelian extension of $`K`$. Moreover restriction of $`H^1(K,V)`$ to the homomorphisms on $`G_{K(V)}`$ is injective by the central scalar $`-1`$ and inflation-restriction.

Write $`Y\in A(K)`$ for the trace of §1 for the given pair and $`z_1`$ for its nonzero Kummer class. Its sign $`\varepsilon`$ under $`\operatorname{Gal}(K/\mathbb Q)`$ is $`+`$ in the first two applications and $`-`$ in the third. We will show
```math
\operatorname{Sel}_p(A/K)=\mathbb F_p z_1.   \tag{5}
```

## 3. Ring class derivatives and unramified descent

Use one or two distinct rational primes $`\ell`$ outside the support of $`p N_d\cdot111`$, inert in $`K`$, with Frobenius on $`V`$ conjugate to complex conjugation. We can and do take these primes $`>3`$. In particular
```math
p\mid \ell+1,\qquad p\mid a_\ell(A),\qquad \mathrm{Fr}_\ell^2=1
                                              \quad\text{on } V .
```
Let $`m`$ be a squarefree product of these primes, with $`m=1`$ allowed. Write $`\mathcal H_m`$ for the ring class field of conductor $`m`$, $`K_m`$ for its maximal $`p`$-power subextension over $`K`$. The class number of $`K`$ is 8. The ring class exact sequence and absence of extra units give
```math
K_1=K,\qquad
        \operatorname{Gal}(K_m/K)=\prod_{\ell\mid m} G_\ell,\quad
          G_\ell\simeq C_{n_\ell},\quad n_\ell=p^{v_p(\ell+1)} .
```
Indeed the kernel over the Hilbert class field is the product of the relative unit groups of orders $`\ell+1`$. The inertia at $`\ell\mid m`$ is the full corresponding factor, and the prime of $`K`$ above $`\ell`$ splits completely in $`\mathcal H_{m/\ell}`$, because it is generated by the rational integer $`\ell`$.

Take the compatible Heegner points $`y_m\in A(\mathcal H_m)`$ with a fixed split level orientation, under the modular map of the calibration sending infinity to the origin. For $`m'=m/\ell`$ their CM norm and reduction relations are
```math
\operatorname{Tr}_{\mathcal H_m/\mathcal H_{m'}}y_m
           =a_\ell(A)y_{m'},\qquad
    \overline y_m=\varphi_\ell\overline y_{m'}
                              \quad\text{above }\ell,                \tag{6}
```
where $`\varphi_\ell`$ is arithmetic Frobenius on the reduced curve. For these CM relations use the successive quadratic orders and contract the split level ideal. At the inert prime all $`\ell+1`$ quotients from the lower conductor have raised conductor. They form the relative orbit by CM reciprocity. The Hecke sum gives the first identity since $`T_\ell\infty=(\ell+1)\infty`$. For simultaneous primes the quotient operations commute. In reduction after a good-reduction extension, the CM elliptic curve is supersingular and every degree-$`\ell`$ quotient is the Frobenius quotient up to isomorphism. This includes the transported prime-to-$`\ell`$ level subgroup. The map defined over $`\mathbb Q`$ extends at this good prime by the smooth modular curve model and the Néron mapping property, yielding the reduction statement for the compatible points and their conjugates.

Put $`P_m=\operatorname{Tr}_{\mathcal H_m/K_m} y_m`$, so $`P_1=Y`$. Tracing (6) gives
```math
\begin{aligned}
     \operatorname{Tr}_{K_m/K_{m'}}P_m &= a_\ell(A)P_{m'},\\
                         \overline P_m
                  &=\frac{\ell+1}{n_\ell}\varphi_\ell\overline P_{m'} .
 \end{aligned}                                                       \tag{7}
```
For the second identity the kernel of the restriction from the prime-to-$`p`$ subgroup at $`m`$ to that at $`m'`$ has order $`(\ell+1)/n_\ell`$. The restriction is onto since the groups are finite abelian. The factor in (7) is important if the whole relative group has order larger than its $`p`$-part.

Choose generators $`\sigma_\ell`$ of $`G_\ell`$. Define
```math
D_\ell=\sum_{i=0}^{n_\ell-1}i\sigma_\ell^i,\qquad
          Z_m=\left(\prod_{\ell\mid m}D_\ell\right)P_m .
```
Write $`D(m)`$ for the product including $`D(1)=1`$. Then
```math
(\sigma_\ell-1)Z_m
         =D(m')\big(n_\ell P_m-a_\ell(A)P_{m'}\big)
                                                     \in p A(K_m).
```
For $`g\in G_K`$ there is a unique $`t_g\in A(K_m)`$ such that $`pt_g=(g-1)Z_m`$, by §2. Uniqueness makes $`t_g`$ a cocycle. Choose $`R_m\in A(\overline K)`$ with $`pR_m=Z_m`$, and let $`z_m\in H^1(K,V)`$ be the class of
```math
gR_m-R_m-t_g .
```
Over $`K_m`$ this is the ordinary Kummer class of $`Z_m`$.

At a place $`v\nmid m`$, the image of $`z_m`$ as a torsor becomes zero over an unramified extension. It is therefore zero locally. Here are details including the case $`v\mid p`$. At good places the geometric component group is trivial. The bad places all split in $`K`$. From the Tate reductions in the calibration, at odd bad primes the possible types are $`I_2`$ and $`I_2^*`$, with geometric component orders 2 and 4 respectively. At 2 the types are $`III`$ or $`I_2^*`$, again of orders 2 and 4. Thus the **geometric** component groups have order prime to $`p`$, regardless of the residue characteristic.

For a finite unramified extension $`W/U`$ the first cohomology of the connected subgroup of $`A(W)`$ vanishes. On the connected special fiber use Lang's theorem and inflation-restriction. On the successive formal quotients use the residue field normal basis, so that their additive cohomology vanishes. Lifting a coboundary step by step and using completeness proves the assertion for the whole formal group. The image in the component group has order prime to $`p`$, so $`H^1(W/U,A(W))`$ has no $`p`$-part. This proves the stated local vanishing by inflation-restriction. At the complex places there is no condition to check. Hence every $`z_m`$ is locally Kummer off $`m`$.

## 4. Singular coordinates and both signs

Let $`\lambda`$ be the prime of $`K`$ over $`\ell\mid m`$. The local action on $`V`$ is trivial since $`A`$ has good reduction at $`\ell\ne p`$ and $`\varphi_\ell^2=1`$ on $`V`$. A finite class is unramified and evaluated at the arithmetic Frobenius of $`K_\lambda`$, denoted by $`\mathrm{Fr}_\lambda`$. A singular coordinate is evaluation at a tame inertia generator $`g`$ mapping to $`\sigma_\ell`$. Such a generator can be fixed on the $`p`$-part since the local extension is totally ramified of degree $`n_\ell`$ and $`K_{m'}`$ splits there. Then
```math
\boxed{\displaystyle
        z_m(g)=-\ell\,\varphi_\ell^{-1}
                             z_{m'}(\mathrm{Fr}_\lambda).}          \tag{8}
```
Use reduction to identify $`V`$ with the corresponding torsion of the special fiber. Inertia has trivial action on the reduction of $`R_m`$, hence $`z_m(g)`$ reduces to $`-\bar t_g`$. By (7) and the formula for $`Z_m`$, this is
```math
\left(\frac{a_\ell(A)}p-
                      \frac{\ell+1}{p}\varphi_\ell\right)\overline Z_{m'} .
```
The displayed integral coefficients are formed **before** applying the endomorphisms to the reduced point. Substitute $`\overline Z_{m'}=p\overline R_{m'}`$, and use
```math
a_\ell(A)-(\ell+1)\varphi_\ell
             =-\ell\,\varphi_\ell^{-1}(\varphi_\ell^2-1)
```
on geometric points by the Frobenius polynomial. The lower field splits locally, so $`t_{\mathrm{Fr}_\lambda}`$ for that lower derivative is zero. The right side applied to $`\overline R_{m'}`$ is precisely the right side of (8). This proves (8) for arbitrary $`v_p(\ell+1)`$.

The nontrivial involution of $`K/\mathbb Q`$ acts on unramified coordinates by $`\varphi_\ell`$ and on singular coordinates by $`\ell^{-1}\varphi_\ell=-\varphi_\ell`$, by conjugation on tame inertia. Thus (8) is an isomorphism interchanging the signs. By local Tate duality and the Weil pairing, the Kummer space is self-annihilating and the singular quotient pairs perfectly with it. The local invariant is unchanged by the involution. Thus the singular line of a given sign pairs perfectly with the finite line of that same sign.

For clarity we give the simultaneous prime selection argument. For independent eigenclasses $`u_j`$ in $`H^1(K,V)`$ of signs $`\epsilon_j`$, their restrictions to $`G_{K(V)}`$ are independent homomorphisms by §2. The joint image is a submodule of a direct sum of copies of the simple natural representation. It must be the full direct sum, since a proper submodule would give a nonzero relation by semisimplicity of the direct sum and the scalar endomorphism ring of $`V`$. Let $`\tau`$ be complex conjugation. For $`r\in G_{K(V)}`$, the restriction to this subgroup turns the eigenclass relation into an identity of homomorphisms, so
```math
u_j((r\tau)^2)=(1+\epsilon_j\tau)u_j(r).
```
Each endomorphism has rank one. The common kernel of the homomorphisms is normal over $`\mathbb Q`$, by equivariance and the sign relation. Choose $`r`$ and apply Chebotarev to $`r\tau`$ in the resulting finite quotient. This gives infinitely many inert primes with the required residual Frobenius, avoiding any fixed finite set, and independent prescriptions of zero or nonzero unramified localizations for the $`u_j`$. At a chosen place above such a prime the Frobenius over $`K`$ is represented by $`(r\tau)^2`$. Changing the place preserves the vanishing tests.

Suppose a nonzero $`-\varepsilon`$ Selmer class $`u`$ exists. Choose $`\ell`$ detecting $`z_1`$ and $`u`$. Then $`z_\ell`$ has a nonzero singular coordinate of sign $`-\varepsilon`$. Pair it with $`u`$. At $`\ell`$ the invariant is nonzero, while at all other places both classes are Kummer. This contradicts global reciprocity. Next suppose an $`\varepsilon`$ Selmer class $`u`$ is independent of $`z_1`$. Take $`\ell_1`$ detecting $`z_1`$ and annihilating $`u`$. The $`-\varepsilon`$ projection of $`z_{\ell_1}`$ is nonzero by its singular coordinate. Select $`\ell_2\ne\ell_1`$ detecting that projection and $`u`$. This is legitimate for the projection even though it may be ramified at $`\ell_1`$. Now $`z_{\ell_1\ell_2}`$ has nonzero singular projection of sign $`\varepsilon`$ at $`\ell_2`$. Pairing with $`u`$ there gives a nonzero invariant. The other sign pairs to zero. At $`\ell_1`$ the localization of $`u`$ vanishes, and elsewhere both classes are Kummer. The same contradiction proves (5).

By the Kummer exact sequence, (5) gives $`\mathrm{Ш}(A/K)[p]=0`$. Over $`K`$ the companion twist is isomorphic to $`A`$. Restriction followed by corestriction multiplies by two, so the odd-primary Tate–Shafarevich groups vanish over the rationals for **both** members in each of the three pairs.

## 5. Two-descent on the rational curves

Use split two-descent with the roots $`(r_1,r_2,r_3)=(-9d,d,8d)`$ on $`X_d`$. We use the first two squareclasses of $`x-r_i`$, the third being determined by the product. For $`x=r_i`$ the vanishing factor is replaced by $`\prod_{j\ne i}(r_i-r_j)`$, and the origin gives two ones. This identifies $`H^1(\ ,X_d[2])`$ with pairs of squareclasses and computes the Kummer map. At all good places outside 2 a Selmer class is unramified. Consequently the rational search uses two squareclasses supported at the primes $`2,5,7,17`$ and the sign, extended by $`3,37`$ for the last three twists.

In the following table each row lists the numbers of pairs left after the successive real, 2, 5, 7 and 17 tests, and then 3 and 37 if present. Start with 1024 pairs for five generators or 16384 for seven. The last column gives extra local abscissae used to complete the images. The other image generators are the points on the first two roots and the specified free generators, using abscissae $`-8,-1`$ on $`X_1`$ because of the translation, $`65,-20795/81,-9932070/2809`$ on their respective rank-one curves, and no free points on the rank-zero curves.

| $`d`$ | numbers left | extra local tests, place and abscissa |
|---|---|---|
| $`1`$ | $`512,64,32,16,16`$ | none |
| $`10`$ | $`512,64,16,8,4`$ | $`(2,-2),(17,1)`$ |
| $`-7`$ | $`512,64,32,16,8`$ | $`(17,1)`$ |
| $`-70`$ | $`512,64,16,8,8`$ | none |
| $`-1110`$ | $`8192,1024,256,64,16,8,8`$ | $`(2,-3)`$ |
| $`777`$ | $`8192,1024,256,64,16,4,4`$ | $`(2,4),(5,-5),(17,-1)`$ |
| $`7770`$ | $`8192,1024,256,64,16,4,4`$ | $`(2,-3)`$ |

The replay checks that the cubic value at each extra abscissa is locally square. The image generated at each place has order 2 at a real place, 8 at the rational two-adic place and 4 at an odd place. These are the full local orders. Indeed at a finite extension $`L`$ of a local field of characteristic zero the index of multiplication by two on a sufficiently small formal subgroup is $`|2|_L^{-1}`$ with the residue-normalized absolute value. On the whole local group the index is therefore $`4|2|_L^{-1}`$ by the rational two-torsion. At a real place there are two components. Thus all the local images have been accounted for. The final numbers $`16,4,8,8,8,4,4`$ equal the known orders of the point quotients by two, proving vanishing of every corresponding $`\mathrm{Ш}[2]`$.

## 6. Direct two-descent over the real quadratic field

Let $`t=\sqrt{10}`$, with $`\mathcal O_F=\mathbb Z[t]`$. At places outside $`2,5,7,17`$ both curves have good reduction. The squareclasses supported on these four finite places have basis
```math
-1,\quad 3+t,\quad 2,\quad t,\quad 7,\quad 17 .   \tag{9}
```
Here is one elementary verification. The real quadratic Minkowski bound is $`\sqrt{40}/2<4`$. The prime over 2 is nonprincipal since $`a^2-10b^2=\pm2`$ is impossible modulo 5. Its square is principal. The two primes above 3 have classes inverse to one another, and one is in the class of the prime over 2 by the element $`2+t`$ of norm $`-6`$. Thus inverting 2 kills the class group. Every supported squareclass is represented by a unit after inverting the four places. The primes at 7 and 17 are inert and principal. The ramified primes above 2 and 5 have the same nontrivial class since their product is $`(t)`$. Hence the possible valuation pairs there have equal parity and are generated by $`(2,0),(1,1)`$, from $`2,t`$. The ordinary unit group is generated by $`-1,3+t`$. Indeed $`3+t`$ has norm $`-1`$, and a positive unit strictly between 1 and $`3+t`$ would have $`0< b<1`$ in $`a+bt`$ by comparing its two embeddings and using $`3+t+(3+t)^{-1}=2t`$. This proves (9) by taking the free valuation basis and the ordinary units modulo squares.

Use the original roots $`(0,10,17)`$ for $`E`$ and $`(-56,-7,63)`$ for $`B`$. Start with $`64^2=4096`$ pairs of classes. For the local images use the points at the first two roots and the field generators of the calibration with abscissae $`1,8`$ for $`E`$ and $`65,-20795/810`$ for $`B`$. The following additional local abscissae complete the images. The count order in the last column is the real embeddings $`t>0,t<0`$, then the places over $`2,5,7,17`$.

| curve | at 2 | at 5 | at 7 | at 17 | numbers left |
|---|---|---|---|---|---|
| $`E`$ | $`-1,-2-t`$ | none | $`-t`$ | $`-2-t`$ | $`2048,1024,128,64,32,16`$ |
| $`B`$ | $`1-t`$ | $`-2-2t`$ | none | $`-1-t`$ | $`2048,1024,64,32,32,16`$ |

For the local square tests the two inert fields use valuation parity and the residue norm to $`\mathbb F_p`$ modulo squares. At 5 use the uniformizer $`t`$ and the residue modulo $`t`$. At 2 use the same uniformizer. A unit $`a+bt`$ has $`a`$ odd and is a square precisely when its residue modulo $`t^5`$ is a square. This follows by Hensel lifting since $`v_t(2)=2`$. Write residues as $`(a\bmod8,b\bmod4)`$. The two square residues of units are $`(1,0),(3,2)`$, by expanding $`(a+bt)^2`$. In particular the unit class is represented by the smaller of the residue pair and its product by $`(3,2)`$ in lexicographic order. These tests verify all displayed extra points locally. Each generated image has order 2 at a real place, 16 above two and 4 at every odd tested place, the full orders by the local argument in §5.

The final size 16 on each curve equals the order of its rational point quotient over $`F`$ by (13) of the calibration. Thus both field two-primary groups vanish.

## 7. Consequences and replay

For any odd prime the plus and minus parts of the Tate–Shafarevich group over a quadratic field identify with the corresponding groups on the original and twisted curves over the rationals. One can use restriction and corestriction on both curves under the twist identification. Their composites are multiplication by two on the rational groups and $`1+\sigma,1-\sigma`$ over the field. These maps respect local triviality, and two is invertible on the groups in question without any finiteness assumption. For $`B`$ the two rational constituents are $`X_{-7}`$ and $`X_{-70}`$, both with odd groups zero by §4. For $`E`$ the additional rational constituent is $`X_{10}`$, also with odd groups zero. Together with §§5–6 this proves (1) and triviality of $`\mathrm{Ш}(B/F)`$.

The rational conclusions for the six twists now follow from the calibration and (2), (4) above, using the stated Tamagawa and torsion factors and the full generators. For $`B/F`$ combine the triviality just proved with the exact computation $`M(B/F)=1`$ in the calibration. Its algebraic and analytic ranks are two by the distinct character decomposition there. This example splits over $`\mathbb Q`$ into rank-one factors. On the other side of (1) the rank-two rational factor remains.

Run the two files together with cypari2 available, keeping them in the same directory.

```sh
python3 -B marked-59-calibration.py
python3 -B marked-59-descent.py
```

The second script imports the finite arithmetic functions of the first. Its local squareclass tables use only exact rational operations. It also checks the residual irreducibility tests, the class number of $`K`$, the three additional Tate reductions, the new height and bounded point enumeration, and the derivative interval. The CM relations, duality and comparison theorems used in the proof are external mathematical inputs.

The companion calculation is in [`marked-59-descent.py`](../checks/marked-59-descent.py).
