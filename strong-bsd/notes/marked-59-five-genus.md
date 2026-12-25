# A genus trace giving absolute rank two and three over a quintic field

**Research draft, 20 December 2026.** The proposed rank-two and rank-three calculations use the [relative comparison](marked-59-five-relative.md) and the [genus-character calculation](marked-59-genus.md). The programs check the class arithmetic and Fourier integrals. The trace identity and its use in descent still need review. The note has no Lean verification or external review.

Let $`F=\mathbb Q(t)`$ for the real root of $`t^5-t^4-t^2+3t-1`$. With
```math
E:y^2=x(x-10)(x-17),\qquad
  X_d:y^2=x^3-73d^2 x+72d^3,\qquad X=X_{-111},\quad J=X_{13209},
```
the proposed results are
```math
\begin{array}{c|cc}
    & J/F & X/F\\ \hline
 \operatorname{ord}_{s=1} L=\operatorname{rank} & 2 & 3\\
 \#\mathrm{torsion} &4&4\\
 \prod c_\nu&262144&65536\\
 \mathrm{Ш} &(\mathbb Z/2)^2&0\\
 C/(\Omega R)&65536&4096
 \end{array}                                                        \tag{1}
```
using the leading coefficient, full period and relative regulator conventions of [`marked-59-five-relative.md`](marked-59-five-relative.md). These give the full BSD equality for both entries. The rank-two point space on $`J/F`$ has zero rational part. Thus this calculation does not identify the rank-two real coefficient of $`E/\mathbb Q`$.

Use the rational results for $`X`$ in [`marked-59-genus.md`](marked-59-genus.md) and for $`J`$ in [`marked-59-five-relative.md`](marked-59-five-relative.md). They give ranks one and zero, $`M_X=16`$, $`M_J=256`$, with Tate–Shafarevich groups zero and $`(\mathbb Z/2)^2`$ respectively. The generator on $`X`$ is $`R=(1639,53200)`$. The previous arguments use no low-corank BSD formula. Here the further inputs include the CM, multiplier, cohomology and height ingredients of [`marked-59-five.md`](marked-59-five.md) and the ramified ring class Gross–Zagier theorem specified in §6. All steps are proposed for independent review.

## 1. A point with primitive trace

Put $`K=\mathbb Q(r)`$, $`r=\sqrt{-119}`$, $`L=FK`$, $`G=\operatorname{Gal}(L/K)=\langle\sigma\rangle`$, and let $`c`$ be complex conjugation. This is the unramified cyclic extension of degree five over $`K`$ from [`marked-59-five.md`](marked-59-five.md) §3. Retain the generator there,
```math
\sigma t=\frac{t^4-t^3-2t+3}{2}
           +r\frac{-11t^4+3t^3-6t^2+22t-21}{238}.
```
In particular $`c\sigma c=\sigma^{-1}`$. Use the operators
```math
N_G=\sum_{g\in G}g,\qquad
            \lambda=\sigma+\sigma^{-1},\qquad
            \theta=\sigma-\sigma^{-1}.
```
The torsion of $`X(L)`$ consists of the rational two-torsion. For odd primes use the residual argument of [`marked-59-five.md`](marked-59-five.md) §1 with a quadratic twist as in [`marked-59-descent.md`](marked-59-descent.md) §2. Halving the three roots $`999,-111,-888`$ would require, respectively, square roots of $`1110,-1110,-1887`$. None belong to $`L`$, whose only quadratic subfield is $`K`$.

Use the three integer arrays den, xn and yn in [`marked-59-five-genus.py`](../checks/marked-59-five-genus.py) as coefficients in ascending order of polynomials $`d_0,x_0,y_0`$. Define
```math
Q=\left(\frac{x_0(t)}{d_0(t)^2},
               \frac{y_0(t)}{d_0(t)^3}\right),\qquad
       C=\lambda Q,\qquad Z=\theta Q .
```
The script checks the equation, nonzero ordinate of $`Z`$ and the exact trace
```math
N_G Q=(-888,0)-R.                          \tag{2}
```
In particular the orbit of $`Q`$ contains a nonzero cyclotomic representation in addition to the rational line. The point $`Q`$ was found from numerical CM sums. In the proof the arrays define an algebraic point first, and the link to the CM trace is proved separately.

Write $`W=\ker(N_G:X(L)\to X(K))`$. This is torsion-free. A class whose trace is torsion has a unique trace-zero representative by subtracting the torsion trace. Denote by $`W^\pm`$ its $`c`$-eigenspaces. Since $`Z`$ is a nontorsion element of $`W^-`$, both signs have rank at least two by the rational cyclotomic representation. We next prove the matching upper bound and determine the integral bases.

## 2. Relative descent at two

As in [`marked-59-five.md`](marked-59-five.md) §3, consider the kernel of corestriction on $`\operatorname{Sel}_2(X/F)`$. Use the two squareclasses of $`x-999,x+111`$. They have square norms. The only possible support is above the bad primes. The primes 2, 3 and 5 are inert in $`F`$, so the norm condition gives even valuations there. At 7 and 17 the original two-descent argument in that note applies since $`-111`$ is a local square and the two root differences correspond to $`x_E,x_E-10`$ up to this factor. Thus these valuations too are even.

At 37 there is one simple place and two unramified quadratic places. The valuation at the simple place must be even. The class number of $`F`$ is one, and its positive units modulo squares have the basis $`e_1=t^4-t^3-t+2,\ e_2=t^4-t+2`$ from [`marked-59-five.md`](marked-59-five.md). Thus each global coordinate is a product modulo squares of these units and
```math
a=2t^4-t^3+t+4,\qquad b=3t^4-2t^2-5t+6 ,
```
which generate the two quadratic primes and have norm $`37^2`$. At each quadratic place the local Kummer image consists of pairs with square leading units relative to the rational uniformizer 37. Indeed both nontrivial root generators have rational leading units, which become squares in the quadratic residue field, and their valuation pairs $`(0,1),(1,0)`$ give the full local order four. The nonsquare bits of $`e_1,e_2,a,b`$ after division by their respective powers of 37 are
```math
\begin{pmatrix}0&1&0&0\\1&0&0&0\end{pmatrix}
```
in the order of the primes $`a,b`$. Hence both coordinates lie in the span of $`a,b`$.

Projection to the product of the two coordinates is injective. Indeed the identity-component and formal-point argument at 2 in [`marked-59-five.md`](marked-59-five.md) §3 applies unchanged by the local square $`-111`$. If the two classes agree, the point is formal or the origin and the unit tests modulo four must vanish. But the two images under $`u\mapsto (u^{31}-1)/2\bmod 2`$ are $`t^4+t^2+t+1`$ and $`t^4+t`$, which are independent. Thus the relative Selmer kernel has dimension at most two.

The rational two-Selmer group has dimension three by the rational input for $`X`$. Consequently $`\dim\operatorname{Sel}_2(X/F)\le5`$. The point dimensions already give equality. This proves
```math
\operatorname{rank}W^+=\operatorname{rank}W^-=2,\qquad
               \mathrm{Ш}(X/F)[2^\infty]=0 .
```
Equality of the ranks follows by pairing each nontrivial character with its inverse. For $`J=X^{(-119)}`$ the same relative two-primary vanishing follows from the intertwiner $`\theta`$ on the two complementary restriction-of-scalars summands of [`marked-59-five-relative.md`](marked-59-five-relative.md) §3. Its determinant on the augmentation lattice has magnitude five, hence it and its inverse act there after inverting five. Thus $`\mathrm{Ш}(J/F)[2^\infty]`$ is the rational $`(\mathbb Z/2)^2`$.

## 3. Integral bases at both signs

For nonzero $`P\in W^\pm`$ the shifted abscissa of its image on $`E`$ is $`x_X(P)/(-111)\in F`$. Over $`L(\sqrt{-111})`$ the image has the same absolute canonical height. At 2 the trace condition puts $`P`$ in the identity component and twice the point is formal as in [`marked-59-five.md`](marked-59-five.md) §3. At 3 and 37 the twist is ramified quadratic over the completions of $`L`$, and $`E`$ has good reduction. Inertia negates the point on $`E`$, so twice it is formal there as well. The normalized contribution to its logarithmic abscissa height is at least $`\log 111`$ from these two primes since the local ramification index is two. At 5, 7 and 17 the twisting parameter is a square and the rational local component groups over $`L`$ have exponent two. Thus all subsequent duplication on $`E`$ has no finite cancellation. The real and complex duplication estimates of [`marked-59-five.md`](marked-59-five.md) give
```math
4H_X(P)\ge 2\log2+\log111-\frac4{15}\log16,\qquad H_X(P)>1.33 .
```
For upper bounds, the logarithms of the absolute coefficient sums of the primitive degree-five polynomials of $`x(Q),x(C),x(Z)`$ are below $`5`$ times $`82,122,183`$, respectively. The duplication coefficient sums on the short model of $`X`$ are below $`e^{30}`$. Hence
```math
H_X(Q)<92,\qquad H_X(C)<132,\qquad H_X(Z)<193 .
```

The lattice on $`Z,\lambda Z`$ has covolume at most $`\sqrt5 H_X(Z)/2`$ by the real cyclotomic order calculation of [`marked-59-five.md`](marked-59-five.md) §3. The full anti-lattice has covolume at least $`\pi\cdot1.33/4`$. The index is therefore below 210. As an order-module index it can have prime factors only among the 25 primes $`p<210`$ satisfying at least one of $`p^2<210,\ p=5,\ p\equiv\pm1\bmod5`$.

For each of them the script specifies a completely split prime $`l`$ and tests the two columns under all five conjugate reductions. For odd $`p`$, $`n=\#X(\mathbb F_l)`$ has $`p`$-valuation one. Multiply the reductions by $`n/p`$, then compare by enumerating the multiples of the first nonzero entry. For $`p=2`$ take the nonsquare bits of $`x-999`$ on the five translates of $`Z`$. In either case the resulting column and the sum of its two neighboring cyclic shifts have rank two modulo $`p`$. In particular
```math
W^-=\mathbb Z Z+\mathbb Z\lambda Z .
```

The five translates of $`Q`$ span $`X(L)`$ modulo torsion at every **odd** prime. To see this, write $`D_1=(\lambda-2)Q`$, $`D_2=(\sigma^2+\sigma^{-2}-2)Q`$. Away from five, $`\theta`$ is invertible on $`W`$, even at two, and $`\theta Z=D_2,\ \theta\lambda Z=D_2-D_1`$. At five, $`N_G Q`$ is nonzero modulo five in $`X(L)`$. Indeed if $`R`$ were divisible by five there, uniqueness of the division point by absence of five-torsion would give divisibility over $`\mathbb Q`$. In characteristic five $`N_G=(\sigma-1)^4`$, so the five translates form a basis modulo five by rank. Thus $`X(L)`$ modulo torsion over $`\mathbb Z_5`$ is a free rank-one $`\mathbb Z_5[G]`$-module with generator $`Q`$. Reflection fixes $`Q`$ and inverts the labels. The plus trace-zero submodule there has basis $`D_1,D_2`$. This proves the integral identity
```math
W^+=\mathbb Z D_1+\mathbb Z D_2 .
```
At the other odd primes both signs split on $`W`$, and (2) supplies the base generator, since the anti-rank over $`K`$ is zero and the base rational lattice has index a power of two in the free lattice over $`K`$. This proves the odd-prime spanning assertion. Finally (2) and the plus basis give $`Q,D_1,D_2`$ as a free basis over $`F`$, hence also $`Q,C,R`$ by $`D_1=C-2Q,\ D_2=-R-3Q-C`$ modulo torsion.

## 4. A conductor-111 class sum

Let $`f=111`$, $`\Delta=-119 f^2`$, and $`\mathcal H_f`$ be the ring class field of $`K`$ of conductor $`f`$. The ring class number is
```math
10(3-1)(37+1)=760 .
```
Indeed 3 splits and 37 is inert in $`K`$. The quadratic character $`\chi`$ of $`K(\sqrt{-111})/K`$ on ideals prime to $`f`$ is $`\chi_{-111}`$ of their norms. It is trivial on principal generators congruent to a rational integer prime to $`f`$ modulo the conductor, so factors through the ring class group. It is ramified at both 3 and 37 by the local quadratic extensions, hence primitive of ring conductor $`111`$. In particular $`\mathcal H_f`$ contains $`L`$ and the field of the twisting isomorphism
```math
\iota:E\longrightarrow X,\qquad (x,y)\longmapsto
       \bigl(-111(x-9),(-111)^{3/2}y\bigr).
```

Use the orientation $`b_*=-12019\bmod 2N`$, $`N=19040`$. Index CM points by their source ideal classes. A primitive form $`[aN,b,d]`$ with $`b\equiv b_*\bmod 2N`$ gives the point
```math
\tau=\frac{-b+\sqrt{\Delta}}{2aN},\qquad
      I=(aN,(-b+\sqrt{\Delta})/2).
```
Write $`y_I`$ for its image by $`\phi`$ on $`E`$, with positive multiplier $`c_\phi`$. Write $`j(I)\in\mathbb Z/5`$ for the image in the maximal-order class group modulo its order-two subgroup, using $`[5,1,6]`$ of discriminant $`-119`$ as generator. The level ideal represented by $`[N,b_*,(b_*^2-\Delta)/(4N)]`$ has $`j=1`$ and $`\chi=1`$. The conjugate Fricke partner $`[dN,b,a]`$ has label $`1-j(I)`$ and the same $`\chi`$. For example, the product of the two source ideals has class the level ideal. With $`u=(-b+\sqrt\Delta)/2`$, the product is $`(aN,u)(dN,u)=(u)(N,u)`$ by $`u\bar u=adN`$ and primitivity. This verifies the orientation directly.

Take the particular sum
```math
Y=\iota\sum_{j(I)=3}\chi(I)y_I .
```
The label 3 is fixed by $`j\mapsto1-j`$. Since $`\chi`$ is nontrivial on the kernel of $`j`$, the cusp correction cancels on this label. The Fricke action on the newform is $`-1`$ and conjugation on the twist contributes another minus sign. Thus $`cY=Y`$. By CM reciprocity the sum before $`\iota`$ transforms under $`\operatorname{Gal}(\mathcal H_f/L)`$ by $`\chi`$, proving $`Y\in X(F)`$. Equivalently $`Y`$ is an actual trace of $`\iota y_I`$ to $`L`$ up to the sign $`\chi(I)`$ for a starting class of label 3.

### Reducing the 152 terms

The ramified classes over 7 and 17 generate a group of order four in the ring class group, with trivial $`\chi`$ and $`j`$. The script verifies these assertions by form reduction. They act by the corresponding Atkin–Lehner operators with eigenvalue $`+1`$ on the newform. The cusp shifts are rational two-torsion or zero. Thus the four images in one orbit sum to four times a representative, since the two translations each occur twice.

For short representatives the script permits a form $`[aN,b,d]`$ with a different orientation and applies $`W_m`$, $`m\in\{1,5,32,160\}`$. Choose
```math
b\equiv-b_*\bmod 2m,\qquad b\equiv b_*\bmod 2N/m .
```
The new source ideal corresponds to $`[aN/m,b,dm]`$. Indeed quotient by the subgroup of order $`m`$ replaces the lattice generated by $`aN,u`$ by the one generated by $`aN/m,u`$, reversing the level orientation precisely at the split primes in $`m`$. The sign on the differential is $`e_m=1`$ for $`1,5`$ and $`-1`$ for $`32,160`$, from $`a_5=a_7=a_{17}=-1`$ and the Fricke sign. The translation disappears after multiplication by four.

The certificate uses $`a\le400`$ and verifies 38 disjoint four-element orbits on the required label, which exhaust all 152 classes. To compute $`j,\chi`$, take an equivalent primitive form $`[A,B_0,C_0]`$ with $`A`$ prime to 111. Use $`\chi_{-111}(A)`$ and extend its ideal to the maximal order by taking $`[A,B_1,(B_1^2+119)/(4A)]`$ with $`111B_1\equiv B_0\bmod 2A`$. This follows by extending the two ideal generators at primes of $`A`$, and the other local factors are units. All orbit comparisons use reduced positive definite forms.

Let $`\mathcal F(z)=\sum_{n\ge1} a_n(E)e^{2\pi i nz}/n`$. In the sum
```math
S=\sum_{\rm representatives}
                       e_m\chi(I)\Im \mathcal F(\tau)
```
use the class $`I`$ **after** reorientation and the argument $`\tau`$ before it. Pairs with the same $`a,|b|`$ combine by oddness in the real part of $`\tau`$, leaving 21 evaluations. The real logarithm coordinate of $`Y`$ is congruent to $`4c_\phi S/\sqrt{111}`$ modulo the real period of $`X`$, with the embedding $`\sqrt{-111}=i\sqrt{111}`$.

### A lattice certificate for the exact point

The result is
```math
Y=-8 c_\phi(Q-3R)
                         \qquad\bmod\mathrm{torsion}.               \tag{3}
```
First, the height bound in [`marked-59-five.md`](marked-59-five.md) §4 still gives $`H_E(y_I)<10^{72}`$. The only change is the singular modulus estimate, now $`h(j)<4000`$ since $`\pi\sqrt{|\Delta|}+\log100<4000`$. Its contribution times $`d<2\cdot10^{29}`$ still leaves the stated bound. Thus $`H_X(Y)<152^2 10^{72}`$. The Gram determinant of $`Q,C,R`$ is $`H_X(R)\det(W^+)/25`$, where $`\det`$ is the Gram determinant. This follows from the orthogonal sum of the trace-zero basis and the rational generator, of index five by (2). By the disk bound of §3 on $`W^+`$ and $`5<H_X(R)<6`$ from the rational calculation, this determinant exceeds $`1/5`$. The Gram trace is below 230. Therefore each of the three integer coefficients of $`Y`$ in this basis has absolute value below $`10^{42}`$.

Let
```math
\omega=\pi/\bigl(\sqrt{111}\operatorname{agm}
                           (\sqrt{17},\sqrt{10})\bigr).
```
At the real embedding the abscissae of $`2Q,C,R`$ are all greater than 999, and their ordinate signs are $`-,-,+`$, respectively. Let $`u,v,w`$ denote the positive Carlson integrals
```math
R_F(x-999,x+111,x+888)
```
at the three abscissae. Hence the signed real logarithms are $`u,v,-w\bmod\omega`$, respectively. The interval certificate proves
```math
0.08<\omega<0.09,\qquad
     \left|S/\sqrt{111}+u+6w-5\omega\right|<10^{-184}.
```
It also verifies the nearest integers $`r_u,r_v,r_w`$ to $`10^{180}`$ times $`u/\omega,v/\omega,w/\omega`$. These integers are in the C++ program. The script checks that the lattice with columns of
```math
\begin{pmatrix}
          1&0&0&0\\0&1&0&0\\0&0&1&0\\
          r_u&r_v&r_w&10^{180}
         \end{pmatrix}
```
has no nonzero vector of sup norm at most $`10^{44}`$, using a unimodular basis change and the inverse row sums.

Indeed write $`Y=\alpha Q+\beta C+\gamma R`$ modulo torsion. Taking twice the logarithm kills the torsion, giving the congruence
```math
\alpha u+2\beta v-2\gamma w
                              \equiv 8 c_\phi S/\sqrt{111}\pmod\omega .
```
The interval comparison yields a lattice vector with first entries
$`\alpha+8c_\phi,\,2\beta,\,-2\gamma+48c_\phi`$.
Rounding each ratio with error below $`1/2`$ and taking the indicated period multiple bounds the last entry by $`4\cdot10^{42}`$. The vector must vanish, proving (3).

## 5. The odd-primary groups

For each odd $`p`$, write $`V=X[p]`$, $`S_p=\operatorname{Sel}_p(X/L)`$, and $`U=X(L)/p\subset S_p`$. The class $`u_1`$ of $`Y`$ generates $`U`$ freely over $`\mathbb F_p[G]`$. In fact by (2) and (3) the operator applied to $`Q`$ modulo torsion is $`-8c_\phi(1+3N_G)`$, and the second factor has inverse $`1-(3/16)N_G`$. Use the odd spanning statement in §3 and the rank five of $`X(L)`$. This proves in particular that there is **no relation** on the five conjugate classes, including at $`p=5`$.

We record the local descent details at the nontrivial conductor. For a simultaneous Chebotarev prime $`q`$ as in [`marked-59-five-relative.md`](marked-59-five-relative.md) §3 for $`X/L`$, avoid $`p N\cdot111`$, take Frobenius $`c`$ on $`L`$ and on $`V`$ at a chosen place and use the compatible conductor-$`fq`$ Heegner point on $`E`$ above a starting point of label 3. The prime is inert in $`K`$ and splits over $`K`$ in $`\mathcal H_f`$ since it is principal with rational generator. The relative group $`\operatorname{Gal}(\mathcal H_{fq}/\mathcal H_f)`$ is cyclic of order $`q+1`$, entirely inertia at $`q`$. Apply the first derivative of [`marked-59-five.md`](marked-59-five.md) §1 to the point **after** applying $`\iota`$, multiplying by the sign for the initial class as at the end of §4's first paragraph defining $`Y`$. Its trace relation uses $`a_q(E)=\chi_{-111}(q)a_q(X)\equiv0\bmod p`$. The reduced point upstairs is $`\chi_{-111}(q)\varphi_q^X`$ applied to the point downstairs, since the twist isomorphism is defined over $`\mathcal H_f`$. Here $`\varphi_q^X`$ is arithmetic Frobenius on $`X`$.

Descend the derivative to $`\mathcal H_f`$, then corestrict to $`L`$ to obtain $`u_q`$. The residual image argument over $`K`$ gives zero invariants over any ring class extension. The local point conditions away from $`q`$ follow by unramified descent from the top field and then corestriction. Over $`\mathcal H_f`$ the curve $`X`$ is isomorphic to $`E`$, so at the twisting primes 3 and 37 it has good reduction there. At the bad primes of $`E`$ the extension over $`K`$ is unramified and the geometric component orders are powers of two. The local calculation of [`marked-59-genus.md`](marked-59-genus.md) §4 then gives at each place above $`q`$
```math
\partial_q u_q
             = -q\,\chi_{-111}(q)(\varphi_q^X)^{-1}
                           u_1(\mathrm{Fr}_{q^2}).                  \tag{4}
```
All conjugates have the same comparison on transport over $`K`$. This uses the actual sum over the places of $`\mathcal H_f`$, with no division by its relative degree.

Use the argument of [`marked-59-five-relative.md`](marked-59-five-relative.md) §3, now with $`cu_1=u_1`$. For $`s\in S_p^-`$ pair $`s`$ with $`u_q`$. The simultaneous choice of $`q`$ realizes any $`c`$-equivariant evaluation $`h:S_p\to V`$ at the chosen place. The hypotheses on the residual group hold also after the quadratic twist, by [`marked-59-descent.md`](marked-59-descent.md) §2 and the same restriction to the dihedral field as before. Transport to one place and discard the common nonzero scalar in (4). The five-place identity is
```math
\sum_{g\in G}\det\bigl(h(gs),h(g^{-1}u_1)\bigr)=0 .
```
The tensor $`\sum_g gs\otimes g^{-1}u_1`$ has sign minus. Its alternating projection is detected by the independently variable plus and minus linear forms in $`h`$, proving symmetry. Projection of its first slot to $`S_p/U`$ gives zero. Since the second factors are independent, $`s\in U`$.

Consequently $`c`$ acts as the identity on $`S_p/U`$. This forces $`\sigma=\sigma^{-1}`$ there, so $`G`$ acts trivially too. Restriction gives
```math
S_p^G=\operatorname{Sel}_p(X/K)=X(K)/p=U^G
```
under the natural identifications. Indeed $`L/K`$ is unramified and the geometric component orders over $`K`$ are powers of two, so the local conditions descend. The equality over $`K`$ uses the rational odd-primary results for $`X,J`$. Finally $`H^1(G,U)=0`$ by the regular module description, including in characteristic five. Invariants therefore surject to $`S_p/U`$, forcing this quotient to vanish. Taking the two signs over $`F`$ proves the remaining arithmetic assertions of (1).

## 6. The two leading terms

For each nontrivial character $`\eta`$ of $`G`$, inflate it to the ring class group of conductor $`111`$. Then $`\chi\eta`$ has exactly this conductor since $`\eta`$ is unramified. Its value at each ramified level prime is 1 since the maximal-order prime class has order dividing two and $`\chi_{-111}(7)=\chi_{-111}(17)=1`$. These values differ from $`a_7(E)=a_{17}(E)=-1`$. Thus the Heegner conditions of Cai–Shu–Tian, Theorem 1.1 and Theorem 1.5, Special case 2, https://arxiv.org/pdf/1408.1733v2 , hold with unit factor one, conductor prime to $`N`$, common-prime multiplier $`1/4`$ and all finite factors as in [`marked-59-five-relative.md`](marked-59-five-relative.md) §5. In particular no primes of $`N`$ are inert and the only prime occurring to exponent greater than one is split.

With the absolute pairing set
```math
Q_\eta=\sum_{j=0}^4\eta(\sigma)^{-j}\sigma^jQ,\qquad
   H_\eta=\langle Q_\eta,Q_{\eta^{-1}}\rangle,\qquad
   \mathcal D=\prod_{\{\eta,\eta^{-1}\}} H_\eta .
```
The two factors are positive by the cyclotomic rank. On applying $`\iota`$, the character sum of the Gross–Zagier theorem is the $`\eta`$-sum of the five translates of $`Y`$, up to a character scalar and inversion. This follows by grouping the 760 terms according to $`j`$ and using the twisting action of $`\chi`$ on $`\iota`$. In (3) the rational term disappears, leaving scale $`-8c_\phi`$. Since the twist isomorphism preserves absolute height, with $`\mathcal A_X=\mathcal A_E/111`$ the derivative for one pair is
```math
\begin{aligned}
  L'(X/K,\eta,1)&=L'(E/K,\chi\eta,1)\\
     &=\frac14\frac{2\mathcal A_E}{111 c_\phi^2\sqrt{119}}\,
                               64c_\phi^2 H_\eta
       =\frac{32\mathcal A_X}{\sqrt{119}}H_\eta .
 \end{aligned}
```
Here $`\mathcal A_B=\int_{B(\mathbb C)}|\omega_B\wedge\overline{\omega_B}|`$ and the height over $`K`$ in the explicit formula is twice the absolute pairing, with the conventions of [`marked-59-five-relative.md`](marked-59-five-relative.md). The derivative is nonzero and the sign is negative. Artin formalism gives these same two extra factors for $`J/F`$, since twisting the inductions by the sign of $`K`$ preserves them. Thus the orders over $`F`$ both increase by two and
```math
C_{B,F}/C_B=1024\mathcal A_X^2\mathcal D/119
                              \qquad(B=X,J).
```

For $`J`$ the free basis is $`Z,\lambda Z`$ from §3 under the twist isomorphism, since the trace of any point goes to rational torsion and can be removed exactly. For $`X`$ take $`R,D_1,D_2`$ with total index five. The Gram operator on the formal coefficient vectors of translates of $`Q`$ has eigenvalue $`H_\eta`$ on the nontrivial character lines for the relative pairing $`5\langle\ ,\ \rangle`$, as in [`marked-59-five-relative.md`](marked-59-five-relative.md) §4. The two anti-columns have Euclidean Gram determinant 4, the two plus trace-zero columns have determinant 20, and each gets one eigenvalue per inverse pair. The base line is orthogonal with relative height $`5H_X(R)`$. Hence
```math
R_{J,F}=4\mathcal D,\qquad
           R_{X,F}=\frac{5\cdot20}{25}R_X\mathcal D=4R_X\mathcal D .
```
The period calculation is the same as in (10) of that note, with finite corrections for the twist by $`-119`$ over the two quadratic completions at each of 7 and 17, so $`\Omega_{B,F}=\Omega_B\mathcal A_X^2/119`$ for both curves. The primes 3 and 37 are unramified in $`F`$ and yield no differential correction. Combining the formulas gives
```math
M_{B,F}=256 M_B .
```

At 2 and 5 the component numbers are unchanged, and the extension at 7 and 17 multiplies the total component product by 16 just as before. At 3 the place is inert and at 37 the residue degrees are $`1,2,2`$. Both curves have $`I_0^*`$ at these last two primes with all four components rational in the component group. Thus there is an additional factor $`4^2=16`$ from 37. The component products are multiplied by $`256`$ in total. This proves (1).

## 7. Replay and precision

Run in Bash in the [checks directory](../checks/) with Python 3 and cypari2, PARI, a C++20 compiler, GMP and FLINT.

```bash
set -euo pipefail
work=$(mktemp -d)
python3 -B marked-59-five-genus.py
g++ -std=c++20 -O3 marked-59-five-genus.cc -o "$work/marked-59-five-genus" -lflint -lgmpxx -lgmp
python3 -B marked-59-five-genus.py --stream | "$work/marked-59-five-genus"
```

The first command checks the finite arithmetic, class labels, saturation and logarithm separation. The last uses the exact polynomials for the two nonrational points, PARI's first 530580 elliptic Fourier coefficients and the signed CM labels. The polynomial evaluations at the real root use 900 bisections followed by interval arithmetic. The script supplies the ordinates as well as the abscissae to verify the signs.

For a CM term with coefficient $`a\le239`$ in the form, the Fourier decay is $`\pi\sqrt{119}\,111/(aN)>0.199/a`$. Both the actual exponential and its componentwise approximation with unit $`\delta=2^{-672}`$ have modulus at most $`1-1/1300`$. The interval check before rounding gives complex error at most $`2\delta`$. With $`2220a`$ terms the tail per evaluation is at most $`2600 e^{-0.199\cdot2220}`$. In reverse Horner summation the exact partial values have size at most 2600 since $`|a_n/n|\le2`$. Rounding the real coefficient and both components of the product, and using the exponential approximation on the exact input, costs at most $`5300\delta`$ at each step. The propagated error is at most $`1300\cdot5300\delta`$ per evaluation. Allowing total absolute multiplicity 38, both errors together are below $`2^{-615}`$, the radius added before the last interval comparison.

The arithmetic and interval certificates verify the indicated inputs, with the standard mathematical results and the descent and character-sum arguments left for independent proof checking.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).

The companion calculation is in [`marked-59-five-genus.cc`](../checks/marked-59-five-genus.cc).
