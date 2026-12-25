# Identifying an explicit point with the CM orbit in degree 64

Use the tower, rank and Gross–Zagier inputs in [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md) for
```math
E:y^2+y=x^3+x^2-2x,\qquad A=E^{(-1)},\qquad N=389,\quad K=\mathbb Q(i).
```
The field $`B_7`$ below has degree $`64`$ over $`\mathbb Q`$. Both curves have rank $`33`$ over it under these inputs. Write $`Y_a`$ for the CM points, $`\sigma`$ for the compatible rotation specified by the level ideal in the tower note, $`d=\sigma^{-1}c`$ for the odd reflection with $`c`$ complex conjugation, and $`\epsilon=\sigma^{32}`$. Put
```math
Y^-=\tfrac12(1-\epsilon)Y_7,\quad C=\sigma^{16}Y^-,
 \quad T=\sigma+\sigma^{-1},\quad \mathcal O=\mathbb Z[T]
```
on the primitive rational space. As usual $`S_j(T)=\sigma^j+\sigma^{-j}`$, so $`S_0=2,\ S_1=X,\ S_{j+1}=XS_j-S_{j-1}`$. Let
```math
L=\ker(1+\epsilon:E(B_7)\to E(B_6)),\qquad
 \Lambda=\tfrac12(1-\epsilon)E(B_7),\qquad V=\mathcal O C .
```
We give coordinates of a point $`P\in L`$, and prove, after choosing an embedding of the field,
```math
\boxed{\quad P=\pm S_8(T)C,\qquad
          [L:\mathcal O P]=8J_7,\qquad J_7=[\Lambda:V].\quad}         \tag{1}
```
One complex comparison suffices. The proof uses a height upper bound to exclude every nonzero difference of the two abscissas. The sign in (1) has no effect on the lattice.

By [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md) and [`dyadic-reflection.md`](dyadic-reflection.md) this leaves
```math
\Delta_A(B_7)=J_7^2,\qquad
           \#\mathrm{Ш}(A/B_7)=s_7^2,\qquad s_7\mid J_7.
```
Here $`\Delta`$ denotes the leading coefficient times the squared torsion order divided by the BSD period, full regulator and component factors. It remains to compare $`J_7`$ and $`s_7`$. In particular, proving that the explicit lattice has index eight would suffice. The rational leading coefficient of $`E`$ is a separate issue.

## 1. The next quadratic extension

Retain $`t^8=-2,\ w^2=t^7-t^5+t,\ v^2=w(1+2t^2+t^7)`$, $`B_5=\mathbb Q(t,w)`$, $`B_6=B_5(v)`$, $`H_a=B_a(i)`$ of [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md). For a tuple of length sixteen use the ordered monomials
```math
t^j,\ wt^j\qquad (0\le j<8,\ \text{all eight in each block}).
```
Define
```math
\begin{aligned}
 u_7={}&[1,0,-1,1,0,1,-1,2,\ 0,-2,2,-2,2,-2,2,-1],\\
 \gamma={}&v u_7,\qquad b^2=\gamma,\qquad B=B_6(b).
\end{aligned}
```
Use the rotation $`\rho`$ and the involution fixing $`B_6`$ from that note, writing $`d_0`$ for the involution and $`\rho v=\delta_6 v`$. We lift by $`d_0b=b,\ \rho b=\delta_7 b`$, where
```math
\begin{aligned}
 2\delta_7={}&[16,-15,12,-8,3,1,-5,7,\ 27,-20,10,-1,-7,13,-16,16]\\
              &+i[8,1,-8,12,-15,14,-11,8,\ -11,22,-28,29,-26,19,-11,2].
\end{aligned}
```
Direct multiplication in $`H_5`$ in [`dyadic-rank-thirty-three.py`](../checks/dyadic-rank-thirty-three.py) gives
```math
\begin{gathered}
 N_{B_5/\mathbb Q}(u_7)=1,\qquad
 \delta_7^2u_7=\delta_6\,\rho u_7,\qquad
 \prod_{j=0}^{15}\rho^j\delta_7=i,\qquad
 d_0(\delta_7)(d_0\rho)(d_0(\delta_7))=1 .
 \end{gathered}
```
In particular $`\delta_7^2=\rho\gamma/\gamma`$, and the product of 32 successive multipliers is $`-1`$. If a square root lay in $`H_6`$, the successive ratios of its translates would give product $`1`$, even after changing the sign of $`\delta_7`$. Thus the lifted $`\rho`$ has order 64 and $`(d_0\rho)^2=1`$. The field is dihedral over the rationals. It is unramified at every odd prime since $`\gamma`$ is integral of absolute norm two in $`B_6`$. As in the preceding layer, over $`K`$ the odd rational principal ideals have trivial Artin symbol, by inversion at split primes and the order of reflections at inert primes. The cyclic ring class groups at two therefore identify $`B(i)=H_7`$, and $`\rho`$ is an odd power of $`\sigma`$. In particular $`\rho^{32}=\epsilon`$. The trace orders for the two rotations coincide since each trace is an integral polynomial in the other.

## 2. An integral point of the relative lattice

Use 32-tuples by appending the first sixteen monomials multiplied by $`v`$. Write $`2y+1=bz`$. The coordinates of $`P`$ in the $`(x,z)`$ model are $`x=u/q,\ z=e/q^2`$, where
```math
\begin{aligned}
 u={}&[-86,99,69,181,38,42,85,18,\ 82,53,134,-70,24,-45,10,-26,\\
     &\quad -120,9,-92,-185,92,-65,-60,103,\ 9,-24,109,65,-38,99,55,-90],\\
 q={}&[-156,108,-10,36,-22,-46,2,4,\ 12,-150,-18,-146,-38,40,40,62,\\
     &\quad -8,60,-74,84,266,-134,-36,114,\ -40,-166,-92,-72,-50,10,44,34],\\
 e={}&[-1360012,1627536,-1362852,1072620,-541620,245588,303544,-517880,\\
     &\quad -3038340,2436208,-1505896,790616,131764,-953772,1280718,-1538808,\\
     &\quad -139224,126768,-146556,-167764,248212,-197592,127720,6864,\\
     &\quad -21516,-152188,351620,-212404,348192,-224578,145148,-157826].
\end{aligned}
```
The companion checks $`\gamma z^2=4x^3+4x^2-8x+1`$ exactly, so $`\epsilon P=-P`$. The dyadic valuation on $`B_6`$ with $`\operatorname{ord}(2)=32`$ assigns $`4,2,1`$ to $`t,w,v`$ respectively. The valuations of the 32 monomials are distinct modulo 32. Thus $`\operatorname{ord}(x)=-35`$, giving formal depth 35 in $`B`$.

Writing $`T_0=\rho+\rho^{-1}`$, the sixteen points $`P,S_1(T_0)P,\ldots,S_{15}(T_0)P`$ give an integral basis of $`\mathcal O P`$. Indeed $`S_{16}(T_0)=0`$ on the primitive space and this polynomial is Eisenstein at two, by the recursion $`S_{2j}=S_j^2-2`$. The point is nonzero in the rational space by torsion-freeness. The same conjugate chord formula as in [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md) §2 computes the translates in the basis. The program verifies every inverse and resulting curve equation.

## 3. The analytic point

On the primitive part $`\sigma^{32}=-1`$. The distribution at two and the fact that $`\sigma^{16}`$ fixes $`Y_5`$ give
```math
\begin{aligned}
 Q=S_8(T)C&=(\sigma^8-\sigma^{-8})Y^-\\
           &=(\sigma^8-\sigma^{-8})(Y_7+Y_6),
       \qquad 2Y^-=2Y_7+2Y_6+Y_5.
\end{aligned}
```
In particular the expression involves no choice of a half in the complex uniformization. It is an actual point fixed by $`d`$ since $`dY_a=-Y_a`$, and $`\epsilon Q=-Q`$. Denoting by $`H`$ the full canonical logarithmic abscissa height, $`S_8`$ is self-adjoint and $`S_8^2=2`$ here. Hence by [`dyadic-seventh.md`](dyadic-seventh.md) §§1, 5
```math
H(Q)=2H(C)=2A_0/\mathcal A_E<2\cdot29.74/9.73<7.            \tag{2}
```
The height is positive by the primitive projection calculation.

Let $`F(z)=\sum_{n\ge1}a_n e^{2\pi i n z}/n`$, using the newform coefficients. By the optimal map and unit Manin multiplier in [`dyadic-tower.md`](dyadic-tower.md), this is the elliptic logarithm of the modular image up to a single sign. For $`f=2^a`$ and $`j=8,9`$, take $`u_j\equiv115\bmod389,\ u_j^2\equiv-1\bmod389^j`$. The lattice of $`z_{f,j}=f(u_j+i)/389^j`$ is $`\overline{\mathfrak n}_a^{-j}`$ in the notation of the tower note. This follows from the valuations at the two primes over $`389`$ and the unit denominator elsewhere. The level subgroup generated by $`1/389`$ still has direction $`\mathfrak n_a`$. Relative to $`j=1`$ the change is by the class of $`\mathfrak n_a^{j-1}`$, so the point is $`\sigma^{1-j}Y_a`$. In particular $`\sigma^8Y_a=-c\,\sigma^{-7}Y_a`$.

The matrices and Hensel lifts in the Python check give the following arguments modulo translation by integers. They use either an element of $`\Gamma_0(389)`$ or its Fricke translate. For the latter the sign is $`-1`$, with zero cusp correction.

| $`f`$ | $`j`$ | Reduced argument | Sign |
| ---: | ---: | --- | ---: |
| 64 | 8 | $`(105+16i)/1556`$ | $`-1`$ |
| 64 | 9 | $`(673+16i)/1556`$ | $`1`$ |
| 128 | 8 | $`(10441+128i)/11281`$ | $`1`$ |
| 128 | 9 | $`(673+16i)/3112`$ | $`1`$ |

More precisely the matrix $`(a,b';c',d')`$ in the check has determinant one and gives $`(az+b')/(h(c'z+d'))`$, with $`h=1,\ 389`$ respectively and $`389\mid c',\ 389\mid a`$ in the respective cases. The logarithm of $`Q`$ is the sum of the four reduced values of $`F`$ with signs $`+,-,-,-`$, conjugating the first and third. Equality of logarithms is taken modulo the period lattice and up to the single overall sign.

## 4. The comparison is exact

The FLINT interval calculation in [`dyadic-rank-thirty-three.cc`](../checks/dyadic-rank-thirty-three.cc) uses every coefficient up to $`32768`$, with direct prime counts at the odd primes, $`a_2=-2`$, and the Hecke recursion. These include $`a_{389}=1`$, with no second-order term at that prime. The bound $`|a_n|\le2n`$ follows from Hasse and the divisor bound. All four imaginary parts are at least $`2/389`$, and $`4\pi/389>1/31`$, so $`|e^{2\pi i z}|<31/32`$. The error in each logarithm is below
```math
64(31/32)^{32768}<2^{-1400}.
```
The companion includes this error in both coordinates.

For the elliptic logarithm $`z`$ obtained this way shift $`x`$ by $`1/3`$ to the Weierstrass coordinate of $`\wp`$. Write $`e_1>e_2>e_3`$ for the roots of $`X^3-7X/3+107/108`$. Using the period for $`dx/(2y+1)`$ and the standard real-root Weierstrass uniformization, put
```math
\begin{aligned}
 l&=\pi/\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_1-e_2}),\\
 r&=\pi/\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_2-e_3}),\\
 x(Q)&=l^{-2}\wp_{\mathbb Z+(ir/l)\mathbb Z}(z/l)-1/3 .
\end{aligned}
```
This uses the two complete elliptic integrals of complementary moduli. The program takes the three real roots in trigonometric form, with angles $`(\arccos(-107/(56\sqrt7))+2k\pi)/3`$ and scale $`2\sqrt7/3`$. The $`\wp`$ function is even, so the Manin sign is immaterial.

The program compares all 32 embeddings of $`B_6`$. At $`t=2^{1/8}\exp(3\pi i/8)`$ with the principal square roots for $`w,v`$, the resulting enclosure satisfies
```math
|x(Q)-x(P)|<2^{-1100}.                     \tag{3}
```
Either extension of this embedding to $`B`$ can be used. Both abscissas lie in $`H_6`$, since the rotation $`\epsilon`$ acts by negation on both points. For the absolute logarithmic Weil height $`h`$, the duplication estimates in [`dyadic-saturation.md`](dyadic-saturation.md) apply over these fields because 389 is unramified and the reduction has type $`I_1`$. Therefore $`h(x(Q))\le H(Q)+1<8`$.

For $`P`$, both $`u,q`$ are integral with coefficient sizes at most 266. At every embedding we have $`|t^j|<2`$ for $`0\le j<8`$, $`|w|<3,\ |v|<5`$, by the field equations. Consequently
```math
h(x(P))\le\log(32\cdot266\cdot2\cdot3\cdot5)<18\log2 .
```
If $`\xi=x(Q)-x(P)\ne0`$, then $`h(1/\xi)=h(\xi)<8+19\log2`$. As $`H_6`$ has degree 64 and no real embeddings, the contribution from (3) and its conjugate alone exceeds $`1100\log2/32`$, which is larger. This proves $`P=\pm Q`$.

## 5. The index

The involutions $`d,d_0`$ now fix the same point. If their product were nontrivial, it would generate a subgroup of the cyclic rotation group containing $`\epsilon`$. This would force $`P=-P`$, contrary to torsion-freeness. Thus the displayed field $`B`$ in this embedding is $`B_7`$. We have $`\mathcal O P=S_8(T)V`$. Since $`S_8^2=2`$ on the sixteen-dimensional space, its absolute determinant is $`2^8`$. Using $`[\Lambda:L]=32`$ from [`dyadic-minimum.md`](dyadic-minimum.md) proves (1). The formal depth also agrees with $`23+4\cdot3=35`$.

The remaining odd divisibility tests can therefore use only the displayed coordinates and their translates. By [`dyadic-seventh.md`](dyadic-seventh.md) and [`dyadic-packing.md`](dyadic-packing.md), each possible prime divisor of $`J_7`$ is in one of two ranges.

| Residue classes modulo 64 | Upper bound, exclusive |
| --- | ---: |
| $`31,33`$ | $`42\,882`$ |
| $`1,63`$ | $`7\,943\,000\,000`$ |

These are upper bounds for candidate primes. The [later packing estimate](dyadic-ternary.md) lowers the second bound. The [complete local calculation](dyadic-sieve-replay.md) excludes the remaining primes.
