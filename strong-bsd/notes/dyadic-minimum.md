# A uniform minimum for the new point lattices at 389

Use the CM tower of [`dyadic-tower.md`](dyadic-tower.md) and the odd reflection of [`dyadic-reflection.md`](dyadic-reflection.md). Thus $`E:y^2+y=x^3+x^2-2x`$, $`H_a/\mathbb Q(i)`$ is the ring class field of conductor $`2^a`$, the rotation $`\sigma`$ has order $`D=2^{a-1}`$, and $`B_a`$ is the fixed field of $`\sigma^{-1}c`$ for complex conjugation $`c`$. For $`a\ge3`$ put
```math
m=D/4,\quad \epsilon=\sigma^{D/2},\quad
 L=\ker(1+\epsilon:E(B_a)\to E(B_{a-1})),\qquad
 \Lambda=\tfrac12(1-\epsilon)E(B_a).
```
Use the absolute pairing with $`H(P)=B_{\rm abs}(P,P)`$ equal to the canonical limit of the full logarithmic $`x`$-height. Write $`d=\lceil \lfloor 2^{a-2}/3\rfloor/2\rceil`$. Then
```math
\boxed{\quad [\Lambda:L]=2^d,\qquad
 H(P)>\frac{2(4d+3)}{D}\log2+\frac1{12}\log(8/5)>\frac12
                 \qquad (0\ne P\in L).\quad}                         \tag{1}
```
The uniform $`1/2`$ bound already follows from ramification and the duplication forms. The sharper bound uses the integral CM lattice. The first four levels give the following lower bounds rounded down.

| $`a`$ | $`D`$ | $`d`$ | dyadic depth divided by $`D`$, at least | $`H(P)`$ exceeds |
|---:|---:|---:|---:|---:|
| 3 | 4 | 0 | $`3/4`$ | 1.07 |
| 4 | 8 | 1 | $`7/8`$ | 1.25 |
| 5 | 16 | 1 | $`7/16`$ | 0.64 |
| 6 | 32 | 3 | $`15/32`$ | 0.68 |

## 1. The dyadic depth

Complete all fields at the unique dyadic place. Write $`v_B,v_H`$ for integer valuations on $`B_a,H_a`$, so $`v_B(2)=D`$, $`v_H(2)=2D`$. From (7) of [`dyadic-reflection.md`](dyadic-reflection.md) and $`B_2=\mathbb Q(\sqrt{-2})`$ one obtains
```math
v_2({\rm disc}(B_a))=aD-1.
```
Indeed the increment is $`(2a+2)D/4`$. Hence the totally ramified quadratic extension $`B_a/B_{a-1}`$ has different exponent $`D+1`$, so $`\epsilon`$ has lower ramification break $`D`$ there.

For $`0\ne P\in L`$, reduction is killed by two, since the residue action of $`\epsilon`$ is trivial. The group $`E(\mathbb F_2)`$ has order five, so $`P`$ is formal. Put $`z=-x(P)/y(P)`$ and $`h=v_B(z)>0`$. The break gives
```math
v_B(\epsilon z-z)\ge h+D .
```
This follows by expanding in powers of a uniformizer with residue digits 0 and 1. The valuation of a difference of formal parameters equals the valuation of their formal group difference, by the unit linear term on the diagonal. Thus the left side equals $`v_B([2]z)`$. The special fiber is supersingular, so the series for multiplication by two is $`2z+2b_2z^2+2b_3z^3+u z^4+\cdots`$ with $`b_j\in\mathbb Z_2`$ and $`u`$ a unit. If $`h<D/3`$, the valuation would be $`4h<h+D`$. Consequently
```math
h>D/3,\qquad v_B(x(P))=-2h .                     \tag{2}
```
Equality at $`D/3`$ is impossible since $`D`$ is a power of two.

On this open range the formal logarithm preserves valuation. For example, use the limit of $`2^{-j}[2^j]z`$, since each doubling raises valuation by exactly $`D`$ and the nonlinear terms have strictly greater valuation than the linear term. The logarithm $`w`$ is anti-invariant under $`\epsilon`$, so $`h=v_B(w)`$ is odd. Indeed if it were even we could divide by an element of $`B_{a-1}`$ to make $`w`$ a unit. The quadratic order on this anti-invariant unit would have discriminant of valuation $`v_{B_{a-1}}(4)=D`$, contradicting the different exponent $`D+1`$.

## 2. The archimedean estimate

Use the duplication forms
```math
F(u,v)=u^4+4u^2v^2-2uv^3+3v^4,\qquad
 G(u,v)=4u^3v+4u^2v^2-8uv^3+v^4 .
```
At each finite place they have no common cancellation on locally primitive coordinates of points, since the curve has good reduction except for type $`I_1`$ at 389 and the field is unramified there. Explicitly at odd primes one uses
```math
F(t,1)=(G'(t,1)/4)^2-(2t+1)G(t,1)
```
with derivative in the first variable. A common zero requires reduction to a singular point, impossible here. At two use $`G(u,v)\equiv v^4\bmod2`$, and $`F(1,0)=1`$.

For complex $`z=x+iy`$ one has
```math
\max(|F(z,1)|,|G(z,1)|)>2.                    \tag{3}
```
In fact
```math
\begin{split}
 |G(z,1)|^2&=G(x,1)^2+C(x)y^2+(48x^2+32x+80)y^4+16y^6,\\
 C(x)&=48(x^2+2x/3-1/2)^2+(176/3)x^2-56x+44>24.
 \end{split}
```
If $`|G(z,1)|\le2`$, then $`y^2<1/6`$. Hence
```math
\Re F(z,1)=x^4+(4-6y^2)x^2-2x+3-4y^2+y^4
                       > x^4+3x^2-2x+7/3\ge2 .
```
For further doublings use
```math
\max(|F(u,v)|,|G(u,v)|)\ge \max(|u|,|v|)^4/5,               \tag{4}
```
by the two polynomial identities in §4 of [`dyadic-quartic.md`](dyadic-quartic.md). These are simply identities of quartics over $`\mathbb C`$, independent of any arithmetic application there.

Start iterating the homogeneous forms with $`(x(P),1)`$. At the finite places we retain at least the dyadic contribution $`2h\log(2)/D`$ to the normalized height. At each archimedean place use (3) on the first doubling, then (4) on all remaining ones. The absolute local degrees at infinity have total weight one. Thus
```math
H(P)>\frac{2h}{D}\log2+\frac14\log2-\frac1{12}\log5.         \tag{5}
```
Using just (2) gives $`H(P)>\log(2^{11}/5)/12>1/2`$, the last inequality following for instance from $`e<2.72`$.

## 3. The projected lattice at two

In the rest of the proof put $`T=\sigma+\sigma^{-1}`$, reserving $`\sigma-1`$ for the difference operator of [`dyadic-tower.md`](dyadic-tower.md). Both $`L`$ and $`\Lambda`$ are stable under $`T`$. Write $`Y^-=(1-\epsilon)Y_a/2`$, $`R=\sigma^mY^-`$. The plus columns of (5) in [`dyadic-reflection.md`](dyadic-reflection.md) give a $`\mathbb Z_2`$-basis of $`\Lambda\otimes\mathbb Z_2`$. Equivalently this basis is
```math
R,TR,\ldots,T^{m-1}R.                 \tag{6}
```
Indeed $`(\sigma^{m-j}+\sigma^{j-m})R=(\sigma^j-\sigma^{-j})Y^-`$ for $`1\le j<m`$, using $`\epsilon=-1`$ on $`Y^-`$. The polynomials $`S_i(T)=\sigma^i+\sigma^{-i}`$ are monic of degree $`i`$ for $`i\ge1`$, by the recursion $`S_0=2,\ S_1=X,\ S_{i+1}=XS_i-S_{i-1}`$.

We have $`2\Lambda\subseteq L\subseteq\Lambda`$. The map
```math
\Lambda/L\longrightarrow E(H_a)/2E(H_a),\qquad
                                  Q\longmapsto 2Q\bmod2
```
is injective since $`E(H_a)`$ has no torsion and the two signs are imposed on $`Q`$ itself. The norm relation gives $`2Y^-=2Y_a+2Y_{a-1}+Y_{a-2}`$. Thus (6) shows that the image is the span of $`T^jY_{a-2}\bmod 2`$, $`0\le j<m`$, since $`\sigma^m`$ fixes $`H_{a-2}`$.

The length under $`\sigma-1\bmod 2`$ of $`Y_b`$ is $`\lfloor2^b/3\rfloor`$ for $`b\ge1`$. For clarity, the first three lengths are $`0,1,2`$ by [`dyadic-tower.md`](dyadic-tower.md) §§1, 4. For $`b\ge4`$, applying $`(\sigma-1)^{2^{b-2}}`$ gives $`Y_{b-2}\bmod2`$ by the norm relation. The latter is nonzero and the lower point groups are saturated. This proves the length formula by induction. Modulo two we have $`T=\sigma^{-1}(\sigma-1)^2`$. Therefore the span above has dimension $`d`$, giving the asserted index.

For $`a\ge4`$, the polynomial $`S_m`$ is Eisenstein at two by $`S_{2i}=S_i^2-2`$, and $`S_m(T)=0`$ on the relative minus part. Thus $`\mathbb Z_2[T]`$ there is a discrete valuation ring with uniformizer $`T`$ and ramification degree $`m`$. By (6) the completed $`\Lambda`$ is free of rank one over it, so in the completed lattices
```math
L=T^d\Lambda,\qquad 2\Lambda=T^{m-d}L .     \tag{7}
```
At $`a=3`$, $`T=0`$ on this part and $`L=\Lambda`$.

## 4. The depth of the integral generator and its translates

The first lower break of $`H_a/\mathbb Q_2(i)`$ is three, since the first quadratic quotient $`H_2/\mathbb Q_2(i)`$ has conductor exponent four, and the first upper and lower breaks agree. The lower break of $`\epsilon`$ in $`H_a`$ is $`2D-1`$. Indeed a character of order $`2^j`$, $`1\le j\le a-1`$, has conductor exponent $`2j+2`$ over $`\mathbb Q_2(i)`$ by the unit calculation of [`dyadic-tower.md`](dyadic-tower.md). The local conductor-discriminant formula gives
```math
v_2({\rm disc}(H_a))=2D+\sum_{j=1}^{a-1}2^{j-1}(2j+2)=2aD .
```
Subtracting twice the preceding exponent gives $`2D`$ for the different of $`H_a/H_{a-1}`$.

By the integral derivative (6) of [`dyadic-tower.md`](dyadic-tower.md), $`Y_a=(\sigma-1)X_a`$ for a point of $`E(H_a)`$. Hence
```math
2R=\sigma^m(1-\epsilon)(\sigma-1)X_a .
```
Multiply by five so that $`5X_a`$ is formal. The valuation of the first difference in $`H_a`$ is at least $`1+3=4`$. The second difference then has valuation at least $`4+2D-1`$. Valuations of differences are computed on formal parameters as in §1. Since $`2R\in L`$, multiplication by five preserves its depth, and $`v_H=2v_B`$ on $`B_a`$. The depth in $`B_a`$ is at least $`D+2`$, hence at least $`D+3`$ by oddness. This also holds for the formal logarithm.

For $`a\ge4`$, if $`w\in B_a`$ is a nonzero anti-invariant logarithm, then
```math
v_B(Tw)=v_B(w)+4 .                    \tag{8}
```
To prove this, the valuation $`v_H(w)`$ is even. In $`H_a`$ a difference $`\sigma-1`$ on any integral element raises the valuation by at least three and by at least four if the starting valuation is even. For the latter, expand in uniformizer powers. On the even leading exponent the first binomial term has an even coefficient, and subsequent exponents give at least one further power. Two differences thus raise the valuation by at least eight. Either the first gain is four and leaves an even valuation, or it is at least five. Now $`T=2+\sigma^{-1}(\sigma-1)^2`$, proving a gain of at least four in $`B_a`$. The same holds for all iterates since $`T`$ commutes with the reflection and with $`\epsilon`$. Finally $`S_m(T)=0`$ gives $`T^m=2U(T)`$ with $`U(0)`$ odd, so $`U(T)`$ preserves the starting valuation. The total gain in $`m`$ steps is exactly $`D=4m`$, proving (8).

By (6), every logarithm from $`2\Lambda`$ has depth at least $`D+3`$, also after completion by continuity. Hence (7) and (8) give $`h\ge D+3-4(m-d)=4d+3`$ in $`L`$. At $`a=3`$ use $`L=\Lambda`$ and the gain $`D`$ of multiplication by two directly. Substitution in (5) proves (1), since $`4d+3>D/3`$.

In fact if $`a\ge4`$ and $`P_0`$ generates the completed $`L`$ over $`\mathbb Z_2[T]`$, then its logarithm is nonzero since $`L`$ has nonzero global points. For each $`0\ne P\in L`$ write $`P=T^j uP_0`$ with $`u`$ a unit in that ring. By (8), a unit preserves depth and
```math
h(P)=h(P_0)+4j.                           \tag{9}
```
This is a restriction on the whole lattice at two, independent of the odd part of its index.

## 5. Exact depth for the full lattice

In (9) the starting depth is exactly
```math
h(P_0)=4d+3 .                        \tag{10}
```
At $`a=3`$ the same holds for a generator over $`\mathbb Z_2`$. This assertion concerns the dyadic depth, without asserting equality in the archimedean estimate.

For the proof, put $`e=2D`$, $`\nabla=\sigma-1`$. First, a nonzero $`\epsilon`$-anti-invariant element in the local field $`H_a`$ has **even** valuation. If its valuation were odd we could rescale by the lower field to make it a uniformizer. Its quadratic Eisenstein polynomial would be $`X^2-b`$ and the different would then have exponent $`v_H(2)+1=e+1`$, contradicting §4. Thus $`\nabla`$ raises valuation by at least four on integral anti-invariant elements. The increase is exactly four. Indeed on that part $`(1+\nabla)^{D/2}+1=0`$, so $`\nabla^{D/2}`$ is two times a polynomial in $`\nabla`$ with odd constant term. This polynomial preserves valuation and $`4(D/2)=e`$.

Let $`F`$ be the dyadic completion of $`H_a`$, with maximal ideal $`\mathfrak p`$. Consider the additive map on $`E(F)`$
```math
Q\longmapsto \mathcal L((1-\epsilon)Q)
                         \bmod \mathfrak p^{e+4}
                      \quad\text{in }\mathfrak p^e/\mathfrak p^{e+4},
                                                                    \tag{11}
```
where $`\mathcal L`$ is the formal logarithm. The difference is formal. One can multiply by five to apply the break $`e-1`$ to formal parameters, then divide back by five, proving the lower bound $`e`$ on the depth. The logarithm on this range preserves valuation as in §1. The map kills doubles, the image under $`\nabla`$, and every point over the preceding layer. Its image has dimension at least two over $`\mathbb F_2`$. Formal parameters equal to the first and third powers of a uniformizer give outputs of exact depths $`e,e+2`$, since their leading exponents are odd and the break is $`e-1`$.

By the four-chain basis of [`dyadic-tower.md`](dyadic-tower.md) §5, modulo doubles the local group is generated under $`\nabla`$ by $`X_a`$, one point of depth one, and two points over the preceding layer. It follows that the image of $`X_a`$ in (11) is nonzero. Its valuation can only be $`e`$ or $`e+2`$, by evenness. Applying $`\sigma^m\nabla`$ to its logarithm gives the logarithm of $`2R`$, whose $`H_a`$-valuation is at least $`2(D+3)=e+6`$ by §4. Since $`\nabla`$ raises valuation by exactly four, the starting valuation is $`e+2`$ and $`2R`$ has $`B_a`$-depth exactly $`D+3`$. It generates $`2\Lambda`$ over the local order by (6). Equations (7) and (8), or division by two when $`a=3`$, prove (10).

In particular a point of $`L`$ generates $`L\otimes\mathbb Z_2`$ over $`\mathbb Z_2[T]`$ if and only if its dyadic depth is $`4d+3`$. At the fifth layer the explicit point in (2) of [`dyadic-saturation.md`](dyadic-saturation.md) has $`v_2(x)=1/8-1=-7/8`$, giving the required depth seven immediately.

## 6. An odd-prime test by a single dyadic norm

Let $`P\in L`$ be nonzero, $`h=h(P)`$, $`n=D/2`$, and $`x=x(P)`$. Since $`x\in B_{a-1}`$ and $`v_2(x)=-h/n`$ with $`h`$ odd, its degree over $`\mathbb Q`$ is exactly $`n`$, already locally. Denote its primitive polynomial with positive leading coefficient by
```math
A X^n+A_1 X^{n-1}+\cdots+A_n .
```
Then $`A=2^h b^2`$ for a positive odd integer $`b`$ and $`A_n`$ is odd. Indeed the denominator ideal of $`x`$ in $`B_{a-1}`$ has norm $`A`$, by the nonarchimedean Gauss norm of the product over the conjugates. Every odd pole has even order, since $`B_a/B_{a-1}`$ is unramified there and a pole of the Weierstrass coordinate has even order over the field of the point. The unique dyadic pole has order $`h`$ and residue degree one. The constant coefficient is odd by the valuation of the norm of $`x`$.

Put $`c_0=\log(8/5)/12`$. The proof of (5), now retaining every finite contribution, and (4) used for all doublings give
```math
\begin{split}
              A&<\exp(n(H(P)-c_0)),\\
          |A_n|&\le \exp(n\,h_{\rm abs}(x))
                   \le \exp(n(H(P)+(\log5)/3)).
 \end{split}                                                        \tag{12}
```
Here $`h_{\rm abs}`$ is the ordinary absolute logarithmic height. In particular
```math
2^{-h}\operatorname{Norm}_{B_{a-1}/\mathbb Q}(1/x)
                           = b^2/A_n\in\mathbb Z_2^\times            \tag{13}
```
since $`n`$ is even.

For instance suppose $`R_0\in L`$ is known, $`M=\mathbb Z[T]R_0`$ has full rank, and $`\ell`$ is an odd prime. A nonzero kernel of $`M/\ell M\to L/\ell L`$ contains a simple submodule of the cyclic module $`\mathbb F_\ell[X]/(S_m)`$. Thus for some monic irreducible factor $`g`$ of $`S_m\bmod\ell`$, every lift $`\beta`$ of a multiple of $`S_m/g\bmod\ell`$ gives
```math
P=\ell^{-1}\beta(T)R_0\in L .
```
This includes changing a lift by $`\ell`$ times any integral polynomial to shorten the vector. At $`a=3`$ use $`S_1=X`$. Conversely a nonzero such kernel is necessary for $`\ell\mid[L:M]`$, and its simple factor has size at most the index.

To exclude a factor, choose such a lift with nonzero residue in the module. Compute the candidate $`P`$ in the dyadic formal group, where division by $`\ell`$ is unique. This is necessary for the global divisibility in $`L`$ since every point there is formal. Bound the putative height $`H(P)`$ from above by $`U`$ using the known lattice and division by $`\ell^2`$ in the quadratic form. Compute the left side of (13) to precision $`2^q`$ using the local norm, which is the global norm here since the place is unique and has full degree. For a global point it has a rational reconstruction of numerator bounded by
```math
B=2^{-h}\exp(n(U-c_0))
```
and denominator bounded by $`C=\exp(n(U+(\log5)/3))`$. If $`2^q>2BC`$ there is at most one reduced fraction in these bounds with the prescribed residue, by cross multiplication. Absence of such a fraction excludes the factor. If the reduced numerator is $`b_0`$ in absolute value, a further necessary condition is a positive odd common multiplier $`t`$ such that $`tb_0\le B`$ is a square and $`t`$ times the reduced denominator is at most $`C`$. The common multiplier is important since the leading and constant coefficients need not be coprime.

This is an exclusion criterion. Passing it alone neither establishes divisibility nor determines any large-prime part of the real leading term.
