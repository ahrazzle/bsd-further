# Testing the odd index by the Frobenius relation

Let $`E:y^2+y=x^3+x^2-2x`$. Use the field and point $`P`$ in [`dyadic-rank-thirty-three.md`](dyadic-rank-thirty-three.md), including the hypotheses there. Write $`T_0=\rho+\rho^{-1}`$, where $`\rho`$ is the rotation given by those coordinates. On the primitive space $`S_{16}(T_0)=0`$, and
```math
M=\mathbb Z[T_0]P\subset L=\ker(1+\rho^{32}\mid E(B_7)),\qquad
 [L:M]=8J_7,\qquad \operatorname{rank} L=16 .
```
By [`dyadic-seventh.md`](dyadic-seventh.md), [`dyadic-packing.md`](dyadic-packing.md) and [`dyadic-ternary.md`](dyadic-ternary.md), any prime $`p\mid J_7`$ must occur in this table.

| Congruence modulo 64 | Strict upper bound |
| --- | ---: |
| $`31,33`$ | $`42\,882`$ |
| $`1,63`$ | $`3\,633\,047\,000`$ |

In particular $`p\ge31`$ and $`p\ne389`$. We give a local test for each of these primes. It uses one point over an algebra of rank 32, with no choice of a prime of the number field over $`p`$. The separate test in §4 handles $`p=127`$.

## 1. A linear obstruction to division

Write $`R=\mathcal O_{B_6}/p^2,\ D=\mathcal O_{H_7}/p^2`$. In the notation of the point calculation the defining equations are
```math
t^8=-2,\quad w^2=t^7-t^5+t,\quad v^2=w(1+2t^2+t^7),\quad
 b^2=\gamma=v u_7,\quad i^2=-1 .
```
The first three give $`R`$, the last two extend it to $`D`$. All radicands are units at odd primes, by their norms. The successive power bases generate finite étale algebras there and hence give the full local rings. In particular the monomials $`t^j w^k v^l`$, indexed by $`j+8k+16l`$ for $`0\le j<8,\ 0\le k,l<2`$, give a free basis of $`R`$.

The absolute $`p`$-power map on $`D/p`$ has a unique ring lift $`\Phi`$ on $`D`$ by étaleness. It commutes with the Galois action since the reductions commute. Put $`a_p=p+1-\#E(\mathbb F_p)`$. The endomorphism of abelian groups
```math
\mathcal A(Q)=\Phi^2(Q)-[a_p]\Phi(Q)+[p]Q
```
on $`E(D)`$ has image in the kernel of reduction to $`E(D/p)`$. Indeed on each residue field this is the Frobenius polynomial relation for $`E/\mathbb F_p`$. Use the short coordinates
```math
X=36x+12,\qquad Y=108(2y+1),\qquad Y^2=X^3-3024X+46224 .
```
The parameter $`-X/Y`$ identifies this kernel additively with $`pD`$, since $`(pD)^2=0`$. Thus
```math
\psi(Q)=\frac1p(-X/Y)(\mathcal A(Q))\bmod p
```
is additive, kills $`pE(D)`$ and commutes with Galois. The division here means the inverse of multiplication by $`p`$ from $`D/p`$ to $`pD`$.

Reduce global points using properness. On $`L`$ the reflection fixing $`B_7`$ acts as $`+1`$ and $`\rho^{32}`$ acts as $`-1`$. Their simultaneous eigenspace in $`D/p`$ is $`b(R/p)`$. In this space write $`\psi(P)=b z_0`$, and let $`U`$ be the matrix of $`T_0`$ after removing the common factor $`b`$. For $`a\in R`$,
```math
U(a)=2\operatorname{Re}(\delta_7\rho(a)),\qquad
                   \rho(b)=b\delta_7 ,
```
where the real part is the coefficient free of $`i`$ in $`R[i]`$. This follows since the reflection interchanges $`\rho`$ and $`\rho^{-1}`$. The exact matrix in [`dyadic-sieve-matrix.inc`](../checks/dyadic-sieve-matrix.inc) is generated column by column by [`dyadic-sieve-local.py`](../checks/dyadic-sieve-local.py). It respects the two blocks with fixed $`l`$.

Our sufficient test is
```math
\dim_{\mathbb F_p}
              \langle z_0,U z_0,\ldots,U^{15} z_0\rangle=16 .          \tag{1}
```
The powers through degree 15 applied to $`P`$ form an integral basis of $`M`$, since $`S_{16}`$ is monic of degree 16 and $`M`$ has rank 16. Condition (1) gives injectivity on $`M/pM`$ of a map factoring through $`L/pL`$. Hence $`p\nmid [L:M]`$. A smaller dimension alone gives no claim of divisibility.

## 2. Computing in the smaller algebra

The C++ implementation in [`dyadic-sieve-local.h`](../checks/dyadic-sieve-local.h) lifts the equations of §1 one generator at a time. For $`t`$ use one Newton step from $`t^p`$. For each next square root $`y^2=a`$, lift the ratio $`h=\Phi(y)/y`$ from $`a^{(p-1)/2}`$ by
```math
h\longmapsto (h+\Phi(a)/(ha))/2 .
```
All the lifted equations are checked. In particular $`h_b=\Phi(b)/b`$ is computed in $`R`$.

Work on the twist
```math
Y_1^2=X_1^3+A X_1+B,\quad
         A=-3024\gamma^2,\quad B=46224\gamma^3,
         \qquad (X_1,Y_1)=(\gamma X,b^3Y).
```
In Jacobian coordinates $`(x_1,y_1,z_1)`$ on this twist, the original short curve uses $`(x_1,y_1,b z_1)`$. For $`x(P)=u/q,\ (2y(P)+1)/b=e/q^2`$, the initial triple is
```math
(\gamma q(36u+12q),\ 108\gamma^2 e q,\ q).
```
The action induced by $`\Phi`$ on the twist triple is
$`(\Phi x_1,\Phi y_1,h_b\Phi z_1)`$. Compute the three-term relation by doubling and addition. When $`\Phi P=\pm P`$ or $`\Phi^2 P=-P`$ is used to shorten it, the program checks the required coordinate identities. For the resulting triple require $`z_1=0\bmod p`$ and that $`y_1`$ have an inverse, verified by multiplication. Then $`z_0`$ is the negative of $`x_1z_1/(p y_1)`$ modulo $`p`$. In ordinary homogeneous coordinates it is the negative of $`x_1/(p y_1)`$.

An intermediate addition formula can vanish in a residue component. Every homogeneous formula used propagates such a zero triple to each result depending on it. This includes a zero of $`q`$ in the initial triple. The final unit test therefore certifies each triple used on the way. In particular testing units in the product algebra checks every component.

The primary method uses the usual Jacobian chord and tangent formulas. If it fails the unit test, a second calculation uses ordinary homogeneous coordinates with a different addition formula. For inputs $`(x_j,y_j,z_j)`$ put $`xx=x_1x_2,\ xy=x_1y_2+y_1x_2`$, and so on. Write
```math
t=A\,xz+3B\,zz,\qquad u=3xx+A\,zz,\qquad
      v=A(xx-A\,zz)+3B\,xz .
```
The output is
```math
\begin{aligned}
 X'&=xy(yy-t)-yz\,v,\\
 Y'&=(yy-t)(yy+t)+u v,\\
 Z'&=yz(yy+t)+xy\,u .
 \end{aligned}
```
For verification set $`z_1=z_2=1,\ h=x_2-x_1,\ r=y_2-y_1,\ N=r^2-(x_1+x_2)h^2`$. Expansion modulo the two curve equations gives
```math
h^2 X'=N Z',\qquad h^3 Y'=\big(r(x_1h^2-N)-y_1 h^3\big)Z'.
```
Thus on the dense open where the chord is defined and $`Z'\ne0`$, the result agrees with addition. The equality holds on the whole open where the output generates the unit ideal, by separatedness on the integral universal product of the two smooth cubics with common coefficients $`A,B`$. It therefore holds after base change to the finite rings here. The Jacobian formulas have the same justification, using the map $`(x,y,z)\mapsto(xz,y,z^3)`$ to ordinary coordinates. If both computations fail, the prime stays unresolved.

Multiplication modulo $`m=p^2<2^{64}`$ uses Montgomery representation with $`R_0=2^{64}`$. For the 128-bit product $`V`$ set $`d=(V m^{-1})\bmod R_0`$. The low words of $`V`$ and $`dm`$ agree. Subtracting their high words modulo $`m`$ therefore returns $`(V-dm)/R_0\bmod m`$ without a 129-bit sum. For a multiple of $`p`$, dividing its stored representative by $`p`$ scales its residue by $`R_0\bmod p`$. The resulting common scalar and the omitted minus sign do not affect (1).

## 3. Prime enumeration and trace certificates

The driver [`dyadic-sieve-local.cc`](../checks/dyadic-sieve-local.cc) accepts a half-open range and a stream of candidate traces from [`dyadic-sieve-local.py`](../checks/dyadic-sieve-local.py). Each record has a little-endian unsigned 64-bit prime and signed 32-bit trace. An independent segmented sieve checks the prime list in order against the table, rejecting omissions, duplicates and trailing bytes. Trial primes below $`65536`$ suffice both here and for factoring the candidate group orders.

Given a claimed trace $`a`$, first require $`a^2\le4p`$. For integers $`0\le j<64`$ take $`c=4j^3+4j^2-8j+1\bmod p`$, skipping zero. On the short twist by $`c`$ the point
```math
((36j+12)c,108c^2)
```
has proposed annihilator $`n=p+1-\left(\frac cp\right)a`$, which is checked. For each prime $`q'\mid n`$, start with $`t=n`$ and remove $`q'`$ repeatedly as long as $`t/q'`$ is integral and still kills the point. The remaining $`q'`$-power divides its order. Each such power divides $`a-a_p`$, since the difference of the proposed and actual twist orders is $`\pm(a-a_p)`$. Once the least common multiple of the powers obtained exceeds $`4\sqrt p`$, Hasse gives equality $`a=a_p`$. For small primes the alternative is direct counting by enumerating squares. The driver stops if it cannot prove a trace.

## 4. The separate prime 127

At 127 the displayed $`q`$ is a nonunit. The check [`dyadic-sieve-127.py`](../checks/dyadic-sieve-127.py) uses a degree-one place over 4507 instead. It checks the defining equations for the reduction by successive square tests, verifies all sixteen reductions of the point basis
```math
P,\ S_1(T_0)P,\ \ldots,\ S_{15}(T_0)P ,
```
and counts $`4572=36\cdot127`$ points on the reduced curve. Here $`S_{16}\bmod127`$ has sixteen distinct roots $`\lambda`$, enumerated directly in $`\mathbb F_{127}`$.

If $`127\mid[L:M]`$, the nonzero kernel of $`M/127M\to L/127L`$ is stable under $`T_0`$. As $`M/127M`$ is the regular module for the product of sixteen fields, the kernel must contain one of the vectors
```math
\frac{S_{16}(T_0)}{T_0-\lambda} P ,
```
where the quotient denotes polynomial division before evaluation. Reduce each vector using coefficients in the displayed basis and multiply by 36. This kills the reduction of $`127L`$ and makes the choice of coefficient lifts irrelevant. The results are all nonzero. Hence $`127\nmid J_7`$.

## 5. Reproduction

Run the [local divisibility checks](../checks/README.md#local-divisibility-in-degree-64) with the companion programs in one directory. A range summary counts all primes, direct trace counts, uses of the alternate chart, referrals to §4 and unresolved cases. The [complete calculation](dyadic-sieve-replay.md) covers all ranges with zero unresolved cases and combines them with §4 to give $`J_7=1`$ under the stated inputs.
