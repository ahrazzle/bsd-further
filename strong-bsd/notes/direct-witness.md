# The conductor 1088 witness in degrees one to three

For this example the first three degrees over $`\mathbb F_5`$ suffice to determine both Selmer dimensions. The argument below assumes the Kummer model, conjugate duality and the two prime prescriptions of [`leading-unit.md`](leading-unit.md) §§2–3, and the Kummer and Hecke trace construction in §5. It uses the nondivisibility calculation in [`determinant-example.md`](determinant-example.md). The general Pfaffian argument in §4 and the interpolation hypotheses of §7 are unnecessary here.

## The ranks and the residual groups

Let $`V=V_+\oplus V_-`$ be $`\operatorname{Sel}_5(E/K)`$ with its conjugation signs, of dimensions $`d_+,d_-`$. The two points of the example give $`d_+\ge2`$. In the other sign there is an explicit point
```math
R=\left(-\frac{303}{49},
                  \frac{60\sqrt{-151}}{343}\right)\in E(K).
```
Indeed $`x^3+x^2-25x+39=(x-3)(x^2+4x-13)`$. At $`x=-303/49`$ the two factors are $`-450/49`$ and $`1208/49^2`$, with $`1208=8\cdot151`$. At any place over 7 this nonzero point reduces to the origin. The curve has good reduction there and 7 is unramified in $`K`$, so the formal group logarithm is injective on the reduction kernel. Thus $`R`$ has infinite order. As $`cR=-R`$, we have $`d_-\ge1`$.

At the bad places over 2 and 17 the orders of the smooth identity components and component groups have products $`2\cdot4`$ and $`18\cdot1`$, respectively. The formal kernels are pro-2 and pro-17. Consequently the local residual invariants vanish. The Weil pairing, local duality and Euler characteristic give vanishing in every degree. The twisted complexes remain acyclic by the filtration of the Artin coefficients by powers of their maximal ideal. Hence one can use full local conditions there. The local cup *class* vanishes. No vanishing of a chosen scalar primitive in local degree one is required, since the new test characters are trivial at these places.

Use the conductor 11 coordinate direction $`a`$. Adjoin the linear controls from §3 of the finite test, then its mixed quadratic controls at $`a`$. The old direction has zero coordinates in the new slots. Work in total degrees through three over $`\mathbb F_5`$, which is allowed for order-five characters. Write $`J=J_1+J_2+\cdots`$ for the alternating differential and $`Z=Z_0+Z_1+\cdots`$ for the weighted point column, with subscripts denoting homogeneous degree. The constant matrix is zero. In sign bases the linear part has the shape
```math
J_1(v)=
       \begin{pmatrix}0&B(v)\\-B(v)^{\mathsf t}&0\end{pmatrix},
          \qquad B(v)\in\operatorname{Mat}_{d_+\times d_-}(\mathbb F_5),
```
where $`v\mapsto B(v)`$ is surjective by the first prescription. The intersection of the kernels of these matrices is zero since both signs are present. Degree one of $`JZ=0`$ gives $`Z_0=0`$. Also $`Z_1(a)\ne0`$. In fact, specializing all new variables to zero multiplies the old point class by a unit via the trace factors. The old class is nonzero through degree one by Kummer injectivity and the witness. The change to the sign coordinates has identity linear term.

Degree two gives $`J_1(v)Z_1(v)=0`$. Polarization at $`b\in\ker B`$ shows $`J_1(v)Z_1(b)=0`$ for every $`v`$, hence $`Z_1(b)=0`$. Thus $`Z_1`$ is a linear function of the rectangular matrix alone. Write it as $`(X(B),Y(B))`$, so that
```math
B Y(B)=0,\qquad B^{\mathsf t}X(B)=0.
```
Take $`B`$ supported in one row and $`B'`$ in a different row. In $`B'Y(B)+B Y(B')=0`$ the row of $`B'`$ says that every row vector kills $`Y(B)`$. Such $`B`$ span, so $`Y=0`$. If $`d_-\ge2`$, the transpose argument would also give $`X=0`$. Therefore $`d_-=1`$.

The column $`B(a)`$ is nonzero since $`Z_1(a)\ne0`$. Hence $`W_a=\ker J_1(a)`$ lies entirely in $`V_+`$ and has dimension $`d_+-1`$. Take any of the fresh directions $`b`$ of the second prescription, for which $`J_1(b)=0`$. In the identity of degree three
```math
J_1(v)Z_2(v)+J_2(v)Z_1(v)=0
```
put $`v=a+tb`$ and extract the linear coefficient of $`t`$. Since $`Z_1(b)=0`$, testing against $`W_a`$ gives
```math
u^{\mathsf t}J_2(a,b)Z_1(a)=0
                               \qquad (u\in W_a).
```
The restricted mixed coefficients span all alternating forms on $`W_a`$ by §3. Their common radical contains the nonzero $`Z_1(a)\in W_a`$, so $`\dim W_a=1`$. This proves $`d_+=2`$.

The two rational points and $`R`$ already give ranks at least $`2,1`$ in the two signs. The Kummer sequence now gives
```math
\operatorname{rank}E(\mathbb Q)=2,\qquad
   \operatorname{rank}E(K)=3,\qquad
   \mathrm{Ш}(E/K)[5^\infty]=0.
```
Restriction to $`K`$ is injective on rational 5-primary Sha by corestriction.

## A depth bound for the unit comparison in dimension three

Use the compatible specialization of the columns in the witness transfer note. In particular the comparison respects the conjugate compact pairing up to homotopy. After the isometric change of bases described there, adjoining and then specializing away fresh primes transforms the point column by an invertible matrix and a trace unit, and the Pfaffian column by the same matrix and a determinant unit.

For the example and every $`m,k\ge1`$, a unit relation $`Z_T=g_TW_T`$ through degree $`k`$ modulo $`5^m`$ holds for each admissible tame tuple $`T`$ already at depths at least
```math
m+\lfloor\log_5(k+1)\rfloor.              \tag{1}
```
The proof uses just one extra degree in the kernel equation. At this depth each binomial character is defined through degree $`k+1`$. The central differential is zero integrally because the full point rank is three and there is no 5-primary Sha over $`K`$.

First consider a tuple carrying two independent mixed linear forms modulo 5. Order the signs $`+,+,-`$. In
```math
A=(\mathbb Z/5^m)[\mathbf u]/(\mathbf u)^{k+2},\qquad
     J=\begin{pmatrix}0&z&-y\\-z&0&x\\y&-x&0\end{pmatrix},
                  \qquad W=(x,y,z)^{\mathsf t},
```
the zero constant terms and the independent linear parts of $`x,y`$ make them two of a system of coordinates. Complete the linear parts to an invertible matrix and invert the substitution successively in increasing degree. The equation $`JZ=0`$ includes $`xZ_2=yZ_1`$. Setting $`x=0`$ shows that $`Z_1`$ is divisible by $`x`$ through degree $`k`$, since multiplication by the variable $`y`$ is injective from degrees through $`k`$ to degrees through $`k+1`$. Write $`Z_1=xg`$ through degree $`k`$. Substitution and cancellation of $`x`$ give $`Z_2=yg`$ and $`Z_3=zg`$ through degree $`k`$. This argument works over the nonreduced coefficient ring without dividing by 5.

Choose a fresh tuple $`U`$ supplying two independent mixed directions at the depths in (1), disjoint from $`T`$ and the prime 11. Join $`U`$ to the conductor 11 witness at precision $`m=k=1`$, using degree two in the kernel calculation. The multiplier is a unit since the first moment on the witness is nonzero and $`W`$ has zero constant term. Specializing instead to $`U`$ gives $`Z_U\ne0`$ through degree one modulo 5, by independence of the mixed forms on $`U`$. Now join $`U`$ to $`T`$ through degree $`k+1`$ modulo $`5^m`$. The same coordinate calculation gives a multiplier, which is a unit by projection to $`U`$ in degree one modulo 5. Projecting to $`T`$ proves (1), including when $`T`$ shares a prime with the original witness.

This proves primitivity on the tame slices under the specified cohomology and trace inputs. It supplies no complex leading coefficient or comparison in the genuine anticyclotomic variable.
