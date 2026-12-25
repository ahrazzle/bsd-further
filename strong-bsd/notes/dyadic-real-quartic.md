# Three explicit quartics and an obstruction modulo four

Put $`r=\sqrt[4]2>0,\ F=\mathbb Q(r),\ H=F(i)`$. Consider the curve of conductor 389
```math
E:y^2+y=x^3+x^2-2x,\qquad w=2y+1,\qquad
                w^2=g(x)=4x^3+4x^2-8x+1,
```
and its sign twist $`A=E^{(-1)}`$. For $`P=(u,v)`$ in the $`(x,w)`$ coordinates set
```math
f_P(t)=16\big(g'(u)+2tv\big)-(12u+4-t^2)^2,\qquad
                         C_P:\ z^2=f_P(t) .
```
Use smooth projective models. Take the following three points.

| $`P`$ | $`u`$ | $`v`$ |
| --- | --- | --- |
| $`W`$ | $`7+5r^2`$ | $`-55-38r^2`$ |
| $`R`$ | $`r^3+2r^2+r+2`$ | $`6r^3+10r^2+8r+11`$ |
| $`S`$ | $`5r^3-7r+1`$ | $`-32r^3-30r^2+46r+43`$ |

**Claim.** Each $`C_P`$ has points in every completion of $`F`$ and no point in $`F`$. Their three classes form the nonzero elements of a subgroup $`(\mathbb Z/2)^2`$ in $`\mathrm{Ш}(A/F)`$. We give a proof using local points, divisors on an elliptic curve and the odd part of an ordinary rational norm. This part needs neither an analytic rank result nor a bound on the size of a Selmer group. Section 5 gives the additional consequences of the tower results.

## 1. Points in all completions

All three quartics are integral and have discriminant $`2^{20}\cdot389`$, by substitution. At primes away from two and 389 the smooth genus-one reduction has a point by the finite-field bound $`q+1-2\sqrt q>0`$, and it lifts by smoothness. At 389, $`-1`$ is a square so the points at infinity are defined over every completion there. At each real embedding $`t=2`$ gives a positive value of all three polynomials.

At the unique place above two take $`r`$ as uniformizer, of valuation one. The following choices satisfy $`f_P(t)/r^{2e}\equiv h^2\bmod r^9`$, with $`h`$ a unit.

| $`P`$ | $`t=t_P`$ | $`e`$ | $`h`$ |
| --- | --- | ---: | --- |
| $`W`$ | $`2r^3+2r^2`$ | 10 | $`1+r^3`$ |
| $`R`$ | $`2`$ | 9 | $`1+r^3`$ |
| $`S`$ | $`0`$ | 9 | $`1`$ |

Since $`v_r(2)=4`$, Hensel's criterion gives a local point with exactly this $`t`$.

## 2. A local comparison of slopes

We recall the description of the twist in §4 of [`dyadic-even-reflection.md`](dyadic-even-reflection.md). On $`E`$, the line through $`-P`$ with slope $`t`$ has residual intersection points $`U,P-U`$. The discriminant of the residual quadratic is $`-f_P(t)`$, so the coordinate $`t`$ on $`E`$ has degree two and the deck involution is $`U\mapsto P-U`$. On twisting its square root by $`i`$ one obtains $`C_P`$. Thus over a nonsplit completion $`k`$ with $`k'=k(i)`$ the points on $`C_P(k)`$ identify with the $`U\in E(k')`$ satisfying $`U+\bar U=P`$. The bar denotes field conjugation.

In each row use the second point $`Q`$ below. Write
```math
T=\frac{v+w(Q)}{x(Q)-u}.
```
The denominator is nonzero. The other root calculation gives
```math
f_P(T)=-\big(8x(Q)+4u+4-T^2\big)^2\ne0 .             \tag{1}
```
At any nonsplit completion, the class of $`t-T`$ modulo norms from $`k'`$ is the same at **all** local points of $`C_P`$.

Here is a proof of the last assertion. Use $`C_P`$ over $`k'`$ in its $`E`$ coordinates. Its descent involution is $`\tau(U)=P-\bar U`$. The poles of the slope map are $`O,P`$ and its fiber at $`T`$ consists of $`Q,P-Q`$. Thus, with $`D=[Q]-[O]`$,
```math
\operatorname{div}(t-T)=D+\tau D .
```
Since $`C_Q`$ is locally soluble, take $`B\in E(k')`$ with $`B+\bar B=Q`$. For $`D_0=[B]-[O]`$, the divisor $`D_0-\tau D_0`$ represents $`B+\bar B`$ in $`\operatorname{Pic}^0`$. Hence $`D=D_0-\tau D_0+\operatorname{div}(a)`$ for a rational function $`a`$ over $`k'`$. It follows that $`t-T=\lambda a\,\tau(a)`$, with $`\lambda\in k^\times`$. At a $`k`$-point the slope is finite and different from $`T`$, by the leading coefficient and (1). The function $`a`$ has order zero there since its order agrees with that of $`\tau(a)`$. Evaluation proves the assertion.

## 3. The odd part of a global norm

Suppose there were an $`F`$-point. Its slope is finite since $`F`$ has a real place. Put
```math
n=N_{F/\mathbb Q}(t-T)\in\mathbb Q^\times .
```
The table records the common sign of $`2-T`$ in the two real embeddings, the norm $`d`$ of the denominator ideal of $`T`$, and an auxiliary rational norm $`n_2=N_{F/\mathbb Q}(t_P-T)`$ at the dyadic test slope in §1.

| $`P`$ | $`Q`$ | sign | $`d`$ | $`n_2`$ | odd part of $`n_2`$ modulo four |
| --- | --- | --- | ---: | ---: | ---: |
| $`W`$ | $`R`$ | $`-`$ | 7 | $`13248/7`$ | 1 |
| $`R`$ | $`W`$ | $`+`$ | 7 | $`40688/7`$ | 1 |
| $`S`$ | $`W`$ | $`+`$ | 73 | $`335344/73`$ | 3 |

For the first row the characteristic polynomial of $`T`$, multiplied by 7, is
```math
7x^4-192x^3+1920x^2-8448x+14464 .
```
Negate the variable for the second row. For the third the corresponding polynomial multiplied by 73 is
```math
73x^4+312x^3-4936x^2+19680x+335344 .
```
In each case the least denominator clearing the monic characteristic polynomial is the norm of the denominator ideal. Indeed at each prime $`p`$ the nonarchimedean Gauss norm of the polynomial is the product of $`\max(1,|\iota T|_p)`$ over all embeddings into $`\overline{\mathbb Q}_p`$, by multiplicativity. This is exactly the $`p`$-part of that ideal norm.

By §2 the signs of $`t-T`$ agree with the signs in the table at both real places. Thus $`n>0`$. At two the quotient $`(t-T)/(t_P-T)`$ is a norm from the extension by $`i`$. Since two is totally ramified, transitivity of norms shows that $`n/n_2`$ is a norm from $`\mathbb Q_2(i)`$ down to $`\mathbb Q_2`$. The odd part of such a norm is one modulo four. Indeed scale a sum of two squares by a square of two to make the entries integral with at least one odd. If both are odd the sum is two modulo eight, and if only one is odd it is one modulo four. Consequently the odd part of $`n`$ must be the last column of the table.

We can compute that same residue from odd primes alone. Take a rational prime $`p\equiv3\bmod4`$. A place above it of even residue degree contributes an even valuation to $`n`$. At a place of odd residue degree $`-1`$ is nonsquare in the residue field. The slope $`t`$ must be integral, since otherwise $`f_P(t)/t^4`$ would have residue $`-1`$. If $`T`$ is nonintegral we therefore have $`v(t-T)=v(T)`$.

Suppose $`T`$ is integral and $`v(t-T)>0`$. By (1) and the nonsquare test, $`f_P(T)`$ must vanish modulo this place. It is a simple root there since the discriminant is a unit. It follows that
```math
v(t-T)=v(f_P(t)-f_P(T))
              =v\big(z^2+(8x(Q)+4u+4-T^2)^2\big)
```
is even. In fact the valuation of a nonzero sum of two squares here is twice the smaller valuation of the two entries. This accounts for every $`p\equiv3\bmod4`$, since 389 is one modulo four. Thus for each such prime $`v_p(n)\equiv v_p(d)\bmod2`$. Positivity and unique factorization in $`\mathbb Q`$ imply that the odd part of $`n`$ is $`d\bmod4`$. These residues are $`3,3,1`$, the opposite of every entry in the last column. This contradiction proves the claim of global insolubility.

## 4. The three classes

In $`E(H)`$ the norm under $`1+c`$, with $`c`$ complex conjugation, contains $`2E(F)`$ and the rational point $`P_2=(1,0)`$ in the original $`(x,y)`$ coordinates. Indeed $`V=(1+i,-1-2i)`$ satisfies $`V+cV=P_2`$. Put $`P_1=(0,0)`$ in those same coordinates. Direct addition gives
```math
S+2P_1+P_2=W+R .
```
The map from $`E(F)/(1+c)E(H)`$ into $`H^1(F,A)`$ is the inflation of cocycles for the sign action, hence is injective. It sends $`P`$ to $`C_P`$. Thus the third class is the sum of the first two and all three are nonzero. They are locally trivial and killed by two. This proves the subgroup assertion.

## 5. Relation to the tower

Here $`H=H_3,\ F=F_3`$ by [`dyadic-quartic.md`](dyadic-quartic.md) and the choice of real embedding. Under the arithmetic inputs of [`dyadic-even-reflection.md`](dyadic-even-reflection.md) these three curves exhaust the nonzero two-primary classes. With the additional analytic and saturation inputs there they exhaust all nonzero classes.

In the notation of that note $`W`$ comes from $`M_2=E(H_2)`$. Its class in $`C^0(M_3)`$ therefore lies in the span of $`P_1,W_2`$. Since it passes the real test and is nonzero it represents $`W_2`$. Thus $`C_W`$ acquires a point in $`F_4`$, while the other two still have no point there. Both of the other classes die in $`F_5`$. As point identities one can also check
```math
W(r^2)+W(-r^2)=3P_1+P_2,\qquad R(r)+R(-r)=P_2 ,
```
where the arguments indicate substitution into the respective rows of the coordinate table.

The companion [`dyadic-real-quartic.py`](../checks/dyadic-real-quartic.py) uses the power basis of $`F`$, rational intervals for the two real embeddings, and $`v_r(\sum_{j=0}^3 a_j r^j)=\min_j(4v_2(a_j)+j)`$ at two. As an additional check the three quartic polynomials remain irreducible modulo the degree-one places at 23 with $`r`$ reducing to $`8,15,15`$, respectively. The script tests coprimality with $`x^{23^2}-x`$. Irreducibility alone would not settle the existence of points on these double covers.
