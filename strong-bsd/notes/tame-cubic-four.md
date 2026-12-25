# Detecting order four by splitting one class over a sextic field

Take $`E:y^2=x(x-10)(x-17)`$ and let $`K=\mathbb Q[y]/(y^3-y^2-1936y-27539)`$ denote the first cubic field of [`tame-cubic.md`](tame-cubic.md). We use $`y`$ also for the field generator. We give an argument for
```math
G=\mathrm{Ш}(E/K)[2^\infty]\simeq(\mathbb Z/4)^2.             \tag{1}
```
Standard inputs are the rank consequence of Kato's Corollary 14.3 as applied in that note, the Kummer description of two-descent, the Cassels–Tate pairing with restriction adjoint to corestriction, and its explicit conic formula for full rational two-torsion over a number field. This part does not use the proposed **integral** Kato bound or assume any value for an analytic leading term.

## 1. How the pairing over a larger field tests a fourth multiple

Write $`S_B=\operatorname{Sel}_2(E/B)`$, and use the same pairing notation for the form pulled back from $`\mathrm{Ш}(E/B)[2]`$ to $`S_B`$. The preceding calculation gives $`\dim S_K=6`$, of which four dimensions are rational Kummer images. The remaining two give $`G[2]`$, an irreducible nontrivial module for $`\operatorname{Gal}(K/\mathbb Q)`$ since $`X^2+X+1`$ is irreducible over $`\mathbb F_2`$.

Suppose a quadratic extension $`M/K`$ kills $`0\ne\alpha\in G[2]`$ by restriction, and $`\beta`$ completing it to a basis comes from the corestriction of an element of $`\mathrm{Ш}(E/M)[2]`$. Then $`\langle\alpha,\beta\rangle_K=0`$ by adjunction. The pairing on $`G[2]`$ is therefore zero by alternation, and
```math
G[2]\subseteq 2G.                         \tag{2}
```
Indeed the Cassels–Tate form is perfect on the finite quotient by the divisible part. The divisible part is a direct summand as an abstract group, so the two-torsion maps onto the two-torsion in that quotient. In a finite group with perfect pairing the annihilator of the two-torsion is twice the group.

There is a useful converse obstruction at the next step. If $`\alpha=4x`$ in $`G`$, then
```math
D=2\,\operatorname{res}_{M/K}x\in\mathrm{Ш}(E/M)[2],
      \qquad \operatorname{cor}_{M/K}D=\alpha.                         \tag{3}
```
Being divisible by two, $`D`$ pairs trivially with the whole two-torsion. Thus a lift of $`D`$ must lie in the radical of $`S_M`$. We will compute enough of that radical to show that **every element of it corestricts to zero in $`G[2]`$**. This rules out (3). No rank calculation or global finiteness over $`M`$ is needed.

## 2. The splitting field

Put
```math
\begin{aligned}
 a&=(4y^2-135y-3304)/15,\quad b=(y^2-15y-1576)/15,\\
 c&=(-y^2+45y+676)/15,\qquad
 d=(-23y^2+345y+44888)/15.
 \end{aligned}
```
Use $`\alpha=(a,b,c)`$, $`\beta=\sigma\alpha`$ with $`\sigma y=(-y^2+15y+1291)/15`$. The product $`abc`$ is square, the coordinate norms are squares in $`\mathbb Q`$, and the two pairs are independent modulo squares. Their Selmer membership will also follow from the norm checks in §3, so these triples give the basis of §1.

Let $`M=K(w)`$ with $`w^2=d`$. Its absolute model and the embedding are
```math
\begin{aligned}
  w^6-3062w^4+2100961w^2-360720225&=0,\\
            y&=(w^4-2716w^2+1050135)/7935 .
 \end{aligned}
```
The following three elements of $`K`$ give a point on the covering after adjoining $`w`$.
```math
R=\frac{y^2+30y+209}{135},\qquad
 S=\frac{-7y^2+165y+10927}{285},\qquad
 T=\frac{y^2-15y-1141}{15}.
```
In fact $`X=bR^2+10T^2=cS^2+17T^2`$ and $`X/(ad)`$ is a square in $`K`$. Hence $`X=a z_1^2`$ in $`M`$, with $`z_2=R,z_3=S,t=T`$. This proves the restriction assertion for the **Sha class** of $`\alpha`$. Its restricted Kummer class can still be nonzero.

The field $`M`$ is totally real and $`|D_M|/D_K^2=4441`$, a prime. There is just one ramified place of $`K`$ in this quadratic extension. The ordinary class number of $`M`$ is odd. Indeed the ambiguous class number formula gives
```math
\#\operatorname{Cl}(M)^{\operatorname{Gal}(M/K)}
       =\frac{h_K\,2^{1-1}}
             {[\mathcal O_K^\times:\mathcal O_K^\times\cap N_{M/K}M^\times]} .
```
Here $`h_K=3`$. A nontrivial two-primary subgroup of the class group would have nonzero invariant two-torsion. This argument avoids having to certify a class number computation in degree six.

## 3. Nine dimensions and three norms

Only the eleven primes above $`2,5,7,17`$ are needed. Their residue degrees in order of the rational primes are
```math
(3,3),\quad (1,1,1,1,1,1),\quad (6),\quad (3,3).
```
All are unramified. The companion [`tame-cubic-four.gp`](../checks/tame-cubic-four.gp) supplies six units with independent real signatures and eleven elements generating the cubes of these prime ideals. It verifies the unit ideals, signs and equalities of ideals directly. They give a basis of the space of squareclasses with even valuations outside the eleven places, by odd class number. This leaves 34 variables for the Kummer pair.

Use the real and finite tests in §2 of the cubic note. At each dyadic completion, isomorphic to $`K_2`$, adjoin to the three rational test pairs the two projected unit classes in the first coordinate. At 5 the rational basis applies. At 17 the local degree is three so restriction preserves independence and the dimension stays two. At 7 the local degree is six and the **first** coordinate is always a square. To see this, a negative valuation of $`x`$ forces $`x`$ square by the equation, since the other factors divided by $`x`$ are principal units. If $`x`$ is integral with residue different from 3, the product $`(x-10)(x-17)`$ is a square unit. At residue 3 the element $`x`$ is a square unit since $`3\in\mathbb F_7^\times`$ is square in the even-degree residue extension. At the root zero use $`170`$, also a square unit there. Hence the Kummer image consists of all pairs $`(1,u)`$ by the dimension formula. Use a uniformizer and a nonsquare unit for $`u`$.

The 34 tests consist of six real ones, ten dyadic ones and eighteen at the odd primes. Their rank is 25. Thus $`\dim S_M=9`$. Restriction embeds $`S_K`$ into $`S_M`$. Indeed its possible kernel in the ambient two squareclass coordinates is generated by $`(d,1),(1,d)`$, and every nontrivial combination ramifies in at least one coordinate at the prime over 4441 where the curve has good reduction. The six restrictions have zero corestriction in $`S_K`$.

Write $`e_0,e_1,e_2`$ for the triples called `betas` in the script. Each passes the square-product, support and local tests. On Kummer pairs corestriction is the coordinatewise field norm. For the first triple the full norm is $`(2,2,1)`$ modulo squares, the sum of the two classes of $`(1,12)`$ and $`(8,12)`$. This is nonzero in $`S_K`$ since 2 is nonsquare in the cubic, and zero in $`G[2]`$. For the next two the projected norms are respectively $`\alpha,\beta`$, checked by square tests on $`zN_{K/\mathbb Q}z`$ for each norm coordinate $`z`$. In particular $`\alpha,\beta`$ are Selmer classes and the unprojected norms differ from them only by rational Kummer classes. These three independent norms prove
```math
S_M=\operatorname{res}S_K\oplus
             \mathbb F_2 e_0\oplus\mathbb F_2 e_1\oplus\mathbb F_2 e_2 .
```
By §1 the pairing vanishes on $`G[2]`$, so adjunction puts the six restrictions in the radical of $`S_M`$.

## 4. Tangent forms with ideal denominators

For $`b'=(b_1,b_2,b_3)=e_0`$ or $`e_1`$, take
```math
(j,k,m)=(2,3,7),(1,3,17),(1,2,10)
```
for indices $`i=1,2,3`$ in order. The triples `solA` and `solB` give points $`(R_i,S_i,T_i)`$ on the individual conics $`b_j R_i^2-b_k S_i^2=m T_i^2`$. The script checks all six equations. See [`tame-cubic-conics.md`](tame-cubic-conics.md) for a method of constructing these witnesses.

For $`z\in M^\times`$, let $`J(z)=\prod_{\mathfrak p}\mathfrak p^{\lfloor v_{\mathfrak p}(z)/2\rfloor}`$. Form the fractional ideal
```math
I_i=R_i J(b_j)+S_i J(b_k)+(T_i).
```
The supplied $`g_i`$ satisfy $`(g_i)=I_i^3`$, also verified in the script. Use the tangent
```math
L_i=\frac{b_jR_i z_j-b_k S_i z_k-m T_i t}{g_i}.                 \tag{4}
```
For $`q=(q_1,q_2,q_3)\in S_M`$, the pairing sign is the product over places of $`\prod_i(L_i(P_v),q_i)_v`$, with $`P_v`$ a common local point avoiding the tangent zeros. The scaling in (4) is allowed by reciprocity.

Here is why this normalization removes **all** finite places outside the eleven without factoring the long conic denominators. At such a place replace $`z_j`$ by $`\pi^{v(b_j)/2}z_j`$ in the coordinates, and similarly for every index, so the resulting diagonal coefficients are units. Scale the common local solution primitively, which does not affect the product since $`\prod_i q_i`$ is square. Its three conic projections are primitive since vanishing of $`t`$ and two coordinates modulo the prime forces the third to vanish. The valuation of $`I_i`$ is precisely the common content of the transformed conic point at which the tangent is taken. Removing that content once gives a primitive tangent. Its nonzero value has even valuation, by the smooth conic argument of [`cassels-full-pair.md`](cassels-full-pair.md) §2. Explicitly, splitting off a unimodular hyperbolic plane gives $`uv=\lambda z^2`$ with $`\lambda`$ a unit and tangent $`v=0`$. If $`v`$ is nonunit then primitivity forces $`u`$ to be a unit. Dividing by $`g_i`$ instead changes the valuation by $`-2v(I_i)`$, preserving parity. As $`q_i`$ has even valuation too, the odd local symbol is one.

## 5. Local checks and conclusion

For finite primes in the list the script chooses $`X,t`$ with all three $`(X-r_i t^2)/b_i`$ square, $`r_i=0,10,17`$. It lifts nonzero square roots by Newton iteration, starting with a residue square root at odd places and a solution modulo eight at two. The final residual bound for a nonexact approximation $`s`$ to a root of $`z^2-A`$ is
```math
v(s^2-A)\ge34+v(2s),\qquad v(2s)<34.
```
Thus there is a root within $`\mathfrak p^{34}`$. The unscaled tangent coefficients have valuation at least $`-10`$ and only tangent values with valuation at most 20 are kept. There are at least four digits of **relative** precision remaining, independent of $`g_i`$. The script compares every admissible sign choice and requires a nonempty singleton of sign vectors.

All the finite Hilbert symbols in this sextic local calculation are checked both by PARI and by residue formulas. At odd primes the latter use the usual valuation and quadratic residue rule. For units $`u,v`$ of an unramified dyadic cubic the symbol is
```math
(u,v)=(-1)^{\operatorname{Tr}_{\mathbb F_8/\mathbb F_2}
          (D(u)D(v))},\qquad D(u)=\overline{(u^7-1)/2}.
```
This is the unramified dyadic Hilbert formula, since raising to the seventh power removes the Teichmüller factor and preserves squareclass. For $`(2,u)`$ take the rational norm of the unit modulo eight by projection to $`K_2`$, using the basis $`1,y,y^2`$ there. Use $`(2,2)=1`$.

At a real place $`q_1>0`$ and $`q_2,q_3`$ have the same sign. Only the sign of $`L_2L_3`$ matters, and only if $`q_2<0`$. When $`b_2>0`$ take $`z_1>0`$. For each of those two conics the $`z_1`$ term is the unique positive square, so the sign before division by $`g_2g_3`$ is that of $`R_2R_3`$ by Cauchy–Schwarz. When $`b_2<0`$ take $`t>0`$. The $`t`$ term is then the unique negative square in each and the product has sign $`T_2T_3`$. Choose the common point generically on the indicated real arc to avoid equality. Multiply by the sign of $`g_2g_3`$. The script isolates the real roots in rational intervals and certifies each sign using a derivative bound.

Here are the products of local signs grouped by rational place. Each entry lists the three pairings against $`e_0,e_1,e_2`$, in order.

| Row | Real | 2 | 5 | 7 | 17 | Total |
|---|---|---|---|---|---|---|
| $`e_0`$ | $`+-+`$ | $`++-`$ | $`+++`$ | $`+++`$ | $`+--`$ | $`+++`$ |
| $`e_1`$ | $`++-`$ | $`--+`$ | $`-+-`$ | $`+++`$ | $`+--`$ | $`++-`$ |

Thus $`e_0`$ is in the radical, and $`e_1,e_2`$ pair to $`1/2`$. Alternation determines the last row. The radical is exactly the six restrictions and $`e_0`$, and it has zero image under corestriction to $`G[2]`$. This excludes (3).

Finally $`4G\cap G[2]`$ is Galois stable and misses $`\alpha`$, so it is zero by irreducibility. Any nonzero element of $`4G`$ would yield an element of order two there. Hence $`4G=0`$, and (2) with $`\dim G[2]=2`$ proves (1).
