# The other reflection, two classes and a rank-thirty-two formula

Consider
```math
E:y^2+y=x^3+x^2-2x,\qquad A=E^{(-1)},\qquad K=\mathbb Q(i).
```
Use the CM tower and inputs of [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md). Write $`H_a`$ for the ring class field of $`K`$ of conductor $`2^a`$, $`\sigma`$ for its compatible rotation of order $`D=2^{a-1}`$, and $`c`$ for complex conjugation. The two reflection fields are
```math
F_a=H_a^{\langle c\rangle},\qquad
             B_a=H_a^{\langle\sigma^{-1}c\rangle}.
```
This note concerns $`F_a`$. For $`a\ge2`$ it has degree $`D`$ and exactly two real places. Indeed an embedding represented by $`\sigma^j`$ is real if and only if $`2j=0\bmod D`$. Use the inclusion in the reals fixed by the chosen $`c`$ as the distinguished embedding. Both $`F_a(i)`$ and $`B_a(i)`$ equal $`H_a`$.

**Arithmetic result.** For every $`a\ge3`$ the algebraic ranks of $`E,A`$ over $`F_a`$ are $`D/2+2,D/2`$, the two torsion groups vanish, and
```math
\boxed{\quad
           \mathrm{Ш}(E/F_a)[2^\infty]=0,\qquad
           \mathrm{Ш}(A/F_a)[2^\infty]\simeq(\mathbb Z/2)^2 .
                                        \quad}                       \tag{1}
```
Each successive restriction on the second group has rank one over $`\mathbb F_2`$. Any two successive restrictions compose to zero. We describe representatives of the classes. The proof uses the arithmetic results of the tower, local norms and the Cassels–Tate pairing. It does not require a leading-term formula.

**Application.** With the leading-term hypotheses of [`dyadic-sieve-replay.md`](dyadic-sieve-replay.md), both analytic ranks agree with the ranks just given. Through the seventh layer the full leading formula for $`A`$ is
```math
\boxed{\qquad \Delta_A(F_a)=\#\mathrm{Ш}(A/F_a)=4\qquad(3\le a\le7).\qquad} \tag{2}
```
Here $`\Delta`$ has the full relative regulator and the period convention of [`dyadic-reflection.md`](dyadic-reflection.md). In particular the case $`a=7`$ has rank 32 and degree 64. For $`E`$ in the same range, $`\Delta_E(F_a)=\Delta_E(\mathbb Q)`$ and restriction identifies the two Tate–Shafarevich groups. Thus there is still a rank-two rational coefficient to determine on this side.

## 1. Integral lifts for conjugation

Put $`M_a=E(H_a)`$ and $`U=E(\mathbb Q)`$. Use the torsion-freeness, vanishing of $`\mathrm{Ш}(E/H_a)[2^\infty]`$, points $`Y_a`$ and integral solutions $`X_a`$ of
```math
(\sigma-1)X_a=Y_a,\quad cY_a=-\sigma Y_a
```
from [`dyadic-tower.md`](dyadic-tower.md). In this section only the completed bases at two are necessary. We describe them using the integral points of [`dyadic-rank-thirty-three-basis.md`](dyadic-rank-thirty-three-basis.md). At level one take
```math
P_1=(0,0),\quad P_2=(1,0),\quad V=(1+i,-1-2i),
      \quad V+cV=P_2,\qquad V-cV=Z .
```
Then $`M_1=\mathbb Z P_1\oplus\mathbb Z V\oplus\mathbb Z cV`$, and $`U`$ has basis $`P_1,P_2`$. The point $`P_1`$ is on the nonidentity real component and $`P_2`$ on the identity component, by the positions of the three roots of $`4x^3+4x^2-8x+1`$. Consequently
```math
(1+c)M_1=2\mathbb Z P_1+\mathbb Z P_2
                              =U\cap E(\mathbb R)^0 .                \tag{3}
```

Put $`W_1=O`$. At $`a\ge2`$ choose $`W_a\in M_a`$ such that
```math
(1-\sigma^{-1})W_a=Y_a,\qquad cW_a=W_a,\qquad
                          W_a\in E(\mathbb R)^0 .                    \tag{4}
```
To do so start with $`\sigma X_a`$. Its difference under $`c-1`$ is fixed by $`\sigma`$ by the two equations on $`X_a,Y_a`$, and lies in $`\mathbb Z Z=(c-1)M_1`$. Subtract a point of $`M_1`$ to make it real. Add $`P_1`$ if needed to place it on the identity component. Changes of this choice belong to (3). At $`a=2`$ one can use $`(P_1+P_2+Y_2)/2`$ up to the real adjustment. Adding $`W_2`$ to the basis of $`M_1`$ gives a basis of $`M_2`$.

For $`a\ge3`$ put $`m=D/4,\ \epsilon_a=\sigma^{2m}`$, writing $`\epsilon_2=\sigma_2`$. By the CM norm relation,
```math
(1+\epsilon_a)W_a=-2W_{a-1}-W_{a-2}+\eta_a,\qquad
              \eta_a\in U .                                         \tag{5}
```
Indeed applying $`1-\sigma^{-1}`$ shows that the difference is in $`M_1`$, and all terms are fixed by $`c`$. We need its class in (3). Apply $`\sigma^m`$ to (5). The left side becomes $`(1+c)\sigma^m W_a`$, as $`\sigma^{-m}=\sigma^m\epsilon_a`$. The result is
```math
(1+c)\sigma^m W_a=-2\epsilon_{a-1}W_{a-1}-W_{a-2}+\eta_a .     \tag{6}
```
The left side lies on the identity real component by connectedness of $`E(\mathbb C)`$. The first term on the right is a double of a real point. The second is on that same identity component by (4). Thus $`\eta_a\in(1+c)M_1`$. In particular $`\epsilon_a W_a`$ is also on the identity real component by (5). The choice of $`W_a`$ works at **both** real places.

## 2. The two cohomology groups

Write
```math
C^0(M)=M^c/(1+c)M,\qquad
          C^1(M)=\ker(1+c)/(1-c)M .
```
These are the two Tate cohomology groups for conjugation, killed by two, and can be computed after completion at two. They have the usual periodic exact sequence. For $`M_2`$ they have bases $`(P_1,W_2)`$ and the empty list, respectively.

At $`a\ge3`$ let $`N_a=M_a/M_{a-1}`$. By §8 of [`dyadic-tower.md`](dyadic-tower.md) its completion at two is
```math
\mathbb Z_2[x]/(x^{2m}+1)\,\overline W_a,\qquad
       x=\sigma,\qquad c(x^j\overline W_a)=x^{-j}\overline W_a .
```
Indeed the change from $`X_a`$ to $`W_a`$ multiplies the generator by a unit. The lines at indices zero and $`m`$ have signs $`+,-`$. The remaining basis vectors are in pairs interchanged up to sign, each spanning a free module for conjugation. Thus the dimensions of both $`C^0(N_a), C^1(N_a)`$ are one, represented by $`W_a,\sigma^m W_a`$ respectively. Each sign has rational rank $`m`$. Adding the dimensions starting with ranks three and one at $`M_2`$ gives the ranks in (1).

The boundary from $`C^0(N_a)`$ is zero by the real lift $`W_a`$. The boundary
```math
C^1(N_a)\longrightarrow C^0(M_{a-1})
```
sends its generator to the class of $`W_{a-2}`$ by (6). At $`a=3`$ this is zero. Starting at $`a=4`$ it removes exactly the indicated basis element at each step. Explicitly the two exact sequences for the induction are
```math
\begin{aligned}
 0&\to C^0(M_{a-1})/\langle W_{a-2}\rangle
            \to C^0(M_a)\to C^0(N_a)\to 0 ,\\
 0&\to C^1(M_{a-1})\to C^1(M_a)
        \to\ker(C^1(N_a)\to C^0(M_{a-1}))\to0 .
\end{aligned}
```
They yield, for every $`a\ge3`$,
```math
C^0(M_a)=\langle P_1,W_{a-1},W_a\rangle_{\mathbb F_2},
            \qquad \dim C^1(M_a)=1,                                 \tag{7}
```
with the three displayed vectors independent. The map $`C^0(M_a)\to C^0(M_{a+1})`$ kills $`W_{a-1}`$, preserves $`P_1,W_a`$ and has no other kernel.

## 3. The local norms

The two-primary groups over $`F_a`$ restrict to zero over $`H_a`$. By inflation-restriction the first therefore injects into $`C^1(M_a)`$, and the second into $`C^0(M_a)`$ since conjugation on $`A(H_a)`$ corresponds to $`-c`$. In each case the image is the subgroup of everywhere locally trivial classes. Both groups are finite and killed by two. The Cassels–Tate pairing on an elliptic curve is alternating and perfect modulo the divisible subgroup, so a finite two-primary subgroup has square order. Hence the first group is zero by (7). This argument needs only finiteness of the two-primary part.

For the second group, the local condition on $`P\in E(F_a)`$ at a nonsplit place is precisely that $`P`$ be a norm from $`E(H_{a,w})`$. It is automatic at split places. At a real place the norms are the whole identity component by connectedness and surjectivity of doubling on that circle. Thus $`P_1`$ is excluded, $`W_a`$ passes by §1, and $`W_{a-1}`$ passes since both embeddings of $`F_a`$ restrict to the distinguished embedding of $`F_{a-1}`$.

Every place above the only bad prime 389 splits, since $`389\equiv1\bmod4`$. At the other odd places the extension is unramified or split. In the nonsplit case the norm on good reduction is onto by Lang's theorem for the connected special fiber and cyclic cohomology of the finite group of points. On the formal group one can halve a point already over the lower field.

It remains to verify surjectivity at two. The tower is totally ramified there. Write $`L/U_0`$ for the quadratic extension of completions at this place. The ramification break of the involution $`c`$ in lower numbering is one. Indeed the whole decomposition group over $`\mathbb Q_2`$ is a totally ramified two-group, so the first lower group is the full group. The quotient acting on $`\mathbb Q_2(i)`$ has upper break one, by its discriminant of valuation two. By compatibility of upper numbering with quotients the groups for upper index greater than one cannot contain $`c`$. The change of numbering fixes one, and lower numbering is compatible with passage to the subgroup. This proves the assertion and the relative different exponent is two.

For $`n\ge1`$ the trace from $`\mathfrak m_L^{2n-1}`$ onto $`\mathfrak m_{U_0}^{n}`$ induces a surjection on the corresponding one-step quotients, since
```math
\operatorname{Tr}(\mathfrak m_L^j)
                     =\mathfrak m_{U_0}^{\lfloor(j+2)/2\rfloor}.
```
This trace-ideal formula follows by testing containment in each power of $`\mathfrak m_{U_0}`$ against the inverse different. In the formal parameter $`-x/y`$ of the given good equation, the quadratic term of the formal group law vanishes because $`a_1=0`$. Hence for a parameter $`z\in\mathfrak m_L^{2n-1}`$ its norm has parameter
```math
z+c z\pmod{\mathfrak m_{U_0}^{n+1}} .
```
Indeed the remaining terms have $`L`$-valuation at least $`3(2n-1)`$ and their sum lies in $`U_0`$, so its $`U_0`$-valuation is at least $`\lceil3(2n-1)/2\rceil\ge n+1`$. Lifting one layer at a time and using completeness makes the norm surjective on formal points. On the common residue group of order five it acts by two, also surjectively.

This proves (1) with explicit basis classes $`W_{a-1},W_a`$ in (7). For $`a=2`$ the first group vanishes because $`C^1(M_2)=0`$ and the second vanishes by the real obstruction on $`P_1`$ and the square-order property. For $`a\ge3`$ restriction is induced by inclusion of point groups, since $`H_a=F_a(i)`$ compatibly. The last assertion of §2 gives the claimed transition maps. In particular the classes are all killed in the union of the tower despite the group having order four at every one of these levels.

## 4. Quartic representatives

For a representative $`P\in E(F_a)`$ of a nonzero class just obtained, write $`u=x(P),\ v=2y(P)+1`$ and $`g(x)=4x^3+4x^2-8x+1`$. A smooth projective model of the following quartic is everywhere locally soluble and has no $`F_a`$-point.
```math
z^2=16\big(g'(u)+2tv\big)-(12u+4-t^2)^2 .                    \tag{8}
```
To see this, intersect $`w^2=g(x)`$ with $`w=t(x-u)-v`$, the line through $`-P`$. After removing the known root the quadratic in $`h=x-u`$ is
```math
4h^2+(12u+4-t^2)h+g'(u)+2tv=0 .
```
Its two points on the cubic are exchanged by $`Q\mapsto P-Q`$. The discriminant double cover in $`t`$ is birational to $`E`$ by taking the square root $`8h+12u+4-t^2`$. The quartic has four distinct geometric branch points, since this involution has four fixed points $`2Q=P`$ and the degree-two line pencil is the quotient. Twisting the sign of this square root by $`H_a/F_a`$ gives (8). Thus the descent on $`E`$ is $`Q\mapsto P-cQ`$, a torsor under the sign twist $`A`$ with precisely the cocycle of §3. The zero and nonzero norm conditions give the asserted solubility statements.

## 5. Leading coefficients and the odd part

For $`X=E`$ or $`A`$, the two products
```math
\operatorname{Res}_{F_a/\mathbb Q}X\times X^{(-2)},\qquad
     \operatorname{Res}_{B_a/\mathbb Q}X\times X^{(2)}
```
are isogenous by a power-of-two isogeny for $`a\ge2`$. Indeed model the two permutation representations on $`\mathbb Z[1/2][x]/(x^D-1)`$ with $`\sigma`$ acting by $`x`$. The action of $`c`$ is $`v(x)\mapsto v(x^{-1})`$ for the first and $`v(x)\mapsto x v(x^{-1})`$ for the second. Multiplication by $`1+x`$ intertwines them. The summand with $`x=-1`$ splits off by its projector with denominator $`D`$. On its complement $`1+x`$ is invertible, since the product of $`1+\zeta`$ over the other $`D`$-th roots is $`D`$. The omitted characters have fields $`\mathbb Q(\sqrt2),\mathbb Q(\sqrt{-2})`$, respectively, by the two quadratic layers. Adding the opposite line on each side and clearing powers of two in the maps and inverses proves the assertion.

By Artin formalism the two products have the same $`L`$-function. The low-corank twists $`E^{(2)},E^{(-2)}`$ have ranks one and zero, leading quotients one and trivial Sha by [`dyadic-base.md`](dyadic-base.md). For $`X=A`$ the two roles are interchanged. This proves the stated analytic ranks from the ranks over $`B_a`$. The isogeny also identifies the odd-primary parts of Sha on the two products. More precisely, for $`3\le a\le7`$ restriction on the $`E`$-side from $`\mathbb Q`$ to $`F_a`$ is an isomorphism on odd-primary groups. Indeed the composite to $`H_a`$ is an isomorphism by [`dyadic-sieve-replay.md`](dyadic-sieve-replay.md) and the preceding layers. Restriction from $`F_a`$ to $`H_a`$ is injective on these groups. Both two-primary groups vanish.

For clarity, the volume calculation works without assuming finiteness of the entire group on the $`E`$-side. Let $`f:P\to Q`$ be the preceding isogeny of products, equipped with the product principal polarizations, $`f^t`$ its transpose and $`i(f)`$ its index on free points. Torsion vanishes. Write $`V_P`$ for the period times component factors, using the standard compatibility with Weil restriction. The local change of variables and finite isogeny Selmer ratio of §5 of [`dyadic-reflection.md`](dyadic-reflection.md), now retaining the Sha kernels in the two Selmer sequences, give
```math
\frac{V_Q}{V_P}
    =\prod_v\frac{\#\operatorname{coker} f_v}{\#\ker f_v}
    =\frac{i(f)\,\#\mathrm{Ш}(P)[f]}{i(f^t)\,\#\mathrm{Ш}(Q)[f^t]} .
```
By height adjunction $`i(f)/i(f^t)=\operatorname{Reg}_P/\operatorname{Reg}_Q`$. The kernels are two-primary. The pairing on the finite two-primary parts is perfect and the maps are adjoint, so the second kernel has the order of the cokernel of the first map on those parts. Thus
```math
\frac{\Delta_X(F_a)}{\Delta_X(B_a)}
           =\frac{\#\mathrm{Ш}(X/F_a)[2^\infty]}{\#\mathrm{Ш}(X/B_a)[2^\infty]} .
```
For $`a\ge3`$ the right side is one for $`E`$ and four for $`A`$. For $`A`$ the full order is finite, and we have for every $`a\ge3`$
```math
\Delta_A(F_a)=4\prod_{j=3}^a J_j^2,\qquad
       \#\mathrm{Ш}(A/F_a)=4\prod_{j=3}^a s_j^2.                           \tag{9}
```
This is the two-primary leading formula in unbounded ranks $`2^{a-2}`$. The equality of these two integers through $`a=7`$ follows from [`dyadic-sieve-replay.md`](dyadic-sieve-replay.md). The higher odd factors remain to be compared.

## 6. Integral bases through the seventh layer

The calculations also determine lifts for bases over the fields $`F_a`$. At level two take $`P_1,P_2,W_2`$ on the positive sign and $`Z`$ on the negative sign. For each step $`3\le a\le7`$ the quotient $`N_a`$ has the power basis on $`\overline W_a`$ integrally by [`dyadic-rank-thirty-three-basis.md`](dyadic-rank-thirty-three-basis.md). Append $`W_a`$ to the positive group, and for $`1\le j<m`$ append
```math
(1+c)\sigma^jW_a\quad\text{to the positive group},\qquad
        (1-c)\sigma^jW_a\quad\text{to the negative group}.
```
There is one more negative column. At $`a=3`$ write $`\eta_3=2uP_1+vP_2`$. By (6) take
```math
\sigma^m W_3+\epsilon_2 W_2-uP_1-vV .
```
At $`a\ge4`$ take $`(1-c)\sigma^m W_a`$. Indeed the first choice has zero norm and projects to the sign generator at index $`m`$. Thereafter an odd coefficient of that generator is impossible by the nonzero boundary in §2, and the displayed difference gives twice the generator. The other columns project to the fixed and exchanged basis elements with the required signs, so this gives all the integral lifts. The negative group identifies with $`A(F_a)`$.

The companion [`dyadic-even-reflection.py`](../checks/dyadic-even-reflection.py) checks the induced norm calculations and integral bases in finite module models. The local argument and the proof for all levels are given above. Explicit quartics at $`a=3`$ appear in [`dyadic-real-quartic.md`](dyadic-real-quartic.md).
