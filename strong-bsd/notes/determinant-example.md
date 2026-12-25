# A nonzero split Heegner moment at conductor 1088

Consider
```math
E:\ y^2=x^3+x^2-25x+39,\qquad p=5,\qquad
 K=\mathbb Q(\sqrt{-151}),\qquad s=11 .
```
For one choice of orientation the first moment below, divided by the modular differential multiplier and evaluated by a normalized local logarithm, is $`4\bmod5`$. The calculation uses an ordinary modular curve in characteristic five and ten Frobenius orbits of length seven. Its finite checks are in the companion script [`heegner-1088.py`](../checks/heegner-1088.py).

**Conditional arithmetic conclusion.** With the finite divisibility argument of [`leading-unit.md`](leading-unit.md) §§1–5 and the acyclic-place observation below, this calculation gives
```math
\dim_{\mathbb F_5}\operatorname{Sel}_5(E/\mathbb Q)=2,\qquad
 \operatorname{rank}E(\mathbb Q)=2,\qquad
 \mathrm{Ш}(E/\mathbb Q)[5^\infty]=0 .
```
The finite divisibility argument is a proposed proof subject to review. The calculation here uses the standard modularity, CM, good reduction and finite-flat results specified below. It does not use the higher-rank unit comparison of that note's §7. The $`5`$-primary conclusion is on the arithmetic side only. It gives no formula for $`L''(E,1)`$.

## 1. Checking the curve

The invariants of this model are
```math
c_4=1216,\qquad c_6=-40960,\qquad \Delta=2^{12}\cdot17.
```
At 17 the reduction is nonsplit multiplicative of type $`I_1`$, since $`-c_6`$ is a nonsquare modulo 17. At 2 the shift $`x=X+1`$ gives
$`y^2=X^3+4X^2-20X+16`$.
In Tate's algorithm the residual cubic for the starred case is $`T(T+1)^2`$. Shifting the double root gives the equation
$`y^2=X^3+10X^2+8X`$
in the new coordinate. On putting $`X=4u,\ y=4v`$, the equation becomes
$`v^2=4u^3+10u^2+2u`$, with double root $`v=0`$ modulo 2. The next test $`v=2w`$ gives $`2w^2=2u^3+5u^2+u`$, with two distinct roots in $`u`$. Thus the type is $`I_2^*`$, with component number 4 and conductor exponent $`12+1-7=6`$. The conductor is $`N=1088=64\cdot17`$.

Direct point counting gives $`a_5=-4,\ a_{11}=-2`$. In particular $`5\nmid\# E(\mathbb F_{11})=14`$. The primes $`2,5,11,17,19,37`$ all split in $`K`$. At 19 and 37 the discriminants of the Frobenius polynomials modulo 5 are 3 and 1 respectively. The first implies irreducibility over $`\mathbb F_5`$. If it were lost over an algebraic closure, the invariant line and its distinct field conjugate would be the only possible eigenlines for the second Frobenius with two distinct eigenvalues. Both its eigenlines are defined over $`\mathbb F_5`$, a contradiction.

For a rank lower bound take $`P=(-1,8)`$, $`Q=(7,16)`$. At 397 the group has order $`414=46\cdot9`$ and
```math
[46]P=(389,58),\qquad [46]Q=(324,131).
```
These points have order three and distinct abscissas, so they span a group of order nine. Multiplication by 46 kills the subgroup of multiples of three because the 3-primary part has exponent three. This proves independence of $`P,Q`$ modulo three over $`\mathbb Q`$. There is no rational 3-torsion by reduction at 5, where the group has order ten.

## 2. The tame character and the point sum

The maximal order of $`K`$ has class number seven by reduced forms. The order $`\mathcal O_{11}=\mathbb Z+11\mathcal O_K`$ of discriminant $`-18271`$ has class number $`7(11-1)=70`$, by the ring class sequence at the split prime 11. We check in §4 that a prime over 2 generates this group. Let $`H`$ be its ring class field over $`K`$. Use the character $`\lambda`$ to $`\mathbb Z/5`$ sending the chosen generator to 1, with the reciprocity convention of §4. Since the maximal order class group has order seven, the restriction to inertia at 11 is surjective. At 5 the Frobenius shifts the labels by 60, so $`\lambda`$ is trivial on the decomposition groups over 5.

The formulation of the finite test in [`leading-unit.md`](leading-unit.md) requires triviality of the tame character at the fixed bad places. Here it suffices that their local complexes be acyclic modulo 5. Indeed, the smooth residue and component orders at 2 are 2 and 4, and at 17 they are 18 and 1. Thus $`E(\mathbb Q_v)[5]=0`$ at both primes, by the pro-$`v`$ formal kernel. Local duality and Euler characteristic give vanishing of all residual cohomology. This persists over every local Artin coefficient ring in the test by minimal cancellation. The central local Kummer module at these primes is also zero. One can therefore take the full condition at both pairs throughout, with acyclic quotient comparisons. The local cup products vanish in scalar degree-two cohomology, as needed for the global primitive. The primitive itself need not vanish locally. For example, $`H^1(\mathbb Q_v,\mu_5)`$ contains the class of a uniformizer. In the obstruction pairing the primitive is cupped with the fresh logarithm, which is zero here. The point class automatically satisfies the local conditions. The fresh test directions can still be made trivial on the entire old support.

Take $`k=m=1`$ in the finite test. Its depth requirement is $`1+\lfloor\log_5(3)\rfloor=1`$, exactly the available order-five character. Choose a CM point $`X_0`$ on $`X_0(N)`$ of conductor 11 with the orientations below. Write $`X_i`$, $`0\le i<70`$, for its orbit in generator order. For a modular parametrization $`\phi`$ based at infinity define
```math
Y=\sum_{i=0}^{69} t_i\,\phi(X_i),\qquad
        t_i\in\{0,1,2,3,4\},\quad t_i\equiv i\bmod5 .
```
This is the first moment. The weights are constant on the kernel of $`\lambda`$, so $`Y`$ is defined over the cyclic degree-five subfield of $`H/K`$. This subfield splits completely at 5. If $`Y`$ were divisible by 5 in $`E(H)`$, it would be divisible there already over that subfield by taking the relative trace of degree 14, prime to 5. Thus a local test over $`\mathbb Q_5`$ suffices.

## 3. An integral logarithmic function on the ordinary locus

Let $`f=\sum a_n q^n`$ be the normalized weight-two eigenform of $`E`$, supplied by modularity. Use the minimal differential $`\omega`$ and a parametrization
```math
\phi^*\omega=c_E f(q)\,dq/q,\qquad v_5(c_E)=0.
```
Here is the good-reduction input for the unit normalization. Start with the optimal elliptic quotient of $`J_0(N)`$. Its connected kernel has good reduction at 5 by the good reduction criterion for abelian varieties, since the Jacobian has good reduction. Use Raynaud's full faithfulness for finite flat group schemes over $`\mathbb Z_5`$ with ramification index $`1<5-1`$. The inclusion of the kernel on 5-torsion extends as a closed immersion. The schematic closure of the generic image is finite flat, and the inverse to the generic identification extends by full faithfulness. The prime-to-five torsion incurs no loss by good reduction. Thus the abelian scheme kernel embeds with injective differential and trivial geometric kernel, and the quotient is the abelian scheme of the optimal elliptic curve. Pullback of its differential is primitive. The Abel–Jacobi map identifies differentials on the smooth modular curve and its Jacobian integrally. The $`q`$-expansion principle and $`a_1=1`$ therefore give a unit multiplier. To reach $`E`$, an isogeny from $`E`$ to the optimal curve can be made prime to 5 by removing factors of $`[5]`$. Indeed irreducibility forces any nonzero kernel on $`E[5]`$ to be the entire plane. The dual prime-to-five isogeny preserves primitivity.

On the ordinary formal curve at 5, let $`V`$ quotient by the canonical connected subgroup of order five, transporting the tame cyclic level. It reduces to Frobenius, and on the Tate parameter it sends $`q`$ to $`q^5`$. The map to $`E`$
```math
\Phi=[5]\phi-[a_5]\phi\circ V+\phi\circ V^2
```
reduces identically to zero by the Frobenius polynomial of $`E/\mathbb F_5`$. Consequently
```math
\mathcal H=\frac{\log_\omega \Phi}{5}
```
is an integral function on that formal region. Indeed the parameter at the origin of $`E`$ is divisible by 5, and the logarithm divided by 5 converges integrally on such parameters. This construction can first be made on an auxiliary fine level and descended, or directly on the ordinary moduli with the invariant map to $`E`$.

At infinity the series of $`\log_\omega\phi`$ is $`c_E\sum a_n q^n/n`$. The recurrence $`a_{5n}=a_5 a_n-5a_{n/5}`$, with nonintegral subscripts giving zero, removes all multiples of five from $`\mathcal H`$. Therefore with $`\theta=q\,d/dq`$,
```math
\overline{\mathcal H}/\overline{c_E}
           =\sum_{5\nmid n}(a_n/n)q^n=\theta^3 f\pmod5 .        \tag{1}
```
In §5 the right side is computed as a rational function of modular coordinates. Equality of expansions identifies that function on the ordinary special fiber by geometric integrality and the $`q`$-expansion principle. This is a good-reduction calculation of the specialization of (9) in the October paper §6.

The CM curves here are ordinary canonical lifts at 5 because the order is maximal at this split prime. The canonical quotient permutes their oriented orbit by the prime over 5. Hence $`t_i`$ is unchanged under $`V`$ and
```math
\sum_i t_i\mathcal H(X_i)
               =\frac{5-a_5+1}{5}\log_\omega Y
               =2\log_\omega Y .                               \tag{2}
```
The logarithm on all points is its additive extension from the formal group. For every $`R\in E(\mathbb Q_5)`$ we have $`[10]R`$ in the formal group, so $`\log_\omega R\in\mathbb Z_5`$. Nonvanishing of (2) modulo 5 rules out $`Y\in5E(\mathbb Q_5)`$.

## 4. A cycle of seventy ordinary reductions

Work over the field
```math
F=\mathbb F_5[T]/(T^7+T^5+2T^4+2T^3+3T^2+2T+2).
```
The polynomial has no linear root and divides $`T^{5^7}-T`$, proving irreducibility since seven is prime. The certificate gives $`b_i\in F`$ by the seven base-five digits of each integer in VERTICES, constant term first. Its curves and roots are
```math
A_i:y^2=x^3+x+b_i,\qquad u_i=2b_i-b_{i+1},
                   \quad i\in\mathbb Z/70 .
```
It checks $`u_i^3+u_i+b_i=0`$. The normalized Vélu quotient by the point $`(u_i,0)`$ has linear coefficient $`1-5(3u_i^2+1)=1`$ and constant coefficient
$`b_i-7(5u_i^3+3u_i+2b_i)=2b_i-u_i=b_{i+1}`$
in characteristic five. The curve discriminants are nonzero. The $`b_i^2`$ are all distinct, hence so are the invariants $`j_i=3/(1-2b_i^2)`$. The certificate verifies $`j_i^5=j_{i+60}`$.

Counting all points gives $`\#A_0(F)=78268`$, of trace $`-142`$. Its Frobenius discriminant is
```math
(-142)^2-4\cdot5^7=-151\cdot44^2 .
```
Thus it is ordinary, and its geometric endomorphism order in $`K`$ has conductor dividing 44. The following justification of the precise order uses ordinary canonical lifting with all endomorphisms and prime-to-five isogenies, and the ideal description of CM elliptic curves.

The 2-isogeny cycle has no immediate reversal, even when repeated, since its vertices have distinct $`j`$-invariants. The composite around a cycle starting at any vertex is an endomorphism $`\alpha`$ of norm $`2^{70}`$ with cyclic kernel, as is every positive power. For the cyclic assertion, in a chain whose composite has cyclic kernel, the image of the initial 2-torsion under the composite is the kernel of the last dual isogeny. A further step makes the kernel noncyclic exactly if it kills this image.

At the split prime 2 write the two coordinates of $`\alpha`$ in $`\mathbb Z_2\times\mathbb Z_2`$. If the order has even conductor, these coordinates are congruent modulo 2 and hence both even. Then $`\alpha^3/2`$ belongs to the order at 2, since the conductor there divides 4, and at every other prime as well. This would make $`\alpha^3`$ kill the full 2-torsion. Therefore the conductor is odd. In the maximal local order at 2 precisely one coordinate is a unit, again by cyclicity. The only possible conductors are now 1 and 11. Each isogeny preserves the order away from 2, so all orders are equal.

The kernel of the composite is the power of one of the two split prime kernels. Thus the successive steps follow the same prime ideal $`\mathfrak a`$ above 2. Conductor one would force a repetition after seven steps by the class number. Hence the conductor is 11. The class of $`\mathfrak a`$ has order 70 and exhausts the ring class group. By CM reciprocity these are the reductions of a single orbit in the indicated order, using the convention for which the ideal acts by quotient. For the level $`2^6`$ take the next six steps starting at the given vertex.

For the level 17 use
```math
\gamma=\frac{338595+5069\sqrt{-18271}}2,\qquad
 N_{K/\mathbb Q}(\gamma)=2^{33}\cdot17 .
```
This element of $`\mathcal O_{11}`$ has odd trace, so all 33 factors above 2 lie over the same prime. Conjugate $`\gamma`$ if necessary. Choosing the prime $`\mathfrak b`$ over 17 opposite the one dividing $`\gamma`$ gives
```math
\mathfrak a^{33}=(\beta)\mathfrak b,\qquad
             \beta=\gamma/17,\qquad
             \beta\bmod5\in\{2,3\}.
```
The last statement holds at either prime above 5. Use $`\mathfrak b`$ for the 17-isogeny. This specifies a compatible cyclic level $`2^6\cdot17`$ over the whole orbit.

Let $`U_d=E_6(d\tau)`$ for $`d\mid N`$, where $`E_6`$ is the normalized Eisenstein series of weight six. Choose an invariant differential at a source vertex with $`E_4=1`$. For the initial differential $`dx/(2y)`$ the invariants are $`c_4=2,\ c_6=b_i`$. Using $`E_4=c_4,\ E_6=-c_6`$ and scaling the differential by an element whose square is $`\sqrt2`$, we get $`U_1(\tau)=\sqrt2\,b_i`$. The normalized isogenies transport this differential with pullback factor one. For $`E_6(d\tau)`$ the Tate convention instead uses pullback factor $`d`$, giving the correction $`d^{-6}`$. In the CM lattice picture the target lattice for $`\mathfrak a^{33}`$ is $`\beta^{-1}`$ times the one for $`\mathfrak b`$. Its normalized invariant of weight six is $`\beta^6`$ times that for $`\mathfrak b`$. Since $`\beta^6=-1\bmod5`$ and $`17^{-6}=-1\bmod5`$, these two signs cancel. Therefore at vertex $`i`$,
```math
U_d(\tau)=(-1)^j\sqrt2\, b_{i+j+33e},
              \qquad d=2^j17^e,\quad e=0,1.                     \tag{3}
```
The script takes indices modulo 70. The normalized quotient actually returns to $`b_0`$ at the end, so this rule also respects the differential. Changing the square root flips all the displayed values together and leaves (1) unchanged.

## 5. The modular-form certificate

Write $`E_2=1-24\sum_{n\ge1}\sigma_1(n)q^n`$ for the weight-two quasimodular series. For the thirteen $`d`$'s
```math
1,2,4,8,16,32,\quad17,34,68,136,272,544,\quad64
```
put $`a=2`$ except at $`d=64`$, where $`a=17`$. Define
```math
B_d=E_2(d\tau)-a E_2(ad\tau).
```
These are genuine weight-two forms on $`\Gamma_0(N)`$. The letters a through m in TERMS denote these thirteen forms in order. Each token starts with a coefficient modulo 5, followed by a product of letters, optionally ending in F for multiplication by $`f`$. Insert enough factors of $`E_4(\tau)`$ to give every term weight eight. The certificate comprises 546 terms. It verifies
```math
P(B)+f\,Q(B)=0\pmod5                          \tag{4}
```
where the terms without F give $`P`$, and the terms with F after removing it give $`Q`$. To find this relation one can row reduce the monomials of weighted degree eight, allowing at most one factor of $`f`$, on their expansions through the Sturm bound. The verifier simply substitutes the given coefficients. It computes the $`a_n`$ from direct point counts and the Hecke recurrence, taking $`a_2=0`$ and $`a_{17}=-1`$. The index is $`1728`$ and the bound $`8\cdot1728/12=1152`$, so the checked expansion proves (4) by Sturm's theorem.

Modulo five, $`E_4=1`$ and $`E_2=E_6`$ on $`q`$-expansions. Thus on the ordinary cover with $`E_4=1`$, the weight-two coordinates are $`B_d=U_d-aU_{ad}`$. This interpretation also follows by multiplying the weight-two forms by $`E_4`$ and comparing weight-six expansions. Ramanujan's differential identity gives
```math
\theta U_d=\frac d2(U_d^2-1)\pmod5.
```
Substituting these equations into three formal derivatives of $`-P/Q`$ computes $`\theta^3 f`$. The result descends to the curve, since reversing the common sign of the $`U_d`$ changes the sign of $`f`$ and of each application of the derivation. On the normalized differential cover the choices differ by fourth roots of unity, hence give exactly these sign choices. The resulting rational function has the expansion (1).

For the truncated calculation take a parameter $`v`$, put $`U_d=\sqrt2\,g_d(v)`$ and $`\theta=\sqrt2\,d/dv`$. Start with (3) divided by $`\sqrt2`$, and use
```math
g_d'(v)=\frac d4(2g_d(v)^2-1)
```
to compute through degree three. All divisions here are by units modulo 5. If $`P_0=P(B)`$ and $`Q_0=Q(B)/\sqrt2`$ after substitution, take the coefficient of $`v^3`$ in $`-P_0/Q_0`$ and multiply by $`2\cdot3!=2\bmod5`$. All ten representative denominators are nonzero. By Frobenius the others are nonzero too.

The resulting traces from $`F`$ to $`\mathbb F_5`$, indexed by $`0,\ldots,9`$, are
```math
0,\ 4,\ 1,\ 3,\ 2,\ 1,\ 2,\ 0,\ 4,\ 3 .
```
They sum to zero and their first moment is four. Since $`i\mapsto i+60`$ has exactly these ten orbits and preserves $`t_i`$, equations (1)–(2) give
```math
2\log_\omega Y/c_E\equiv4\pmod5.
```
This proves the required nondivisibility under the stated modular and CM inputs.

## 6. Consequence and checks

For $`k=m=1`$ this nonzero test forces odd total residual Selmer dimension and $`\nu(1)=0`$ in (1) of the finite test. Consequently each of the plus and minus dimensions is at most two. The two independent rational points force the plus dimension to be exactly two, and odd total dimension then gives minus dimension one. Restriction to $`K`$ identifies the plus Selmer group with the rational one because 2 is invertible modulo 5. The rational Kummer sequence gives the asserted rank and trivial $`5`$-primary Sha.

Run the companion script with Python 3.10 or later and assertions enabled. It uses only the standard library. It checks the stated reductions of the rational points, residual discriminants, the weight-eight congruence, irreducibility of the finite field polynomial, the seventy successive normalized isogenies, the trace by exhaustive point count, the class number calculation, the norm identity, and the ten modular values after field trace. It does not check the cohomological proof of the finite test, the modularity and CM inputs, or the use of finite-flat full faithfulness.
