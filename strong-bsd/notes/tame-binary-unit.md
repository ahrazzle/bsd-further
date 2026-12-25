# Filling in the exceptional quadratic twist

This note strengthens [`tame-binary.md`](tame-binary.md) in three respects. No equality of ideals is required at the exceptional twist. Away from that twist one may ignore the prime above 11. One gets an exact multiplicative expression in the other ratios, retaining the roots of unity and in particular all principal-unit information. The price for the elementary argument is a spacing hypothesis on the available families. Section 5 gives an alternative with a quantitative logarithm input.

## 1. Statement

Fix $`p=11`$ and $`a\ge1`$. Take $`K=\mathbb Q(\zeta_{p^a})`$ or $`K=\mathbb Q`$, with integers $`O`$. Write $`\pi=\zeta_{p^a}-1`$ or $`\pi=p`$, respectively. Put
```math
\mathcal U=O[1/p]^\times,\qquad
        H_n=\mathbb F_2^n,\qquad V_n=H_n^\vee .
```
For a strictly increasing unbounded sequence $`n_j`$ take $`X_n,Y_n\in O[H_n]`$, $`n=n_j`$. Use $`t\in V_n`$ also as a character by $`g\mapsto(-1)^{t(g)}`$. Assume the following conditions.

1. The absolute logarithmic heights of all coefficients are $`O((1+n)^A)`$ for a fixed $`A`$.
2. Both augmentations are nonzero and their valuations above 2 are at most a fixed integer $`d`$, with $`v(2)=1`$. The ratio $`u_*=X_n(0)/Y_n(0)\in K^\times`$ is independent of $`n`$ and a unit above 2.
3. Whenever $`t\ne0`$ and both evaluations are nonzero, $`u_n(t)=X_n(t)/Y_n(t)`$ belongs to $`\mathcal U`$. Thus their principal ideals need agree only away from $`p`$, and only off the exceptional twist.

For $`d>0`$ put
```math
D=4(d+1),\qquad B=2^{D-2},\qquad \delta=1/(B+1).
```
For $`d=0`$ take $`\delta=1`$. Suppose
```math
\log n_{j+1}=o(n_j^\delta).                 \tag{1}
```
In particular one may use all sufficiently large dimensions or dimensions growing by any fixed polynomial bound.

**Proposition.** Then $`u_*\in\mathcal U`$, with the exact product description in §4. Let $`J`$ be any abelian group and $`\rho:\mathcal U\to J`$ any homomorphism. If for each $`n`$ the images $`\rho(u_n(t))`$ in condition 3 all equal $`c_n`$, then
```math
\rho(u_*)=c_n
                          \quad\text{for all large } n.             \tag{2}
```
In particular, at any fixed $`h\ge1`$ one can take
```math
\rho(u)=\left(\pi^{-v_\pi(u)}u\bmod\pi^h\right)
                                    \ \in (O/\pi^h)^\times.
```
The hypotheses at different $`h`$ need not hold on the same families. If the nonexceptional ratios are actual units of $`O`$, the same is true of $`u_*`$ by applying (2) to $`v_\pi`$.

## 2. The fixed unit lattice

Use the additive lattice $`\Lambda=\mathcal U/\mu(K)`$ with a fixed integral basis, represented by $`\epsilon_1,\ldots,\epsilon_l`$, and Euclidean norm in that basis. Denote the class of $`u`$ by $`\ell(u)`$. For the logarithmic height $`h(u)`$ one has
```math
\|\ell(u)\|\ll_K h(u).
```
Indeed $`v_\pi(u)`$ is bounded by a constant times the height by the product formula and the unique prime above $`p`$. After removing that power of $`\pi`$ use the archimedean regulator on the remaining ordinary unit.

Write $`\mathcal O_2=O\otimes\mathbb Z_2`$. Use the logarithm on dyadic units with torsion sent to zero, and put
```math
L(b)=\sum_i b_i\log_2\epsilon_i,\qquad
                          b\in\Lambda\otimes\mathbb Z_2.
```
There is a constant $`b_0`$ depending only on this basis such that
```math
L(b)\in2^k\mathcal O_2
                  \quad\Longrightarrow\quad
                              b\in2^{k-b_0}(\Lambda\otimes\mathbb Z_2).
                                                                    \tag{3}
```
For ordinary units this follows by Leopoldt's theorem at 2 for the abelian field $`K`$, inverting a fixed full-rank minor. The one extra generator $`\pi`$ is independent of those columns since the trace of its logarithm is $`\log_2 p\ne0`$ while ordinary units have trace zero. This proves (3) for the enlarged lattice.

## 3. Controlling sums of the nonexceptional units

For $`d>0`$ use the subspace construction of [`tame-binary.md`](tame-binary.md) §2. There is a subspace of dimension at least $`c n^\delta`$ on which both evaluations are congruent to their augmentations modulo $`2^D O`$, for some fixed $`c>0`$. Thus they are nonzero on the whole subspace. Use any further subspace $`V`$ of dimension $`r`$ there. The logarithm calculation of §3 of that note gives
```math
\log_2 u_*+\sum_{t\in V\setminus\{0\}}
                  (-1)^{g(t)}\log_2 u_n(t)
                           \in 2^{\lfloor3r/4\rfloor}\mathcal O_2
                       \qquad (g\in V^\vee).                        \tag{4}
```
Only the dyadic unit condition is used at zero. In detail, in the multilinear expansion of each ratio to its augmentation minus one, the coefficient of a nonempty monomial of degree $`k`$ has valuation at least $`\max(D,k)-d\ge1+3k/4`$. This bound persists in the logarithm by expanding the powers and using $`v_2(j)\le j-1`$ at the $`j`$-th power. The unnormalized character sum of such a monomial is divisible by $`2^{r-k}`$. These estimates give (4).

When $`d=0`$ both original elements are units over $`\mathcal O_2[H_n]`$, since the augmentation is a unit and the residue group ring is local. Let their quotient be $`U`$ there. The constant and the $`n`$ linear coefficients of $`U(t)\bmod4`$ are the only ones that can survive, since every term of degree at least two has a factor four. Consequently there is a subspace of codimension at most $`[K:\mathbb Q]`$ on which $`U(t)\equiv U(0)\bmod4`$. All evaluations everywhere are dyadic units. On this subspace and any further $`V`$, (4) holds even with $`2^r`$ in place of $`2^{\lfloor3r/4\rfloor}`$. In fact $`(U/U(0))^2\equiv1\bmod2`$ by Frobenius and exponent two of $`H_n`$. Thus
```math
\log_2 U(0)+\tfrac12\log((U/U(0))^2)\in\mathcal O_2[H_n].
```
Evaluation gives the required logarithms, and the sum over $`V`$ is divisible by $`2^r`$ by orthogonality.

In both cases the values on $`V`$ agree modulo 4 with $`u_*`$, and $`r`$ can be any positive integer through $`R_n=\lfloor c n^\delta\rfloor`$, decreasing the constant $`c>0`$ if necessary. Put
```math
b_g=-\sum_{t\in V\setminus\{0\}}
                           (-1)^{g(t)}\,\ell(u_n(t))\in\Lambda .
```
For some nonzero $`g`$,
```math
\|b_g\|\le C\, 2^{r/2}(1+n)^{A'}
                                                                    \tag{5}
```
with fixed $`C,A'`$. Indeed the height of each evaluated ratio is polynomial in $`n`$, by the coefficient bound, the fixed field and the sum of at most $`2^n`$ terms per evaluation. Apply Parseval to the lattice coordinates, using value zero at the exceptional point. The mean squared norm of $`b_g`$ over $`g`$ equals the sum of the squared norms over the nonzero $`t`$. Dropping $`g=0`$ costs at most a factor two in the mean square. Denote one nonzero choice satisfying (5) by $`b_{n,r}`$. Equation (4) says
```math
\log_2u_* - L(b_{n,r})\in
                             2^{\lfloor3r/4\rfloor}\mathcal O_2 .      \tag{6}
```

## 4. Stabilization and exact products

By (3) and (6), $`b_{n,r+1}-b_{n,r}`$ is divisible in the integral lattice by $`2^{\lfloor3r/4\rfloor-b_0}`$. This exceeds its Euclidean length by (5) as soon as $`r\ge C_1\log(2+n)`$ for a sufficiently large fixed $`C_1`$. Thus for
```math
\lceil C_1\log(2+n)\rceil\le r\le R_n
```
the choices agree, independently also of the chosen subspaces. In particular $`b_n=b_{n,R_n}`$ has norm bounded by a fixed polynomial in $`n`$, using (5) at the lower endpoint.

Now compare $`b_{n_j}`$ and $`b_{n_{j+1}}`$. Their difference is divisible by $`2^{\lfloor3R_{n_j}/4\rfloor-b_0}`$, whereas its length is at most a polynomial in $`n_{j+1}`$. Condition (1) proves equality for all large $`j`$. In fact if the common polynomial bound is $`C_2(1+n)^{A''}`$ it suffices that
```math
\limsup_j
                  \frac{A''\log_2(1+n_{j+1})}{R_{n_j}}<\frac34.
```
For $`d=0`$ one can replace $`3/4`$ here by $`1`$, using the stronger (4) in that case. Unbounded dimensions alone would not justify this comparison.

The fixed value $`b`$ therefore has $`L(b)=\log_2 u_*`$ by (6). It follows that $`u_*\prod_i\epsilon_i^{-b_i}`$ is torsion, since the logarithm of a dyadic unit has torsion kernel and the embedding is injective. This proves $`u_*\in\mathcal U`$ and $`\ell(u_*)=b`$.

In the subspaces $`V`$ of dimension $`r=R_n`$ from §3 we consequently have the exact identity
```math
\boxed{\quad
                u_*=\prod_{0\ne t\in V} u_n(t)^{-(-1)^{g(t)}} .
                     \quad}                                         \tag{7}
```
It holds for all but a proportion $`O((1+n)^{2A'} 2^{-r/2})`$ of the nonzero labels $`g\in V^\vee`$. Indeed (4) and (3) give
$`b_g-b\in2^{\lfloor3r/4\rfloor-b_0}\Lambda`$
for every $`g`$. The same Parseval bound that proves (5) gives the indicated proportion of unequal values. For any nonzero $`g`$ giving equality, the right hand side of (7) agrees with $`u_*`$ modulo roots of unity. The exponents sum to one and all the ratios are congruent to $`u_*`$ modulo 4 at the dyadic places. Thus the remaining root is one, since $`1+4\mathcal O_2`$ is torsion-free. This proves (7), and (2) follows by applying $`\rho`$.

## 5. Alternative arithmetic input for arbitrary spacings

There is another way to finish if one imports a quantitative estimate for $`2`$-adic linear forms in logarithms. We state the extra input explicitly. In the fixed-algebraic-number case of the $`p`$-adic logarithmic forms bounds of K. Yu, take fixed algebraic dyadic units $`\alpha_i`$ in a fixed number field, at a fixed dyadic place. The estimate used is
```math
v_2\left(\prod_i\alpha_i^{b_i}-1\right)
                  \ll_{\{\alpha_i\}}\log(2+\max_i |b_i|)
```
for integers $`b_i`$ when the product differs from one. No uniformity in the algebraic numbers is needed here. This quantitative input is separate from the proof with (1).

The within-dimension comparison of §4 still gives a polynomial bound on $`b_n`$ for arbitrary unbounded $`n`$. Put $`\gamma_n=u_*\prod_i\epsilon_i^{-b_{n,i}}`$. Take a fixed integer $`s>0`$ killing the units modulo 4 at the chosen place. Then $`\gamma_n^s\in1+4\mathcal O_v`$, and (6) gives
```math
v_2(\gamma_n^s-1)
                   =v_2(\log_2\gamma_n^s)\ge\lfloor 3R_n/4\rfloor
```
if $`\gamma_n^s\ne1`$. Apply the input to the fixed $`u_*,\epsilon_i`$, including exponent $`s`$ at $`u_*`$. It bounds the left side by $`O(\log(2+n))`$, a contradiction for all large available $`n`$. Hence $`\gamma_n`$ is torsion. The remainder of §4 applies without any spacing condition.

## 6. What norm families give

For a fixed finite collection of quadratic-twist comparisons one can take products of the coefficient-field norms in the group ring. Concretely, for $`X_n\in O[H_n]`$ the product of all coefficient conjugates belongs to $`\mathbb Z[H_n]`$ and evaluates at $`t`$ to $`N_{K/\mathbb Q}(X_n(t))`$. For finitely many fixed fields and factors the coefficient height bound stays polynomial, since a convolution of a fixed number of group-ring elements sums at most $`2^{O(n)}`$ terms per coefficient. Dyadic augmentation valuations add with local degrees.

Suppose the two resulting rational families have a fixed exceptional ratio $`v_*`$, dyadic valuations as in §1, and equal valuations at all primes other than 11 on their common nonzero evaluations off zero. Apply the rational case directly. It gives
```math
v_*\in\{\pm 11^j:j\in\mathbb Z\}
```
and the sign is positive if the other ratios are positive. In particular, if $`v_*`$ also has known 11-valuation zero and the signs are positive, it equals one. No equality of the individual cyclotomic principal ideals is required for this **norm** conclusion. The example of [`tame-binary.md`](tame-binary.md) §6 still excludes inference of a particular character residue from norm comparisons alone.

One may apply this observation to an analytic real-orbit product and a proposed arithmetic product. For the exceptional norm target of [`tame-blocks.md`](tame-blocks.md) (7), fix $`F`$ and the precision $`\rho`$ there. If an arithmetic construction gives these two rational families with positive ratios off zero, with $`v_{11}(v_*)=0`$ and with $`v_*`$ agreeing modulo $`11^\rho`$ with the right hand side there, it follows that $`c_{11}\equiv2\bmod11^\rho`$. Only the rational norms away from 11 must agree off zero. The determinant of [`tame-blocks.md`](tame-blocks.md) §6, however, is a based $`11`$-adic determinant. Replacing it by a positive rational number with the same valuation does not ensure this congruence. Nor do pointwise rational rank-zero formulas supply an integral arithmetic family over the quadratic group. Both requirements remain substantive.

## 7. Many auxiliary twists at conductor 23

Here is an application that requires no postulated arithmetic group-ring family. Use the $`n`$ triples $`D_i`$ of [`tame-triples.md`](tame-triples.md) §6 and their $`2^n`$ even quadratic characters $`\eta`$, including the trivial one. Fix the field $`F`$ of degree 11 at conductor 23 and an order-11 character $`\chi`$ cutting it out. All the new primes are inert in $`F`$. Write
```math
K=\mathbb Q(\zeta_{11}),\qquad
     C_{\chi\eta}=\tau(\bar\chi\eta)L(E,\chi\eta,1)/\Omega_E
```
with primitive conductors and the **full** real period. Use the verified finite inputs and the rational rank-zero formula specified in [`tame-triples.md`](tame-triples.md). In particular the half-symbol $`C_\chi`$ has norm $`11^2`$, all the $`C_{\chi\eta}`$ are dyadic units and every nontrivial $`\eta`$ gives a rank-zero rational quadratic twist with the exact rational formula under those inputs.

**Claim.** At least $`\gg 2^n/(1+n)^4`$ nonempty subproducts $`D`$, with character $`\eta`$, satisfy at least one of
```math
\begin{aligned}
        &11^2\mid\#\mathrm{Ш}(E^D/\mathbb Q),\\
        &(C_{\chi\eta})\text{ is not invariant under }
                                      \operatorname{Gal}(K/\mathbb Q).
  \end{aligned}                                                     \tag{8}
```
In the second case some rational prime $`l\equiv\pm1\bmod 11`$ divides the real-orbit norm of the phase-adjusted half-symbol, and the valuations over $`l`$ in the real field are not all equal. This asserts a divisibility of the relative analytic factor. It does not assert a lower bound on the corresponding Sha over $`F`$.

### Removing the imprimitive ideal factors

Let $`X\in O[H_n]`$ be the simultaneous imprimitive half-symbol from [`tame-triples.md`](tame-triples.md) §6. Its value at $`\eta`$ is $`C_{\chi\eta}`$ times
```math
\prod_{q\mid\prod D_i,\ q\nmid D}
                    (a_q-\eta(q)\delta_q),\qquad
                     \delta_q=\chi(q)+\chi(q)^{-1}.
```
The $`\delta_q`$ are global units. Indeed $`\chi(q)`$ is nontrivial of order 11 and $`\Phi_{11}(-1)=1`$, so $`1+\chi(q)^2`$ is a unit. Write $`s_i`$ for the generator of the $`i`$-th binary coordinate. For $`q\mid D_i`$ choose $`s(q)\in H_n`$ whose evaluation at $`\eta`$ is the value at $`q`$ of the subproduct omitting coordinate $`i`$. Put
```math
Z_q=1-\frac{a_q}{2\delta_q}(1+[s_i])[s(q)].
```
These elements are integral since the traces are even, and they are units over $`\mathcal O_2[H_n]`$ since their augmentations are dyadic units. At characters containing $`D_i`$ the evaluation is one. At characters omitting it the evaluation is $`1-a_q\eta(q)/\delta_q`$, giving exactly the imprimitive factor divided by $`-\eta(q)\delta_q`$.

It follows that the dyadically integral group-ring element
```math
Y=X\prod_q Z_q^{-1}
```
has evaluations
```math
y_\eta=C_{\chi\eta}\prod_{q\mid\prod D_i,\ q\nmid D}
                                              (-\eta(q)\delta_q).     \tag{9}
```
In fact $`Y\in O[H_n]`$, since the evaluations are algebraic integers and inverse Fourier transformation has only powers of two in its denominator. Their heights are $`O((1+n)^2)`$, by the logarithmic conductor bound, the fixed-level modular path bound and at most $`3n`$ extra factors from a fixed list of units up to sign. In particular (9) retains the **primitive** ideals. Omitting the $`Z_q`$ correction would instead test ideals with potentially noninvariant Euler factors.

### The Fourier bound on an avoiding subspace

Call the nonzero twists satisfying (8) exceptional. Take a binary subspace $`V`$ of dimension $`r`$ containing none of them. Put $`\sigma\zeta_{11}=\zeta_{11}^2`$, a generator of the cyclotomic Galois group, and
```math
u_\eta=y_\eta/\sigma y_\eta .
```
All these ratios on $`V`$ are global units. At the origin the norm $`11^2`$ gives the ideal $`(\pi)^2`$ for $`C_\chi`$. Since $`\sigma\pi/\pi\equiv2\bmod\pi`$, we have
$`u_0\equiv2^{-2}\bmod\pi`$.
At every other point of $`V`$ the ratio is $`1\bmod\pi`$. To see the latter, reduction of the primitive half-symbol drops $`\chi`$, giving
```math
C_{\chi\eta}\equiv
               (a_{23}-2\eta(23))\,L(E^D,1)/\Omega_{E^D}
                                                     \pmod\pi .
```
Here $`a_{23}=-8`$ and both possible Euler factors are nonzero modulo 11. The point torsion and component orders in the rational rank-zero formula are powers of two. Since the finite primary group has square order, failure of the first alternative of (8) makes this rational value an 11-unit. The extra factors in (9) are units as well.

The ratio $`Y/\sigma Y`$ belongs to $`\mathcal O_2[H_n]^\times`$, because the dyadic augmentation is a unit. The stronger logarithm estimate of §3 therefore applies on the **whole** $`V`$. In the lattice of ordinary units modulo roots of unity set
```math
A_g=2^{-r}\sum_{\eta\in V}(-1)^{g(\eta)}\ell(u_\eta)
               \qquad (g\in V^\vee).
```
Equation (3) implies $`A_g\in2^{-b_0}\Lambda`$ with a fixed $`b_0`$, taking here the ordinary unit lattice. Every $`A_g`$ is nonzero. Indeed reduction modulo $`\pi`$ gives a homomorphism to
$`\mathbb F_{11}^\times/\{\pm1\}`$ of order five, killing the roots of unity. Its value on $`2^r A_g`$ is the same nonidentity class of $`2^{-2}`$ for every $`g`$, by the single exceptional value at the origin. Consequently
```math
2^{r-2b_0}\ \le\ \sum_g\|A_g\|^2
                =2^{-r}\sum_{\eta\in V}\|\ell(u_\eta)\|^2
                \ \ll\ (1+n)^4.                                    \tag{10}
```
In particular every subspace of size larger than $`C(1+n)^4`$ contains an exceptional twist for a fixed $`C`$.

Choose $`r`$ minimal with $`2^r>C(1+n)^4`$, for $`n`$ large enough that $`r\le n`$. In a uniformly random $`r`$-subspace each particular nonzero vector occurs with probability $`(2^r-1)/(2^n-1)`$. The expected number of exceptional twists must be at least one by (10), proving the claim.

Finally the real phase adjustment of [`tame-triples.md`](tame-triples.md) §7 multiplies $`C_{\chi\eta}`$ by a root of unity. In its degree-five real field every unramified rational prime is inert or split completely, and 11 is totally ramified. Invariance of every valuation over each split prime would make the real ideal invariant and hence also its extension to $`K`$. Thus noninvariance requires a split prime with unequal valuations. Such primes satisfy $`l\equiv\pm1\bmod11`$, as stated.

## 8. A shorter conductor bound at a prescribed dyadic precision

The same removal of imprimitive factors works for all six pairs in [`tame-triples.md`](tame-triples.md) §6, with their own odd prime $`p_F\in\{3,5,11\}`$ in place of 11. Indeed each new prime is inert in each field, $`\Phi_{p_F}(-1)=1`$, and the half-symbol has dyadic unit augmentation. In each case multiply the resulting $`Y`$ by the fixed root $`z`$ of [`tame-triples.md`](tame-triples.md) §7 to make all evaluations real. The factors $`-\eta(q)\delta_q`$ in (9) are real units. Taking the coefficient conjugates over the maximal real subfield and multiplying in the group ring therefore gives
```math
R_F\in\mathbb Z[H_n],\qquad
                 R_F(t)=\pm m_F(t),\qquad R_F(0)=\pm p_F .
```
Here $`m_F(t)`$ is the positive real-orbit norm at the **primitive** conductor. To see integrality over the real field before taking the norm, use inverse Fourier transformation of the real evaluations and the integrality of $`Y`$ already proved. The signs can vary and are harmless in what follows.

For any $`h\ge3`$, $`r\ge1`$ one can choose $`r`$ pairwise coprime discriminants as in [`tame-triples.md`](tame-triples.md) with total logarithmic conductor
```math
O(n^2),\qquad
   n=7r+6\sum_{j=0}^{h-2}\binom{r}{j+1}(2^{h-j-1}-1)
                             =O_h(r^{h-1}),                         \tag{11}
```
such that for all nonempty subproducts and simultaneously for the six fields,
```math
\eta(q_0)=1,\qquad m_F(\eta)\equiv\pm p_F
                                                       \pmod {2^h}.  \tag{12}
```
The constant in $`O(n^2)`$ uses just the original prime selection for the six fields. In particular the logarithmic bound at fixed $`h`$ is $`O_h(r^{2h-2})`$.

To prove this start with $`n`$ triples. For $`v\in V_n`$ put $`\Delta_v R(t)=R(t+v)-R(t)`$. Suppose $`s`$ vectors $`v_1,\ldots,v_s`$ on disjoint supports already give $`R_F(t)\equiv R_F(0)\bmod2^h`$ on their span for every $`F`$. Seek a new vector $`x`$ on fresh coordinates. Writing $`R_F=\sum_g c_g[g]`$, constancy on the enlarged span is equivalent to
```math
\Delta_x\prod_{i\in I}\Delta_{v_i}R_F(0)
        =(-2)^{j+1}
            \sum_{\substack{g:v_i(g)=1\\\text{for all }i\in I}}
                       c_g\, x(g)\ \equiv0\pmod {2^h}
            \qquad (I\subseteq\{1,\ldots,s\},\ j=|I|).             \tag{13}
```
This follows by expanding products of the translation operators $`1+\Delta_{v_i}`$ and by the formula for a difference on each character. For $`j\ge h-1`$ the congruence is automatic.

For a fixed smaller $`I`$, the sum of bits in (13) must be zero modulo $`2^{h-j-1}`$. The bit-polynomial argument of [`tame-binary.md`](tame-binary.md) §2 imposes this by equations vanishing at zero of total degree at most $`2^{h-j-1}-1`$. In fact digit $`k`$ costs at most $`2^k`$, since each $`x(g)`$ is linear as a binary form. Include six more linear equations fixing the signs at the six conductors. Chevalley–Warning now produces a nonzero $`x`$ using
```math
7+6\sum_{j=0}^{h-2}\binom{s}{j}(2^{h-j-1}-1)
```
fresh coordinates. Summing this expression from $`s=0`$ to $`r-1`$ gives (11). The disjoint supports give coprimality and the constancy proves (12).

In particular the argument of §7 also applies inside these selected $`r`$ generators. Their total logarithmic conductor is $`O_h(r^{2h-2})`$, so the number of their nonempty products satisfying (8) is at least $`\gg_h 2^r/(1+r)^{4h-4}`$ as $`r`$ grows. In (10) one uses $`O_h(r^{4h-4})`$ on the right, by the new height bound. This gives the dichotomy (8) together with all six simultaneous dyadic constraints.
