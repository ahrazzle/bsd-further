# Passing from quadratic twists to the trivial twist

Fix an odd prime $`p`$, put $`K=\mathbb Q(\zeta_p)`$, $`O=\mathbb Z[\zeta_p]`$, $`\pi=\zeta_p-1`$, and let $`C`$ be any subgroup of $`\mathbb F_p^\times`$ including the possibility $`C=\{1\}`$. We prove a conditional implication for integral families over elementary abelian **two**-groups. The quotient of the two families need not belong to the group ring. The proof uses Leopoldt's theorem at 2 for the abelian field $`K`$.

## 1. Statement

Write $`H_n=\mathbb F_2^n`$, $`V_n=H_n^\vee`$, and evaluate elements of $`O[H_n]`$ at $`[g]\mapsto(-1)^{\eta(g)}`$ for $`\eta\in V_n`$. Let $`X_n,Y_n\in O[H_n]`$ be given for arbitrarily large $`n`$. Assume the following.

1. The absolute logarithmic Weil heights of their coefficients are $`O((1+n)^A)`$ for a fixed $`A`$.
2. Their augmentations $`X_n(0),Y_n(0)`$ are nonzero and have valuations at every prime above 2 bounded by a fixed integer $`d`$, normalizing $`v(2)=1`$.
3. At every $`\eta`$ for which both evaluations are nonzero, their principal ideals in $`O`$ agree. Write
   $`u(\eta)=X_n(\eta)/Y_n(\eta)\in O^\times`$ there.
4. At the nonzero $`\eta`$ in condition 3 the residues of all $`u(\eta)`$ modulo $`\pi`$ belong to a single coset $`a_n C`$.

**Proposition.** For all sufficiently large $`n`$,
```math
u(0)\bmod\pi\ \in a_n C .                  \tag{1}
```
No compatibility as $`n`$ varies is needed. In particular one can compare a fixed exceptional value to a family of auxiliary quadratic twists, provided the hypotheses hold. Condition 2 allows a bounded loss of integrality in taking the quotient. Condition 3 concerns equality of ideals in the cyclotomic field and is stronger than equality of their absolute norms.

## 2. Restricting the character space

Fix $`D=4(d+1)`$. There is a subspace $`V\subseteq V_n`$ of dimension $`r\gg n^\delta`$, with $`\delta>0`$ depending only on the fixed data, on which
```math
X_n(\eta)\equiv X_n(0),\qquad
         Y_n(\eta)\equiv Y_n(0)\pmod {2^D O}.                       \tag{2}
```
In particular neither evaluation vanishes anywhere on $`V`$.

Here are the details. Use an integral basis of $`O`$. For a coordinate of either family the difference from the augmentation is
```math
-2\sum_g c_g\,\eta(g)
```
with integer $`c_g`$ and $`\eta(g)`$ represented by $`0,1`$. Replace $`c_g`$ by their least nonnegative residues $`e_g\bmod 2^{D-1}`$. For $`0\le j\le D-2`$, the $`j`$-th binary digit of $`\sum_g e_g\eta(g)`$ is the coefficient of $`z^{2^j}`$ over $`\mathbb F_2`$ in
```math
\prod_g\left(1+\eta(g)((1+z)^{e_g}-1)\right).
```
This follows by writing the exponent in binary and using $`(1+z)^{2^i}=1+z^{2^i}`$. The digit is a polynomial in $`\eta`$ of degree at most $`2^j`$. Thus (2) amounts to the simultaneous vanishing of a fixed number $`L`$ of polynomials of degrees at most $`B=2^{D-2}`$, all zero at the origin.

For completeness, extend a common zero subspace with basis $`v_1,\ldots,v_s`$. Take $`x`$ in a complementary subspace, and for every polynomial $`P`$ impose that the squarefree coefficients in $`t_1,\ldots,t_s`$ of
```math
P(x+\textstyle\sum_i t_i v_i)
```
vanish, reducing by $`t_i^2=t_i`$. These are equations on $`x`$ of degree at most $`B`$, with the zero solution. Their total sum of degrees is at most $`LB\sum_{i=0}^B\binom{s}{i}`$. As long as this is less than $`n-s`$, Chevalley–Warning makes the solution count even, so a nonzero solution exists. This extends the subspace by one dimension and proves the asserted power bound, for instance with $`\delta=1/(B+1)`$.

## 3. Denominators of the unit logarithms

Choose binary coordinates $`t_i`$ on $`V`$. A function on $`V`$ has a unique multilinear expansion in $`t^S=\prod_{i\in S}t_i`$, by integral finite differences. For every embedding $`K\hookrightarrow\overline{\mathbb Q}_2`$ write $`v`$ for the corresponding valuation. In the expansion
```math
\frac{X_n(t)}{X_n(0)}-1
                   =\sum_{\varnothing\ne S} c_S t^S
```
we have
```math
v(c_S)\ge\max(D,|S|)-d\ge1+\tfrac34|S| .
```
Indeed (2) gives the first bound $`D-d`$ by finite differences. The character $`(-1)^{\eta(g)}`$ on $`V`$ expands as a product of $`1-2t_i`$ over a subset of indices, giving the other bound $`|S|-d`$ before taking the maximum. Both bounds hold for $`Y_n`$ as well.

Take the $`2`$-adic logarithm on units, with torsion mapped to zero. In the expansion of $`\log_2 (u(t)/u(0))`$, every coefficient at $`S\ne\varnothing`$ still has valuation at least $`1+\tfrac34|S|`$. To see this take the difference of the two logarithm series. A product of $`j`$ coefficients producing $`t^S`$ after reduction by $`t_i^2=t_i`$ has valuation at least $`j+\tfrac34|S|`$, since the union of the index sets is $`S`$. Division by $`j`$ loses at most $`j-1`$, and the series converge.

Put $`m=2^r`$, write $`V^\vee`$ for the dual of the chosen subspace, and use the normalized Fourier transform
```math
\widehat f(g)=\frac1m\sum_{t\in V} f(t)(-1)^{g(t)}.
```
Every coefficient of $`\widehat{t^S}`$ belongs to $`2^{-|S|}\mathbb Z`$, since the sum over each coordinate factors separately. Thus all Fourier coefficients of $`\log_2 u(t)`$ have valuation at least $`-r/4`$, including the constant term because the logarithm of the dyadic unit $`u(0)`$ is integral at each embedding. Here 2 is unramified in $`K`$, and after dividing out a root of unity a local unit belongs to $`1+2O_v`$.

Let $`L_K=O^\times/\mu(K)`$, written additively in a fixed integral basis with representatives $`\epsilon_j`$. Put $`\ell(t)=[u(t)]\in L_K`$ and $`A_g=\widehat\ell(g)\in L_K\otimes\mathbb Z[1/2]`$. The logarithms just considered are the linear combinations of the coordinates of $`A_g`$ given by the rows
```math
(\log_2 \sigma\epsilon_j)_j
                    \qquad(\sigma:K\hookrightarrow\overline{\mathbb Q}_2).
```
Leopoldt's theorem for abelian fields gives full column rank. Invert a fixed full-rank minor. Since the only denominators of $`A_g`$ are powers of 2 we obtain
```math
2^b A_g\in L_K,\qquad b=\lceil r/4\rceil+b_0,       \tag{3}
```
where the fixed nonnegative integer $`b_0`$ is independent of $`n,r`$ and of the two elements.

## 4. Detecting a single exceptional residue

One can keep track of the sign even though the logarithms ignore it. Fix a dyadic place $`\lambda`$. There is a character
```math
f:(O_\lambda/4O_\lambda)^\times\longrightarrow\{\pm1\}
                   \qquad\text{with } f(-1)=-1 .
```
Indeed $`-1`$ is not a square modulo 4. Its square root would reduce to $`1`$ in the residue field, hence be of the form $`1+2z`$ by unramifiedness, whose square is $`1`$ modulo 4. A linear functional on the group modulo squares supplies $`f`$. It kills the odd roots of unity. By (2) we have $`u(t)/u(0)\equiv1\bmod4O_\lambda`$ everywhere on $`V`$, so $`f(u(t))`$ is constant.

Consequently the rule
```math
\rho:L_K\to J=\mathbb F_p^\times/C,\qquad
            [u]\longmapsto f(u)(u\bmod\pi)\bmod C
```
is well-defined, because it kills all roots of unity in $`K`$. On $`V`$ this changes the original residue function by a fixed sign, which preserves equality of cosets. Write $`J`$ additively, and let $`a`$ denote the common value of $`\rho(\ell(t))`$ at $`t\ne0`$.

Suppose first that $`\rho(\ell(0))-a`$ has nonzero projection to the odd-order part of $`J`$. For every $`g\ne0`$, $`A_g`$ maps in this part to $`m^{-1}(\rho(\ell(0))-a)`$ with the same projection. In particular $`A_g\ne0`$. With the Euclidean norm in the fixed unit basis, (3) and Parseval give
```math
\frac1m\sum_{t\in V}\|\ell(t)\|^2
                     =\sum_g\|A_g\|^2\ge(m-1)2^{-2b}.               \tag{4}
```
The left side is polynomially bounded in $`n`$. Indeed the evaluations are sums of $`2^n`$ algebraic integers in a fixed field with polynomially bounded logarithmic heights. Their logarithmic sizes in each embedding are bounded above by $`n\log 2`$ plus a fixed multiple of the maximum coefficient height. The quotient height is at most the sum of the two heights, and the archimedean regulator of the fixed field bounds the unit coordinates by a constant times that height. But the right side grows at least as a fixed positive multiple of $`2^{r/2}`$ with $`r\gg n^\delta`$. This is impossible for large $`n`$.

For the two-primary projection identify the target with $`\mathbb Z/2^h`$ and suppose the projected difference is nonzero. Lift this projection of $`\rho`$ to an integer linear functional $`f`$ on the free lattice $`L_K`$, and the projected $`a`$ to an integer $`a'`$. The function
```math
2^b(f(\ell(t))-a')\bmod 2^{b+h}
```
is supported just at $`t=0`$ and is nonzero there. Its multilinear coefficient at $`t_1\cdots t_r`$ is therefore nonzero, by expanding $`\prod_i(1-t_i)`$. On the other hand (3) and Fourier inversion express it as an integral linear combination of products of $`1-2t_i`$, including the constant. That coefficient is divisible by $`2^r`$, a contradiction for $`r\ge b+h`$. This rules out the remaining difference and proves (1).

## 5. What a tame application would require

There is a direct way to obtain the analytic side with the size control above. Take the curve $`E:y^2=x(x-10)(x-17)`$ of conductor 19040 and the integral even symbols of [`tame-augmentation.md`](tame-augmentation.md), now retaining the indicated quadratic quotients as well. Fix a nontrivial order-$`p`$ character $`\chi`$ of squarefree conductor $`m_0`$ supported at allowed primes, and suppose its evaluation $`x_\chi`$ at this conductor is nonzero. Choose distinct auxiliary primes $`q_i\nmid 2Np m_0`$ with
```math
q_i\equiv1\bmod4,\qquad
        \chi(q_i)\ne1,\qquad
        a_{q_i}\not\equiv2\bmod p .
```
For instance prescribe Frobenius $`-I`$ on $`E[p]`$, trivial action on $`i=\sqrt{-1}`$, and nontrivial action on the degree-$`p`$ field cut out by $`\chi`$. Under the full image hypothesis, $`-I`$ is in the commutator subgroup and can be lifted fixing $`i`$. The last field is disjoint from $`\mathbb Q(E[p],i)`$, since it has prime degree and ramifies at primes of $`m_0`$ where the latter field is unramified. Taking the first $`n`$ primes in such a Chebotarev set gives $`\log M_n=O(n\log(2n))`$ for $`M_n=m_0\prod_{i\le n}q_i`$.

Project the symbols at $`M_n`$ to the $`\chi`$-quotient and the $`n`$ quadratic quotients, evaluating only the first at $`\chi`$. Denote the resulting element of $`O[H_n]`$ by $`X_n`$. The quadratic characters are even by the choice of $`q_i`$. The logarithmic coefficient heights are $`O(\log M_n)`$. Indeed a path to a rational of denominator $`M_n`$ uses $`O(1+\log M_n)`$ continued fraction edges, and their integrals are drawn from finitely many values by modular invariance at the fixed level. The projection sums at most $`M_n`$ such terms with root-of-unity multipliers. The Hecke projection formula gives
```math
X_n(0)=x_\chi \prod_{i\le n}
                          (a_{q_i}-\chi(q_i)-\chi(q_i)^{-1}).
```
Every extra factor is a unit both at $`\pi`$ and at all dyadic places. For the latter, $`a_{q_i}`$ is even by rational two-torsion. The nontrivial root $`\chi(q_i)`$ has odd order $`p`$ on dyadic reduction, so its sum with its inverse cannot vanish there. Thus conditions 1 and 2 hold for $`X_n`$. The restriction argument of §2 applied just to $`X_n`$ also gives a subspace of dimension tending to infinity on which every mixed evaluation is nonzero.

Now suppose an arithmetic comparison produces $`Y_n\in O[H_n]`$ satisfying the stated size, ideal and nonvanishing hypotheses, with its nontrivial quadratic twists giving residue $`1`$ as in condition 4 for $`C=\{1\}`$. Then $`x_\chi`$, after the displayed Euler corrections, has the same leading coefficient at $`\pi`$ as $`Y_n(0)`$. For instance if $`v_\pi(x_\chi)=2`$ and that arithmetic coefficient in the normalization of [`tame-height.md`](tame-height.md) is $`2\det B_w`$ after dividing out the same Euler factors and normalizations, this would give $`\lambda_p=2`$ at a nonsingular direction $`w`$. If one knows only residues in $`\{\pm1\}`$ at the auxiliary twists, the conclusion weakens to $`\lambda_p\in\{2,-2\}`$.

Here is one way to check the residue hypothesis when a comparison over the cyclic $`p`$-group is available at a nonzero quadratic twist. If the ratio there is a unit of $`\mathbb Z_p[C_p]`$ whose trivial character value is a known sign, its $`\chi`$-value has that residue modulo $`\pi`$. The same conclusion holds from a signed equality of trivial character values for two integral elements if those values are $`p`$-units. Signed equality at a zero or $`p`$-divisible value by itself does not justify dividing the congruence.

The analytic projection supplies neither the simultaneous integral arithmetic elements $`Y_n`$ of controlled size nor their ideal and residue comparisons. Individual rank-zero formulas for the rational quadratic twists alone do not supply these inputs. The proposition isolates a possible transfer and does not establish the missing absolute leading-term comparison.

## 6. Why field norms cannot replace the ideals

For $`p\ge5`$ choose $`a\in\mathbb F_p^\times`$ with $`a^2\ne1`$, and set $`A=2-\zeta_p-\zeta_p^{-1}`$. Let $`e_i`$ be the standard generators of $`H_n`$ and $`N_{i-1}`$ the norm of the subgroup spanned by $`e_1,\ldots,e_{i-1}`$, with $`N_0=[0]`$. Take
```math
X_n=A[0]+\sum_{i=1}^n N_{i-1}([0]-[e_i]),\qquad
       Y_n=\sigma_a X_n,\qquad \sigma_a\zeta_p=\zeta_p^a .
```
Both families are compatible under dropping the last coordinate. The augmentation of $`X_n`$ is $`A`$, and a nonzero $`\eta`$ with first nonzero coordinate $`i`$ has value $`A+2^i`$. All evaluations of both families are totally positive, all are dyadic units, the coefficient heights are $`O(n)`$, and all corresponding field norms agree. At the nontrivial characters the ratios reduce to $`1`$ modulo $`\pi`$. Yet
```math
u(0)=A/\sigma_a A\equiv a^{-2}\pmod\pi
```
because $`A=-(\zeta_p-1)^2/\zeta_p`$. Thus even with exact projection, positivity and control of every nonzero residue, the norm version of (1) fails. For $`p>5`$ one can choose $`a^2\notin\{\pm1\}`$, so the ambiguity can exceed a sign.
