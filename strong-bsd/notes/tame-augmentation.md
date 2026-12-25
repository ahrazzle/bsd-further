# An integral order of vanishing from character tests

The proposed character bound in [`prime-selmer-local.md`](prime-selmer-local.md) has a group-ring consequence in **every positive rank**. The quotient used here is elementary abelian. In particular there is no hypothesis that the rank or the residual Selmer dimension be less than the coefficient prime. Small degree is needed only for a convenient moment formula.

## 1. A norm on the augmentation ideal

Let $`p`$ be odd, $`G=\mathbb F_p^t`$ additively, $`R=\mathbb Z_p[G]`$ and $`J`$ its augmentation ideal. Choose basis elements $`g_i`$, put $`X_i=[g_i]-1`$ and write
```math
f=\sum_{0\le a_i<p,\ a\ne0} c_a X^a\in J .
```
This is a basis expansion by a triangular change of basis. For a primitive $`p`$-th root $`\xi`$, take $`v(\xi-1)=1`$. For $`w\in G^\vee`$ let $`f(w)`$ denote evaluation by $`[g]\mapsto \xi^{w(g)}`$. Then
```math
\boxed{\displaystyle
    \sup\{n:f\in J^n\}
      =\min_{a:c_a\ne0}\big(|a|+(p-1)v_p(c_a)\big)
      =\min_{0\ne w\in G^\vee}v(f(w)) .}                            \tag{1}
```
Use infinity for the order of zero and for an empty minimum.

Indeed
```math
pX_i\left(1+\sum_{k=2}^{p-1}\frac1p\binom pk X_i^{k-1}\right)
           =-X_i^p .
```
The parenthesis is a unit since $`R/pR`$ has nilpotent augmentation ideal. Thus $`pX_i\in J^p`$, and multiplying a positive-degree monomial by $`p`$ increases its guaranteed order by $`p-1`$. This gives the lower bound for the first quantity by the middle one, say $`b`$. Every evaluation carries $`J^n`$ into $`(\xi-1)^n`$.

Suppose $`b<\infty`$, and let $`\pi=\xi-1`$. On evaluating the identity above at $`X_i=\pi`$, we have $`p/\pi^{p-1}\equiv-1\bmod\pi`$. Thus $`f(w)/\pi^b\bmod\pi`$ is the evaluation of
```math
\sum_{|a|+(p-1)v_p(c_a)=b}
                      (-1)^{v_p(c_a)}\overline{p^{-v_p(c_a)}c_a}\; w^a .
```
This is nonzero as a polynomial. Its degree in each variable is less than $`p`$, so it is nonzero somewhere on the grid by univariate interpolation, one coordinate at a time. It vanishes at the origin. This proves (1).

The exponent restriction matters. In $`\mathbb Z_p[C_{p^2}]`$ the element $`p([g]-1)`$ for a generator is nonzero in $`J/J^2=C_{p^2}`$, even though its evaluations at every nontrivial character have order at least two in the corresponding uniformizers.

## 2. The modular element

Let $`E/\mathbb Q`$ have positive rank, conductor $`N`$, full image on $`T_pE`$ and the hypotheses at $`p`$ of the local note for a character of $`p`$-power order. Write
```math
s=\dim_{\mathbb F_p}\operatorname{Sel}_p(E/\mathbb Q).
```
Take $`M`$ squarefree supported at primes $`q\nmid Np`$, $`q\equiv1\bmod p`$. Let $`G_M`$ be the largest quotient of $`(\mathbb Z/M)^\times`$ of exponent dividing $`p`$. Use $`F,\omega`$ of [`prime-selmer.md`](prime-selmer.md). Let $`D`$ be a positive integer clearing the real modular symbols below. For example, twice the absolute Manin constant works by applying $`1+`$ complex conjugation to the periods of closed paths. For the curve of conductor 19040 use $`D=1`$ by [`cassels-period-proof.md`](cassels-period-proof.md). Put
```math
k_M(a)=D\frac{\Re(F(a/M)-F(0))}{\omega},\qquad
       \theta_M=\sum_{a\in(\mathbb Z/M)^\times}k_M(a)[a]
                   \in\mathbb Z_p[G_M].
```
The rank-zero theorem gives $`F(0)=L(E,1)=0`$. With $`\theta_1=0`$, the Hecke relation of [`mixed-tests.md`](mixed-tests.md) §1 gives
```math
\operatorname{pr}_{M,d}\theta_M
                =\prod_{q\mid M/d}(a_q-[q]-[q]^{-1})\theta_d
                      \qquad(d\mid M).                               \tag{2}
```
In particular $`\theta_M`$ has mass zero. For $`w\ne0`$, let $`d`$ be the conductor and take the primitive character with $`\bar\chi=\xi^w`$ at $`d`$. At $`w`$ the right side of (2) is an integral multiple of $`D\tau(\bar\chi)L(E,\chi,1)/\omega`$. The local note gives valuation at least $`s`$, including when the central value vanishes. Therefore (1) gives
```math
\boxed{\theta_M\in J_M^{s+(p-1)v_p(D)}.}          \tag{3}
```
Here $`J_M`$ is the augmentation ideal of the **quotient** ring. If each $`v_p(q-1)=1`$, (3) holds also before passage to that quotient over $`\mathbb Z_p`$. Indeed the complementary prime-to-$`p`$ group has an integral averaging idempotent $`e`$. The summand $`1-e`$ lies in every positive augmentation power, and the $`e`$-summand is the displayed quotient. For higher $`v_p(q-1)`$ this argument makes no such assertion.

## 3. Compatible leading forms

Now impose $`p\nmid h_q=\#E(\mathbb F_q)`$ at all allowed primes. Then $`a_q-2\equiv-h_q`$ is a unit. Let $`\mathcal W`$ be the direct sum of the additive character lines at these primes. It consists of finite-support Dirichlet characters with values in $`\mathbb F_p`$, also viewed as Galois characters by the arithmetic Frobenius convention. Take $`1\le r\le s`$ with $`r<p`$. For $`w\in\mathcal W`$ supported in $`M`$ put
```math
P_r(w)=\frac{1}{r!\prod_{q\mid M}(a_q-2)}
                      \sum_a k_M(a)\, w(a)^r\quad\text{in }\mathbb F_p .       \tag{4}
```
This is a homogeneous polynomial on every finite subspace, compatible under inclusion. It is zero if $`s>r`$. To see this, evaluate $`\theta_M`$ at $`w`$, divide by $`\pi^r`$ and reduce modulo $`\pi`$. On a product of $`r`$ augmentation generators this gives the product of their character values. The same is true of the functional $`\sum k_M(a)w(a)^r/r!`$ by taking $`r`$ finite differences of the monomial of degree $`r`$. Such products span $`J_M^r/J_M^{r+1}`$ and both functionals kill $`J_M^{r+1}`$. This proves the formula even at $`r=p-1`$. Compatibility follows by (2), since each extra factor acts by $`a_q-2`$ on the leading degree.

There are infinitely many allowed primes, even after removing any finite list. Prescribe Frobenius $`-I`$ on $`E[p]`$ and use Chebotarev. Its determinant is one and $`h_q\equiv\det(1+I)=4\bmod p`$.

## 4. Rank two over fields of composite conductor

Let $`E`$ have rank two. A nonzero $`P_2(w)`$ gives exact order two for the primitive value and $`p\nmid D`$, by (3)–(4). Let $`L`$ be the degree-$`p`$ field cut out by $`w`$. Then
```math
\operatorname{rank}E(L)=2,\qquad
        \mathrm{Ш}(E/L)[p^\infty]=\mathrm{Ш}(E/\mathbb Q)[p^\infty]=0 .           \tag{5}
```
Indeed apply [`prime-selmer-fields.md`](prime-selmer-fields.md) §§1–2 to this one step. The same sequence (2) there is the augmentation sequence for $`\mathbb Z_p[\operatorname{Gal}(L/\mathbb Q)]`$, with kernel the order-$`p`$ character lattice. At each ramified prime the character is nonzero on inertia, so the degree-$`p`$ field is totally ramified there. The quotient has no local $`p`$-primary invariants by the condition on $`h_q`$. All unramified and coefficient-prime arguments are unchanged. Thus the kernel of corestriction on the divisible-coefficient Selmer group has size at most $`p^2`$ and the rational point classes exhaust it. For the curve of conductor 19040 the point groups are equal integrally by the torsion argument in that note.

For $`p\ge5`$, one single-prime witness $`q_0`$ with $`P_2\ne0`$ suffices for infinitely many fields of any prescribed number of prime factors in their conductors, beginning at two. In fact fix any other $`t-1`$ distinct allowed primes and choose nonzero components there. Varying the component at $`q_0`$ gives a quadratic polynomial with nonzero leading coefficient by (4). At least $`p-3`$ of the $`p-1`$ nonzero choices work. Dividing by common scaling gives at least $`(p-3)(p-1)^{t-2}`$ distinct fields of exactly that conductor. For conductor 19040, the prime-Selmer table supplies such a witness at every tested $`p\ge5`$.

At $`p=3`$ for that curve use the pair 19, 37 with generators 2, 2. The coefficient of $`xy`$ in the **unnormalized** polynomial in (4) is $`2\bmod 3`$, as checked in [`tame-plane.py`](../checks/tame-plane.py). Enlarge by any number of other allowed primes with arbitrarily prescribed nonzero components. The coefficient of $`xy`$ remains nonzero by compatibility, after allowing the unit normalization. On $`x,y\in\{\pm1\}`$ the functions $`1,x,y,xy`$ are linearly independent over $`\mathbb F_3`$. The quadratic therefore takes a nonzero value for some such pair. This gives full-conductor fields in (5) with arbitrarily many ramified primes also at three.

These conclusions use the proposed Kato comparison, including its integral period normalization. The auxiliary fields give relative information. Even an unlimited supply of them with (5) does not by itself give the real leading coefficient over $`\mathbb Q`$.

The companion calculation is in [`tame-augmentation.py`](../checks/tame-augmentation.py).
