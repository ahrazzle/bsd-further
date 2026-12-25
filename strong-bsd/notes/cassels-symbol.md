# A comparison with the Selmer determinant through two further grades

Conditional calculation. I use [`shifted-moments.md`](shifted-moments.md) §2 for the quadratic projection, the character test for augmentation powers and the local factors, and [`cassels-matrix.md`](cassels-matrix.md) §§2–4 for the proposed Selmer presentation. The point of using the full rank-zero formula here is that, after removal of the local factors, odd squares agree modulo eight. No full positive-rank leading term formula is used. The inputs and the presentation need independent review.

## 1. A normalized group-ring symbol

Take $`A/\mathbb Q`$ of positive algebraic rank, with analytic central value zero, under the full mod-two image and odd multiplicative prime assumptions of the matrix note. Write $`m=\dim\operatorname{Sel}_2(A)`$ and assume $`m`$ is even. Let $`M`$ be a product of good odd three-cycle primes. Choose a space $`X`$ of positive divisors of $`M`$ under squarefree multiplication, each $`D\in X`$ split at 2 and all bad primes of $`A`$, with $`D\equiv1\bmod8`$. Write $`H=X^\vee`$, $`\Lambda=\mathbb Z_2[H]`$ and $`I`$ for its augmentation ideal. For $`h\in H`$, $`[h]`$ denotes the corresponding group element. Denote by $`\chi_D`$ also the evaluation of the group ring at the sign character associated to $`D`$.

Use the symbol of the shifted moments note
```math
Z_M=\frac1{P_A}\sum_{a\in(\mathbb Z/M)^\times}
                         S_A(a/M)[\pi(a)],\qquad
                  \pi(a)(D)=\left(\frac aD\right),
```
with full real period $`\Omega_A`$ and $`P_A=\prod_\ell c_\ell(A)`$. Choose $`b\ge0`$ with $`2^b Z_M\in\Lambda`$, for example the uniform choice there.

The Euler correction in (3) of the shifted moments note can be removed by an **integral unit** in this family. For $`p\mid M`$ put
```math
h_p(D)=(-1)^{\mathbf1_{p\mid D}},\qquad
 g_p(D)=\prod_{\substack{q\mid D\\q\ne p}}\left(\frac p q\right),
 \qquad
 U_p=1+\frac{1+[h_p]}2\,(a_p-1-2[g_p]).
```
Both functions are characters of $`X`$. The trace $`a_p`$ is odd because the good group has odd order. Hence $`U_p\in\Lambda`$, with odd augmentation $`a_p-2`$. The ring is local with maximal ideal $`(2,I)`$, so this is a unit. Its evaluation equals 1 when $`p\mid D`$, and $`a_p-2\chi_D(p)`$ otherwise. Define
```math
Z=Z_M\prod_{p\mid M} U_p^{-1}.
```
The symbol identity and period computation give
```math
\chi_D(Z)=\frac{\sqrt D L(A_D,1)}{P_A\Omega_A}
                 =\frac{L(A_D,1)}{P_{A_D}\Omega_{A_D}} .           \tag{1}
```
Indeed the Tamagawa factors at the new primes are 1 by the three-cycle condition and the old bad places split. Also $`2^b Z\in I`$ since the original central value vanishes.

## 2. Determinant comparison

Suppose every twist in $`X`$ satisfies the analytic rank-zero implication of algebraic rank zero and finite Sha, and conversely Selmer corank zero implies analytic rank zero. Assume also the **full** rank-zero BSD formula for them. The latter is used only when their central values are nonzero. Use the rank-zero inputs indicated in [`twists.md`](twists.md), conditionally. Put
```math
t_i(D)=\dim V_i(A_D),\qquad
             a\le\min_{D\in X}\sum_{i\ge1}t_i(D)
```
with $`a`$ any nonnegative integer satisfying the inequality. For example $`a=m`$ always works. If all vertices have the same dimensions through $`k`$ one may use their sum through $`k`$.

Choose the matrix precision $`J\ge a+4`$. Auxiliary primes can be chosen **after** fixing $`X`$, so that all $`D\in X`$ are split at the auxiliary primes. Indeed the field of the $`2^J`$-division points and the original mod-two Selmer cocycles is unramified at every prime dividing $`M`$ by good reduction and unramifiedness of the cocycles. Every nontrivial subfield of the multiquadratic field of $`X`$ contains a quadratic field ramified at some prime of $`M`$. Thus the two fields are disjoint and Chebotarev in §2 of the matrix note permits the imposed splitting.

Use a basis of $`X`$ as directions. Dependence among prime supports is harmless by [`cassels-uniform.md`](cassels-uniform.md) §2. Let $`\mathcal D`$ be the relaxed matrix in $`\Lambda/2^J\Lambda`$ with the generators of $`H`$ dual to the chosen basis. The specialization $`D_A(D)`$ at $`D`$ presents the Selmer groups through $`2^J`$. Lift its group-ring determinant to $`\mathcal L\in I`$. Such a lift exists because its trivial specialization vanishes modulo $`2^J`$, by the positive rank of $`A`$ and (1) of the matrix note. One can adjust the augmentation of any lift by a multiple of $`2^J`$. Then
```math
\boxed{\displaystyle
                2^b Z\equiv 2^b\mathcal L\pmod {I^{a+b+3}} .}      \tag{2}
```
In particular the result is independent at this precision of the auxiliary choices and the lift. It compares through grades $`a+b,a+b+1,a+b+2`$.

Here is the verification. For each $`D`$ put $`s_D=\sum_{i\ge1}t_i(D)`$, allowing infinity. Over the finite coefficient ring the Smith exponents of $`D_A(D)`$, truncated at $`J`$, count the dimensions $`t_i(D)`$ by (1) of the matrix note. Thus the determinant has valuation $`\min(J,s_D)`$ with zero counted as $`J`$ at that precision. A finite $`s_D`$ gives corank zero and $`s_D=v_2(\#\mathrm{Ш}(A_D))`$. Conversely a nonzero central value gives finite $`s_D`$. Therefore both sides of (1) vanish for infinite $`s_D`$, and the determinant evaluation vanishes modulo $`2^J`$ then.

For finite $`s_D`$, the exact formula gives
```math
\chi_D(Z)=\#\mathrm{Ш}(A_D)/\#A_D(\mathbb Q)_{\rm tors}^2 .
```
This is a rational square by the alternating perfect pairing on finite Sha. The torsion order is odd. The specialized determinant is itself a square modulo $`2^{J-1}`$ by alternation there and the Pfaffian identity. Both evaluations have valuation $`s_D`$ when $`s_D<J-1`$. Since every odd 2-adic square is 1 modulo eight, the evaluations agree modulo $`2^{a+3}`$, also when both vanish at this precision. Applying the character criterion of [`shifted-moments.md`](shifted-moments.md) (2) to the integral augmentation-zero difference after scaling proves (2).

The same proof needs only the rank-zero valuation and the assertion that the odd unit of the normalized central value is 1 modulo eight. A valuation statement alone is insufficient for these two extra grades.

## 3. First two layers suffice at the initial precision

For $`a=m`$ one can state the comparison without any auxiliary matrix. Let
```math
R_0(D)=\mathbf1_{t_2(D)=0},\qquad
   R_1(D)=\mathbf1_{t_2(D)=2,\ t_3(D)=0}.
```
Then
```math
2^{-m}\chi_D(Z)\equiv R_0(D)+4R_1(D)\pmod 8.           \tag{3}
```
Indeed the layers have even dimension by alternation, so the excess $`s_D-m`$ can be zero, two or at least four. The first two cases have exactly the indicated tests, with odd square units. This argument for (3) alone needs no multiplicative prime assumption or relaxed presentation. In particular the new bit of information at the third grade can involve the second Cassels–Tate pairing of a twist.

More generally fix common dimensions through $`k`$ and take $`a`$ their sum. Equation (3) holds with $`m`$ replaced by $`a`$ and the pair of indices $`2,3`$ replaced by $`k+1,k+2`$. With a central value on each character this gives a necessary constraint on the whole vector of observations. It does not identify the first nonzero real derivative at the trivial character.
