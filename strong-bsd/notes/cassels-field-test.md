# A finite count version using two fixed curves over quadratic fields

Proof attempt. This version of [`cassels-rank-test.md`](cassels-rank-test.md) uses only central values of even-sign twists in its proof. The test itself uses finite Selmer cardinalities over quadratic fields, rational point heights on $`A`$, local data, and for negative sign a modular degree normalization. The two curves used for all the Selmer counts are fixed before sending the family size to infinity. In particular an analytic nonvanishing selector and an unbounded search for stabilization on each twist can both be omitted.

The inputs are substantial and have not been independently verified here.

* Use the order-zero progression estimate and symmetric-square bounds of [`progression.md`](progression.md) and [`selmer-sign-trace.md`](selmer-sign-trace.md), including the Rankin–Selberg period identity there for negative sign.
* Use the zero-corank case of the local October 7 preprint statement in [Goldfelds / build/sections/00-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex), lines 14–19. For each twist, zero full two-primary Selmer corank implies analytic rank zero. In the reverse direction use rank zero, finite Sha and the exact rank-zero formula when the central value is nonzero.
* Use the quadratic large sieve second moment in [Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex), lines 103 onward. Its use in §3 reduces the maximum individual level. The larger level option there only needs a pointwise bound.

No rank-one leading term input is needed. No rank equality or finiteness of Sha on the original $`A/\mathbb Q`$ is assumed.

## 1. Three products from two curves

Let $`\sigma\in\{1,-1\}`$ be the root number of $`A`$, $`H=24N_A`$, $`u=\#A(\mathbb Q)[2]`$, and $`A_i`$ the twist by the square class $`i`$. Use
```math
S_h(E/F)=\frac{\#\operatorname{Sel}_h(E/F)}{\# E(F)[h]},
 \qquad K_{ij}=\mathbb Q(\sqrt{ij}),\qquad
 Q_{ij}(h)=\frac{S_{2h}(A_i/K_{ij})}{S_2(A_i/K_{ij})}
```
for distinct square classes. The notation $`S`$ here always denotes the normalized count.

Choose a fixed positive squarefree $`c>1`$ passing (1) of the rank-test note for $`A`$. Choose a fixed positive squarefree $`D`$ with at least two prime factors, passing (1) for **both** $`A,A_c`$, with $`D\equiv1`$ modulo both $`24N_A`$ and $`24N_{A_c}`$, coprime to $`c`$. Such choices exist by taking the union of detecting lists away from the two conductors and completing the residue class with a fresh prime. Extra distinct primes can be included before completing the residue class.

Let $`n`$ be squarefree, $`n\equiv\sigma\bmod H,\ D\mid n,\ Y<n<2Y`$, and put $`d=\sigma n`$. The three spaces on $`A,A_c,A_d`$ have pairwise zero intersection in common mod-two cohomology. For $`A,A_c`$ this is the test on $`c`$. For either fixed curve the relative twist to $`A_d`$ is ramified at each prime of $`D`$. A common class must vanish locally there, hence survives twisting the fixed curve by $`D`$ and is zero by the choice of $`D`$. This argument does not require $`c,n`$ coprime. It includes $`d<0`$.

By (1) of [`cassels-tower.md`](cassels-tower.md), the local norm factors cancel exactly between the two levels for each pair. Thus
```math
Q_{ij}(h)=S_h(A_i/\mathbb Q)S_h(A_j/\mathbb Q).
```
In particular the following two quantities are given using only $`A,A_c`$ over the three quadratic fields:
```math
\boxed{\displaystyle
 X_h(n)=\sqrt{\frac{Q_{1d}(h)Q_{cd}(h)}{Q_{1c}(h)}}
        =S_h(A_d/\mathbb Q),\qquad
 b_N(n)=\sqrt{\frac{Q_{cd}(N)}{Q_{1d}(N)Q_{1c}(N)}}
        =\frac1{N^\rho H_N}.}                                      \tag{1}
```
Use positive square roots. As before $`\rho=\operatorname{rank}A(\mathbb Q)`$ and $`H_N=\#\mathrm{Ш}(A)[N]`$. Neither $`A_c`$ nor $`A_d`$ has to have small Selmer dimension. The field counts contain the original unknown factor in an exact product, a limitation discussed in §6.

## 2. A finite selector and a truncated order

Fix $`0<\gamma<1/14`$, $`\beta>1/4+\gamma/2`$, $`T=\gamma\log Y`$, $`Z=Y^\beta`$. For each prime $`p\le Z`$ let $`q_p`$ be the largest power of $`p`$ at most $`Z`$. Define
```math
J_Y(n)=
 \mathbf1_{\,X_{2q_2}(n)=X_{q_2}(n)}
             \prod_{p\le Z}X_{q_p}(n).                              \tag{2}
```
This uses individual Selmer levels at most $`4Z`$, including the doubling inside $`Q_{ij}`$. The product runs over primes, with one factor per prime. Even the number of distinct levels is finite at each size.

If $`L(A_d,1)=0`$, the two-converse input forces positive full two-primary Selmer corank. The ratio of the two normalized counts in the indicator is at least two. Indeed each rank direction or divisible two-primary Sha direction contributes a factor two, with all the finite factors nondecreasing. Thus $`J_Y(n)=0`$ in this case, with no unwarranted conclusion based on a small Mordell–Weil rank alone.

For nonzero central value write $`h_d=\#\mathrm{Ш}(A_d)`$. Then $`0\le J_Y(n)\le h_d`$, and
```math
h_d\le Z^2\quad\Longrightarrow\quad J_Y(n)=h_d .
                                                                    \tag{3}
```
In fact the finite Cassels–Tate pairing is perfect alternating, so the exponent of the group is at most its square root in order. If the exponent is at most $`Z`$, each primary exponent divides the corresponding $`q_p`$. The two-primary count has then stabilized and the product is exact. Outside (3), equality in the indicator alone certifies stabilization at two but says nothing about the odd part.

## 3. Bounding what (2) omits

Write $`c_\infty=\#\pi_0(A(\mathbb R))`$, and set $`a_\sigma=1`$ for positive sign, $`a_\sigma=c_\infty`$ for negative sign. Put $`k(n)=\sum_{p\mid n}\dim A(\mathbb F_p)[2]`$. The norm index at infinity in the imaginary case is $`c_\infty`$, since the norm image is connected and contains the doubles. Other contributions come exactly from $`p\mid n`$ as in the same-twist note. Hence
```math
S_2(A/K_{1d})=a_\sigma 2^{k(n)}/u^2,\qquad
         P_{A_d}=P_A2^{k(n)},\qquad t_{A_d}=u.                     \tag{4}
```
The Tamagawa identity uses the good-prime ramified twist calculation in [`twists.md`](twists.md) §1. For torsion, at each of two distinct primes dividing $`D`$ the original prime-to-residue-characteristic torsion is unramified, and twisted inertia acts by $`-1`$ on it for an inertia element with nontrivial character. Each primary component of rational torsion is therefore killed by two, using one of the two primes different from its characteristic.

Use smooth nonnegative $`\Phi`$ of integral one supported in $`(1,2)`$. Define the mass
```math
m_Y(n)=\frac{H\Phi(n/Y)}{2Y\sqrt n}
                   \frac{P_A}{a_\sigma} S_2(A/K_{1d}) J_Y(n).
                                                                    \tag{5}
```
Replacing $`J_Y`$ by $`h_d`$ on nonvanishing twists and zero elsewhere gives the full mass
```math
m_Y^*(n)=\frac{H\Phi(n/Y)}{2Y}
                                 \frac{L(A_d,1)}{\Omega_A^\sigma},
```
using (4), the rank-zero input and the period convention of [`selmer-sign-trace.md`](selmer-sign-trace.md). Here $`\Omega_A^+`$ and $`\Omega_A^-`$ are the full real and anti-invariant periods. The sign of the twist functional equation is positive because $`d\equiv1\bmod H`$ and $`\operatorname{sgn}d=\sigma`$.

The rank-zero formula gives $`h_d\ll_A \sqrt{Y}L(A_d,1)`$. By (3) the two masses agree unless $`L(A_d,1)\gg_A Y^{2\beta-1/2}`$. Thus
```math
\sum_n |m_Y(n)-m_Y^*(n)|\ll_{A,\epsilon}
                     Y^{-(2\beta-1/2)+\epsilon}.                  \tag{6}
```
Indeed use $`0\le m_Y\le m_Y^*`$, followed by the central second moment $`\sum_n |L(A_d,1)|^2\ll_{A,\epsilon}Y^{1+\epsilon}`$. To pass from the cited positive-shift moment to the center, integrate the even completed function with $`e^{s^2}/s`$ on $`\Re s=\delta`$. Contour reflection expresses the central value as twice this integral, with conductor factor $`O_A(Y^\delta)`$ after normalization and rapidly decaying vertical weight. Cauchy–Schwarz, the stated moment at fixed $`\delta>0`$ and a sufficiently small choice of $`\delta`$ and moment loss for each target $`\epsilon`$ give the bound. For $`\beta>1/2`$ ordinary convexity $`L(A_d,1)\ll_\epsilon Y^{1/2+\epsilon}`$ already makes (2) exact on the entire shell for large $`Y`$.

The full mass sums to $`O_A(1)`$ by the progression estimate with $`D`$ fixed. The same bound and (6) control the difference of the two product masses on ordered pairs by expansion in one argument at a time.

## 4. The two weighted sums

Put $`H'=HD`$, $`L_{H'}=\prod_{p\mid H'}L_p(A,1)`$, and
```math
W(D)=\prod_{p\mid D}\frac{p L_p(A,1)}{1-1/p},
       \qquad v_Y(n)=W(D)m_Y(n).
```
Let $`f_d(l),g_{d,d'}(l)`$ be the multiplicative coefficients with local polynomials 1 on $`H'`$ and otherwise, for $`b=1-1/p,\ x=\chi_d(p),\ y=\chi_{d'}(p)`$,
```math
1+(x/b)t+(x^2/b-1)t^2,\qquad
  1+\left(\frac{(1+1/p)(x^2 y^2-xy)}{b^2}-1\right)t .
```
Choose $`\eta,w`$ as in the rank-test note, with $`w(x)=e^{-x}\eta(x)`$. For $`N\ge1`$ put
```math
U_N(Y)=\frac1{P_A}\sum_n v_Y(n)b_N(n)
     \sum_l f_d(l)\!\sum_{P,Q\in A(\mathbb Q)}
             w\!\left(\frac{\log l+\pi h(P)/N^2+\pi h(Q)}{T}\right).
```
For $`\sigma=1`$ put $`Z_Y=1`$. For $`\sigma=-1`$ use
```math
V(Y)=\frac1{L_{H'}}\sum_{n,n'}v_Y(n)v_Y(n')
            \sum_l g_{d,d'}(l)\eta(\log l/T),\qquad
    Z_Y=\frac{\kappa_{A,H'}}{V(Y)} ,
```
where pairs are ordered including equality and the constant is given in (6) of [`prime-spectrum.md`](prime-spectrum.md). Its definition uses the modular degree, multiplier on differentials, the real component count, conductor, $`\pi`$ and local factors. It uses neither period. The denominator is nonzero for large $`Y`$ by §5. The test is
```math
B_N^{\rm fld}(Y)=Z_Y U_N(Y).              \tag{7}
```
The dependence of the summands on $`N`$ includes the small extra levels up to $`2N`$ in (1), in addition to the $`4Z`$ bound for the mass.

## 5. Evaluation under the stated inputs

With $`k=\rho-\operatorname{ord}_{s=1}L(A,s)`$, the moments $`I_k`$ and $`\mathcal C`$ from [`cassels-rank-test.md`](cassels-rank-test.md) §3, one obtains
```math
\boxed{\displaystyle
        H_N B_N^{\rm fld}(Y)=
                   \mathcal C I_k T^k(1+O(1/T)).}                 \tag{8}
```
For $`k=0`$, using $`w=\eta`$ instead gives an error $`O_J(T^{-J})`$ for every fixed $`J`$. Both bounds are uniform in $`N`$.

First replace the masses in $`H_N U_N`$ and $`V`$ by the full ones with the same $`W(D)`$. By (1), the uniform count of height pairs divided by $`N^\rho`$, and the coefficient bound $`O_\epsilon(l^\epsilon)`$, this costs at most
```math
O_\epsilon\left((1+T)^\rho e^{(1+\epsilon)T}
                          Y^{-(2\beta-1/2)+\epsilon}\right).
```
It saves a power by the choice of $`\beta`$. The same argument for the two-draw test uses the product bound following (6). Thus the truncation on Sha orders is harmless even with the signed local coefficients.

For the full masses use [`selmer-sign-trace.md`](selmer-sign-trace.md) §§2–3, with divisibility by $`D`$ as in [`cassels-divisors.md`](cassels-divisors.md) §2. For clarity, the effect is exactly to substitute $`H'`$ for $`H`$ in the **model**. Each prime $`p\mid D`$ contributes $`b_p/p`$ in the progression estimate. Its weight $`p L_p(A,1)/b_p`$ converts this to $`L_p(A,1)`$, and no polynomial is inserted there. At each $`p\mid H`$ the sign is $`+1`$. At all remaining primes the three local masses are unchanged. For a fixed coefficient $`l`$ the error is $`O_\epsilon(Y^{-1/6+\epsilon}l^{4/3+\epsilon})`$, with fixed $`D`$ absorbed in the constant. For the pair test apply the linear estimate in one variable at a time, using bounded total masses on the other variable, with the same error after enlarging $`\epsilon`$. Summing gives a power saving since $`\gamma<1/14`$.

The single-draw model therefore has Dirichlet series equal near zero to $`L(A,1+z)`$ times a regular factor taking the value $`1/\Omega_A^\sigma`$ at zero. The same contour and lattice argument as for (5) of the rank-test note gives
```math
H_N U_N(Y)=
              \mathcal C \frac{\Omega_A^+}{\Omega_A^\sigma}
                  I_k T^k(1+O(1/T)).
```
For negative sign the pair calculation (8) of the sign-trace note gives
```math
V(Y)=\kappa_{A,H'}\frac{\Omega_A^+}{\Omega_A^-}
                               +O_J(T^{-J}).
```
This proves (8), including the cancellation of the anti-invariant period. The improvement for the flat cutoff at equal ranks follows exactly as in the rank-test note.

## 6. Scope

At the factorial level of (4) of the rank-test note, convergence of (7) to one is equivalent under the inputs to the three BSD assertions for $`A`$. The same-level ratio for family sizes $`Y^2,Y`$ still determines the signed rank discrepancy by (7) there. For any prescribed $`\epsilon>0`$ one may choose $`\beta=1/4+\epsilon`$ and then a sufficiently small fixed $`\gamma>0`$. Thus the criterion uses individual Selmer levels $`O_\epsilon(Y^{1/4+\epsilon})`$ on two fixed curves over quadratic fields. This bounds the levels only. No feasible running time is asserted.

The first identity (1) reconstructs a moving twist count, while the second reproduces the fixed unknown order exactly at each level. An estimate using only these product identities cannot identify the real leading coefficient with the required arithmetic value. An independent proof that the specific signed average (7) tends to one is still missing.
