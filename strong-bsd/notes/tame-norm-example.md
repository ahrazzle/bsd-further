# Sha of a quadratic twist over the cubic and degree-nine fields at 19

Put
```math
E:y^2=x(x-10)(x-17),\qquad D=4937,\qquad A=E^{(D)},\qquad
 F_2=\mathbb Q(\zeta_{19})^+ .
```
Let $`F_1`$ be its cubic subfield and $`F_0=\mathbb Q`$. Write $`\mathcal B`$ for the strong leading-term expression of [`tame-plane.md`](tame-plane.md) §3 with the discriminant in the period. The analytic and proposed group calculations are

| Field | $`\mathcal B`$ | Proposed $`\mathrm{Ш}`$ |
|---|---:|---|
| $`F_0`$ | $`36`$ | $`(\mathbb Z/6)^2`$ |
| $`F_1`$ | $`324`$ | $`(\mathbb Z/18)^2`$ |
| $`F_2`$ | $`23458592730168324`$ | $`(\mathbb Z/153161982)^2`$ |

All three analytic ranks are zero. Use the rational rank-zero formula of the October 7 low-corank preprint, the period argument in [`cassels-period-proof.md`](cassels-period-proof.md), the image input of [`tame-triples.md`](tame-triples.md) §9 and the proposed integral Kato comparisons in [`prime-selmer-local.md`](prime-selmer-local.md), [`prime-selmer-exact.md`](prime-selmer-exact.md) and [`tame-norm-bound.md`](tame-norm-bound.md). With those inputs the third group is determined up to replacing $`153161982`$ by
```math
54u,\qquad u\mid 449\cdot6317 .
```
The additional argument in [`tame-hilbert.md`](tame-hilbert.md) uses Wan's Hilbert main-conjecture divisibility and a comparison at weight one. Subject to the interpolation and control inputs detailed there it gives both factors of $`u`$. These are research arguments awaiting independent review.

## 1. Exact analytic factors

Write $`\eta=(D/\cdot)`$, $`\Omega_E=2\omega_E`$, with $`\omega_E`$ the connected period. For $`t=1,19`$ and a primitive even character $`\chi`$ of conductor $`t`$, use the half sum with $`m=Dt`$,
```math
C(\chi)=\sum_{\substack{1\le a<m/2\\(a,m)=1}}
           \eta(a)\bar\chi(a)\,\frac{\Re F_E(a/m)}{\omega_E}
           =\frac{\tau(\eta\bar\chi)L(E,\eta\chi,1)}{\Omega_E}.
```
Here $`F_E`$ is the Fourier primitive of [`cassels-period-proof.md`](cassels-period-proof.md). The endpoint has denominator prime to $`19040`$, hence is equivalent to the cusp zero, and $`F_E(0)=0`$. Use that note for exactness of the integers on these paths.

The program [`tame-norm-example.py`](../checks/tame-norm-example.py) sums the reverse paths of [`prime-selmer.py`](../checks/prime-selmer.py). It gives $`C(1)=144`$. For each nontrivial character, $`C(\chi)=P(\bar\chi(2))`$ where the coefficients of $`P`$, in increasing order, are
```math
(56,-70,129,-87,232,-87,129,-70,56).
```
Reduction modulo $`X^3-1`$ gives $`(98,92,98)`$. The sum $`288`$ is $`144(a_{19}-2\eta(19))`$, since $`a_{19}=4`$ and $`\eta(19)=1`$. The norms at the primitive orders are
```math
\begin{aligned}
 N_3&=N_{\mathbb Q(\zeta_3)/\mathbb Q}P(\zeta_3)=36,\\
 N_9&=N_{\mathbb Q(\zeta_9)/\mathbb Q}P(\zeta_9)
       =72403063982001=(3\cdot449\cdot6317)^2 .
 \end{aligned}
```
The program uses determinants of multiplication modulo the two cyclotomic polynomials. In connected period units one gets $`\Theta_\chi=2\chi(D)\eta(19)C(\chi)`$ for the nontrivial characters by Gauss sum factorization.

The twist is locally trivial at 2 and 7. At 5 and 17 it is unramified and retains type $`I_2`$ and component order two. At $`D`$ the ramified twist has type $`I_0^*`$ and component order four by rational two-torsion. Thus $`N_A=19040D^2`$, $`\prod c_v=2^4\cdot4=64`$ and $`\Omega_A=\Omega_E/\sqrt D`$. As in [`tame-ramified.md`](tame-ramified.md) §1 the old differential remains minimal in the unramified twists. The point group over each $`F_i`$ has torsion exactly $`A[2]`$. At each root of the cubic for $`A`$, at least one of the two differences with the other roots fails the square test by sign or by $`D`$. Thus there is no rational point of order four. The two-division tower has two-power degree as all points of order two are rational. At odd primes full image precludes torsion over any abelian field.

At $`2,5,17,D`$ the residue degrees in $`F_1,F_2`$ are $`3,9`$, respectively. At 7 they are $`1,3`$, giving three places in each field. This follows by taking orders in $`(\mathbb Z/19)^\times/\{\pm1\}`$. Thus the finite component product gains a factor four in each field compared to the base. The only ramification is at 19, of good reduction. For $`n=[F_i:\mathbb Q]`$, the discriminant is $`19^{n-1}`$ by the conductor-discriminant formula, so the period is $`\Omega_A^n/19^{(n-1)/2}`$. Pairing Gauss sums of inverse characters cancels precisely the discriminant factor. By Artin factorization and rank zero as proved below,
```math
\mathcal B_{F_0}=144\cdot16/64,\qquad
 \mathcal B_{F_1}/\mathcal B_{F_0}=N_3/4,\qquad
 \mathcal B_{F_2}/\mathcal B_{F_1}=N_9 .
```

## 2. The prime three and the Galois action

On the base the rational rank-zero formula gives rank zero and Sha of order 36. Perfect alternating pairings force the group in the first row. The dimension $`d`$ of [`tame-norm-bound.md`](tame-norm-bound.md) is two at $`p=3`$. The two norms give $`b_1=b_2=2`$. Equivalently
```math
P(1+Z)=288+1152 Z+2423 Z^2+O(Z^3)
```
satisfies the boundary case $`d=p-1`$ of §5 there. Hence the ranks stay zero and
```math
X_j=\mathrm{Ш}(A/F_j)[3^\infty]\simeq(\mathbb Z/3^{j+1})^2 .
```
In the paired bases there, restriction multiplies by three and corestriction reduces the coordinates. These two maps say more than the orders.

At 19 one has $`\#A(\mathbb F_{19})=16`$. By (5) of [`tame-norm-bound.md`](tame-norm-bound.md) the full Galois fixed subgroup of $`X_j`$ is exactly the restricted $`X_0`$. For the relative step $`F_2/F_1`$ the same argument applies since the only ramified prime again has residue field $`\mathbb F_{19}`$. Thus if $`\sigma`$ generates $`\operatorname{Gal}(F_2/\mathbb Q)`$, its action at the top has the form $`1+3U`$ with $`U`$ invertible modulo three. Indeed it fixes $`X_2[3]`$, and a singular reduction of $`U`$ would give an extra fixed element of order nine. Its determinant is one by the pairing, so $`\operatorname{tr} U=0\bmod3`$. The action has exact order nine by cubing.

## 3. The remaining primes

For the two-primary part use the two-descent of [`prime-selmer-exact.md`](prime-selmer-exact.md) §2 at conductor 19 in both degrees. Write $`e`$ for projection off the invariant part, which is defined integrally at two. That descent gives $`e\operatorname{Sel}_2(E/F_j)=0`$. At 2, 7 and infinity, the curves are locally isomorphic by the canonical identification on two-torsion. At $`5,17,D`$ each field has one unramified place of odd degree, so a rational uniformizer and a rational nonsquare residue unit generate the squareclasses. The entire local $`H^1`$ on rational two-torsion is invariant. At every other odd place both local conditions are unramified. Thus the projected two-Selmer group is also zero for $`A`$. Averaging and descent give $`\mathrm{Ш}(A/F_j)[2^\infty]\simeq(\mathbb Z/2)^2`$.

Let $`\ell\ne3`$ be odd. The invariant primary part is zero by the base result. For all nonconstant characters use [`prime-selmer-exact.md`](prime-selmer-exact.md) §4 and [`tame-triples.md`](tame-triples.md) §9. At $`\ell=19`$ the ramified character field has degree three or nine, strictly less than $`19-1`$, so the logarithm argument there applies. At $`\ell=D`$ the local character field is unramified of degree dividing nine and the ramified quadratic twist becomes good over ramification degree $`2<\ell-1`$. The additive comparison there only needs that the unramified degree be an $`\ell`$-unit. At all other odd primes reduction is good or multiplicative. Thus summing the character bounds, using $`\ell`$-unit extension degrees and unramified coefficients, gives
```math
\ell_{\mathbb Z_\ell}\mathrm{Ш}(A/F_1)[\ell^\infty]=0,\qquad
 \ell_{\mathbb Z_\ell}\mathrm{Ш}(A/F_2)[\ell^\infty]\le v_\ell(N_9).
```
Finiteness at all primes and vanishing outside a finite set now give full finiteness. At each of $`449,6317`$ the bound is two. Alternation leaves the choices zero and $`(\mathbb Z/\ell)^2`$.

Even the possible nonzero representation is fixed. Both primes are $`-1\bmod9`$. Hence the primitive ninth roots occur in inverse pairs over the residue field. For the image of 2 under reciprocity the only possible nonzero characteristic polynomial is
```math
X^2-tX+1,\qquad
            t=\begin{cases}346&\ell=449,\\5117&\ell=6317.\end{cases}
```
Indeed $`t=z+z^{-1}`$ for a primitive ninth root satisfies $`t^3-3t+1=0`$. Among these three roots exactly the indicated one gives a quadratic dividing $`P`$ modulo $`\ell`$, as checked by the program. This identifies the inverse pair independently of the Frobenius convention. The proposed lower bounds of [`tame-hilbert.md`](tame-hilbert.md) complete the last row of the table under the inputs stated there.
