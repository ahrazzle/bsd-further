# A canonical-height series for the large inert prime powers

Use the elliptic curve $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, the normalized newform $`f`$, the odd quadratic character modulo three and the four split primes of [`marked-green.md`](marked-green.md). Thus $`L=3N b_0`$, $`Z=\prod_{l\mid b_0}\#E(\mathbb F_l)`$. Write $`H`$ for the holomorphic cuspidal projection of $`XY`$ at level $`L`$, and $`H_h=U_{1,h}+U_{2,h}`$ for the sum of the two single-derivative projections at $`Lh`$ in [`marked-spectrum.md`](marked-spectrum.md). Write $`g_\bullet`$ for the finite positive convolution of the two original derivatives at the indices being tested.

We construct a finite rational Fourier functional $`\mathfrak t`$ supported at $`m,4m`$ with $`m`$ supported on split primes away from $`L`$. It has
```math
\mathfrak t(H)=\frac Z{192}
                                \frac{L''(E,1)}{2\Omega_E}.
```
It need only agree with $`\mathcal T`$ on this particular product. It also kills the whole $`p`$-old space at level $`L`$ for $`p=5,17`$. Let $`B`$ exceed its support. Define
```math
\mathcal S=\{h>B: h=l^a,\ a\text{ odd positive},\
                        l\text{ inert prime},\ l\nmid 3N b_0\}.
```
Let $`\mathcal E`$ be the complement of $`\mathcal S`$ within the support of $`\lambda_h`$. It consists of finitely many indices and powers of $`2,3,5,17`$.

For $`h\in\mathcal S`$ let $`K=\mathbb Q(\sqrt{-3})`$, $`D=Nh`$, and use the diagonal split-Cartan quotient $`X`$ and its two symmetrized divisors $`Z_i(n)`$ of [`marked-norms.md`](marked-norms.md). Define the sequence
```math
\mathcal H_h(n)
                   =H(Z_1(n),E_0)+H(Z_2(n),E_0)
```
using the **global** absolute Jacobian height pairing of [`marked-exceptions.md`](marked-exceptions.md) (3). Its letter $`H(\ ,\ )`$ denotes a pairing and is distinct from the modular form $`H`$. The degree-zero test $`E_0`$ uses the specified CM point with the normalized subtraction from the quotient without split level. The divisor classes are rational over $`K`$.

**Conditional conclusion.** Under the inputs below, for every $`h\in\mathcal S`$
```math
\boxed{\displaystyle
          \mathfrak t(H_h)=
            \frac1{18}\mathfrak t(\mathcal H_h)
                  +\sum_{p=5,17}\mathfrak t(J_p H_h),}              \tag{1}
```
where $`J_p`$ for these two primes is the full $`p`$-old projection. The logarithmically averaged contribution of the last terms is a fixed-level expression from [`marked-fixed.md`](marked-fixed.md). Consequently the real scalar is given by
```math
\begin{aligned}
  \frac Z{192}\frac{L''(E,1)}{2\Omega_E}
     ={}&-\mathfrak t(g_\bullet)+\mathscr L_5+\mathscr L_{17}\\
      &+\sum_{h\in\mathcal E}\lambda_h\,
            \mathfrak t\left(H_h-\sum_{\substack{p=5,17\\p\nmid h}}
                                                     J_p H_h\right)\\
      &+\frac1{18}\operatorname{Av}_{Y}
                   \sum_{\substack{h\in\mathcal S\\ h\le Y}}
                              \lambda_h\,\mathfrak t(\mathcal H_h).   \tag{2}
 \end{aligned}
```
Here $`\mathscr L_p`$ uses $`\mathfrak t`$ in [`marked-fixed.md`](marked-fixed.md) (1), and
$`\operatorname{Av}_Y v(Y)=\lim_{T\to\infty}(\log T)^{-1} \int_1^T v(Y)\,dY/Y`$.
The exceptional series is absolutely convergent. The height sum in the last line has no ordinary limit. Its explicit nonzero periodic corrections are in §4.

### Inputs and limits

The analytic comparisons use [`marked-eisenstein.md`](marked-eisenstein.md) through [`marked-three.md`](marked-three.md) and the Hecke calculations of [`marked-spectrum.md`](marked-spectrum.md), [`marked-local.md`](marked-local.md), [`marked-moving.md`](marked-moving.md), [`marked-jumps.md`](marked-jumps.md) and [`marked-fixed.md`](marked-fixed.md). Besides the split-prime separation in §1, the arithmetic conclusion uses the following geometric inputs in the exact versions stated in the accompanying notes.
* The canonical models, CM reciprocity and Hecke action of [`marked-norms.md`](marked-norms.md) and the Néron height and finite Hecke comparisons of [`marked-exceptions.md`](marked-exceptions.md).
* The good moduli and deformation description in [`marked-good.md`](marked-good.md), and the ordinary and cyclic-level models in [`marked-split.md`](marked-split.md).
* The ramified CM lift, fine two-component model and branch maps at 3 in [`marked-three-local.md`](marked-three-local.md).
* The maximal-order Čerednik–Drinfeld comparison and CM identification in [`marked-division.md`](marked-division.md), and the monodromy ranks and finite compatible skeleta in [`marked-core.md`](marked-core.md), including at 2.

The local computations in those notes specify the consequences of these inputs. This statement is conditional on their applicability to the indicated levels and markings. It does not assert that every integral model and tower theorem has been independently verified here. No arbitrary normalization of a Gross–Zagier formula is needed to pass to the Jacobian pairing in (1). The resulting series involves varying Jacobians, and (2) does not evaluate it by the two-point regulator of $`E`$.

## 1. Selecting the Fourier indices

The $`f`$-isotypic space at level $`L`$ is spanned by $`W_S f=(\prod_{l\in S} l)V_{\prod_{l\in S}l} f`$ with $`S`$ running over the subsets of the primes of $`3b_0`$. These are the products of the corresponding normalized Atkin–Lehner involutions. We claim
```math
\langle H,W_S f\rangle_L=\langle H,f\rangle_L
                                               \quad\text{for all }S. \tag{3}
```
At $`l\mid b_0`$, applying $`W_l`$ to $`XY`$ exchanges the two split multipliers at $`l`$. Indeed the factor $`1-lV_l`$ is sent to $`1-V_l`$ with multiplier $`-\sqrt l`$ times the character factor, and the other one to $`1-lV_l`$ with multiplier $`-1/\sqrt l`$ times the character factor. Their product is one. The trace pairing at zero has factor $`a_l(f)-l-1`$ in either order. Lower parameter derivatives contribute nothing to the twice-differentiated pairing, by the central double zero in [`marked-eisenstein.md`](marked-eisenstein.md) (3). Hence the value is invariant under any subset of these exchanges.

At 3, (4) of [`marked-spectrum.md`](marked-spectrum.md) and $`\chi(N)=-1`$ give the original product after the split exchanges, plus terms involving $`X Y_0,\ X_0 Y,\ X_0Y_0`$ with those same exchanges. These terms again have zero pairing with $`f`$ by the central double zero. This argument only uses integrals against cusp forms, and does not require a separate positive-mode expansion of any exchanged product. It proves (3).

The sum of each row of the Gram matrix of the $`W_S f`$ is
```math
(f,f)_N A_f^*,\qquad
                      A_f^*=\prod_{l\mid3b_0}(l+1+a_l(f)).
```
Indeed the involutions permute the vectors and the trace of each normalized prime dilation is $`T_l`$, while the trace of the undilated vector gives $`l+1`$. Every factor is positive by the Hecke bound. Writing $`P_f`$ for the orthogonal projection to this isotypic space, (3) therefore implies
```math
P_f H=\frac{\mathcal T(H)}{A_f^*}\sum_S W_S f,\qquad
                  A_f^*\, (P_f H)_1=\mathcal T(H).                 \tag{4}
```

We may take $`P_f`$ to be a rational polynomial entirely in the $`T_l`$ for **split** primes $`l\nmid L`$. We give the separation argument and its standard inputs. Use the two-dimensional characteristic-zero Galois representations of the newforms, Chebotarev, and Serre's open-image theorem for the non-CM elliptic curve $`E`$. The curve has multiplicative reduction at 5 and 17, hence nonintegral $`j`$-invariant and no CM. Choose an auxiliary coefficient characteristic and work over its algebraic closure. If another newform at level dividing $`L`$ has the same eigenvalues at all good split primes, the two representations have the same traces on $`G_K`$ by Chebotarev, since those rational primes have Frobenius in the normal subgroup $`G_K`$. The restriction for $`f`$ is absolutely irreducible by openness. Characteristic-zero trace determination then gives isomorphic restrictions. The one-dimensional intertwiner space shows that the two representations differ by a character of $`\operatorname{Gal}(K/\mathbb Q)`$. The nontrivial choice is excluded since the twist of $`f`$ by $`\chi`$ has conductor exponent two at 3, whereas $`3\parallel L`$. Use here the usual ramified quadratic twist of an unramified local representation. Multiplicity one proves the separation. The rational polynomial follows by finite interpolation as in [`marked-norms.md`](marked-norms.md) §4.

Fix such a polynomial and use its ordinary good-prime coefficient formulas to extend it to sequences. Put
```math
T^\ast(v)=A_f^*(P_f v)_1,\qquad
             \mathfrak t(v)=T^\ast(v-\tfrac14 U_2^2 v),
                           \qquad (U_2 v)_n=v_{2n}.                 \tag{5}
```
The support of $`T^\ast`$ consists of integers made from the indicated split primes only, including possibly one. At level $`L`$ the ordinary $`U_2`$ commutes with the good Hecke projection and kills the $`f`$-isotypic space since $`2^2\mid N`$ and all the extra dilations are odd. Thus $`\mathfrak t(H)=\mathcal T(H)`$ and $`\mathfrak t(f)=A_f^*\ne0`$. On the entire level $`L`$ cusp space $`\mathfrak t`$ kills everything outside the $`f`$-isotypic space, in particular the $`p`$-old spaces for $`p=5,17`$. This justifies the support and vanishing claims.

## 2. The local comparison on this support

For $`h=l^a\in\mathcal S`$ all indices $`n`$ in the support are less than $`h`$, and prime to $`3\cdot5\cdot7\cdot17 b_0 l`$. Apply [`marked-exceptions.md`](marked-exceptions.md) (5) separately to both projections $`U_{i,h}`$.
```math
36 U_{i,h}(n)-2H(Z_i(n),E_0)
               =\sum_w \delta_{i,w}(n)\log w .
```
The sum is over rational primes. Here is the contribution of each kind of place.

* Good primes have zero discrepancy by [`marked-good.md`](marked-good.md) (1), with no restriction on divisibility of $`n`$ by those good primes.
* The split bad primes $`7`$ and those of $`b_0`$ give zero by [`marked-split.md`](marked-split.md) (1).
* At 3 the discrepancy is $`18\Theta_i(n)`$ by [`marked-three-local.md`](marked-three-local.md) (2). This is zero since one positive-mode factor is dilated by $`h`$ and both constants vanish.
* The discrepancy at 2 is annihilated by (5) of the present note. Indeed the support uses $`m,4m`$ with $`m`$ odd and $`4m<h`$, and [`marked-core.md`](marked-core.md) (1) gives the required factor four for the entire intersection symbol. Both finite counts are zero since $`n<h`$.
* At $`p=5,17`$, with $`p\parallel D`$, [`marked-division.md`](marked-division.md) (1) gives exactly
```math
\delta_{i,p}(n)\log p=36(J_p U_{i,h})(n).
```
* At $`l\mid h`$, the maximal case of [`marked-division.md`](marked-division.md) or its scaled version [`marked-core.md`](marked-core.md) (7) gives
```math
\delta_{i,l}(n)\log l
                     =36\,l^{1-a}\,(J_l U_{i,l})(n),               \tag{6}
```
where $`J_l`$ on the right is the old projection at the bottom level $`Ll`$ with $`h=l`$. The counts vanish because $`l\nmid n`$.

The term (6) has zero $`\mathfrak t`$-value. By (3) of [`marked-spectrum.md`](marked-spectrum.md) its bottom old projection is $`U+l V_l V`$, where $`U,V`$ are forms at $`L`$ obtained by applying rational functions of $`T_l`$, times $`\log l`$, to $`X_0Y_0`$. This last product has zero $`f`$-isotypic projection by the Rankin central vanishing, for all degeneracy tests by [`marked-spectrum.md`](marked-spectrum.md) §3. Thus $`\mathfrak t(U)=0`$, and the dilation contributes zero since $`l`$ divides none of the tested indices. This argument includes the case $`a>1`$ with $`l\le B`$, in which the mere bound on the Fourier support would not exclude multiples of $`l`$.

Applying $`\mathfrak t`$, summing over $`i`$ and dividing by 36 proves (1).

### Which analytic part is recovered by the height

At the full level $`Lh`$, project to the subspace with $`W_3=+1`$ and with odd exact conductor exponents at all four inert primes of $`D`$. Denote this projection by $`P_{\rm der}`$. Then
```math
\mathfrak t(P_{\rm der} H_h)
                           =\frac1{18}\mathfrak t(\mathcal H_h).    \tag{7}
```
Indeed [`marked-spectrum.md`](marked-spectrum.md) §4 applies also to the odd exponent $`a`$ at $`l`$, since the proof is the two-step trace recursion. Two odd gaps give zero, so the projections for the excluded gaps can be subtracted individually. The projection to an odd gap at 2 has zero value by [`marked-local.md`](marked-local.md) (5) and the filter in (5) here. For clarity, that local calculation at 2 uses only that the other factors have level prime to 2 and are weight-one eigenfamilies at 2, so it applies when $`h=l^a`$ as well as when $`h`$ is prime. The excluded projection at $`l`$ has the same tested coefficients as the scaled expression in (6) by the last paragraph of [`marked-core.md`](marked-core.md) §5. The $`W_3=-1`$ projection is $`(\log3)/2`$ times the holomorphic product in each row and has no tested coefficients. It has no odd-gap projections since these already vanish on the holomorphic products. The remaining exclusions are precisely $`J_5,J_{17}`$. This proves (7).

The sign computation of [`marked-spectrum.md`](marked-spectrum.md) §5 shows that $`P_{\rm der}`$ only retains opposite-sign pairs $`u,u\otimes\chi`$. Hence the first-derivative expression of that note and the global height agree under this finite test. This does not identify separately the pairing of each newvector or each Fourier coefficient of the full forms.

## 3. Taking the mean

For the tested indices [`marked-three.md`](marked-three.md) gives the prime-order expansion
```math
\mathfrak t(H)
                    =-\mathfrak t(g_\bullet)
                             +\sum_h\lambda_h\,\mathfrak t(H_h).     \tag{8}
```
This uses the finite convolution exactly once, since each of the two complete single-derivative projections contributes one copy before subtraction. Convergence of the full sum permits logarithmic averaging of its cutoff.

For $`p=5,17`$ we can use (1) of [`marked-fixed.md`](marked-fixed.md) with $`\mathfrak t`$. Its proof only uses that the sequence functional is finite and vanishes on the $`p`$-old space at the base level, verified in §1. Thus the mean of all projections $`J_p H_h`$ for $`h`$ prime to $`p`$ is the $`\mathscr L_p`$ on the right of (2). In subtracting the additional powers from these two formulas, absolute convergence follows from the fixed-level argument in [`marked-fixed.md`](marked-fixed.md) §3. The series of the unprojected $`H_h`$ on $`\mathcal E`$ converges absolutely by [`marked-shifts.md`](marked-shifts.md) (5), since only finitely many primes occur and the finite counts vanish once $`h`$ exceeds the tested indices. Substituting (1) into the remaining series in (8) proves (2) and existence of the indicated mean of heights.

If desired the polynomial $`P_f`$ in (5) may be multiplied by the fixed good Hecke polynomial of [`marked-norms.md`](marked-norms.md) §4, chosen simultaneously for the two fixed surfaces $`D=N/p,\ p=5,17`$. To keep the split-prime support, use the same Galois separation argument as in §1 also on the unwanted differential and cusp systems of those two surfaces. None can be $`f`$ or $`f\otimes\chi`$, since both systems ramify at $`p`$ whereas these surfaces have full split maximal compact level there. The transferred forms have trivial central character by their central unit level. The fixed Green expressions in the two $`\mathscr L_p`$'s then have the rational product description of [`marked-norms.md`](marked-norms.md) (3) term by term, keeping the enlarged finite bound $`B`$.

## 4. The height cutoff

For $`p=5,17`$ let $`P_{n,p}(Y)`$ be the periodic functions of [`marked-jumps.md`](marked-jumps.md) (1). With
```math
B_{\rm ht}(Y)=
               \sum_{\substack{h\in\mathcal S\\h\le Y}}
                             \lambda_h\,\mathfrak t(\mathcal H_h)
```
and $`\mu=\operatorname{Av}_Y B_{\rm ht}(Y)`$, we obtain
```math
B_{\rm ht}(Y)=\mu+
                  72\sum_{p=5,17}\log p\
                          \mathfrak t\big((P_{n,p}(Y))_n\big)+o(1).
                                                                        \tag{9}
```
Indeed the combined $`H_h`$ sum converges in ordinary order. By [`marked-moving.md`](marked-moving.md) §5 the separate $`J_p`$-sum has correction $`-4\log p\ \mathfrak t((P_{n,p}(Y))_n)`$. The higher powers do not alter this correction, by the absolute convergence above. Subtracting the two projected terms in (1) and multiplying by 18 gives (9).

Both functions in (9) are nonconstant by the recovery theorem of [`marked-jumps.md`](marked-jumps.md), since $`\mathfrak t(f)\ne0`$. Their nonzero frequencies in $`\log Y`$ are disjoint, so their sum has no limit. The logarithmic mean in (2) is therefore substantive. Replacing it by ordinary convergence of the separate height series would be false under these inputs.

The arithmetic content of (2) is a comparison with Jacobian heights across a family, plus the explicitly grouped fixed and exceptional contributions. To deduce the desired strong formula on $`E`$ it would still be necessary to evaluate the entire right side as $`Z R_E/192`$, where $`R_E`$ is the regulator of the two independent rational points. No such last step follows from the projection or the prime-cutoff calculation alone.
