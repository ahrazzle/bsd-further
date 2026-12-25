# Separating the varying newforms in the Green series

Keep the four auxiliary primes, $`L=3N b_0`$, $`K=\mathbb Q(\sqrt{-3})`$, $`\chi=(\frac{-3}{\cdot})`$ and $`\mathcal T`$ from [`marked-green.md`](marked-green.md). Write
```math
\theta=A_0/C,\quad D=(\partial_t-\kappa) A_t|_{t=0}/C,\qquad
 C=2\pi/\sqrt3,\quad \kappa=\log(\pi/9)+\gamma_{\rm Euler}.
```
Thus $`X_0=\mathcal A\theta,\ Y_0=\mathcal B V_N\theta,\ X=\mathcal A D,\ Y=\mathcal B V_N D`$. The prime-power weights are $`\lambda_{\ell^j}=-(1-\chi(\ell)^j)\log\ell`$. All projections below are onto holomorphic cusp forms of weight two with trivial character. Let $`H_h^1,H_h^2`$ be the projections at level $`Lh`$ of
```math
(V_h X_0)Y,\qquad X(V_hY_0),
                       \qquad H_h=H_h^1+H_h^2 .
```
They have coefficients $`d^i_{h,n}-G^i_{h,n}`$ from [`marked-green.md`](marked-green.md). Use any one fixed representation of $`\mathcal T`$ by rational coefficients through the Sturm bound $`B`$, and write $`T_B(v)=\sum_{n\le B}\eta_n v_n`$ even for sequences not at the base level.

The convergent comparison of [`marked-three.md`](marked-three.md) is
```math
\frac{Z}{192}\frac{L''(E,1)}{2\Omega_E}
            =-T_B(g_\bullet)+\sum_h\lambda_h T_B(H_h),\qquad
               Z=\prod_{\ell\mid b_0}\#E(\mathbb F_\ell).           \tag{1}
```
The first term subtracts a second copy of the finite positive-definite convolution as in [`marked-green.md`](marked-green.md) (4). The ordering is that of [`marked-three.md`](marked-three.md). The finite sum $`g_\bullet`$ here means the coefficients through $`B`$.

This note identifies the possible newform contributions to each term of (1). In particular, let $`h>B`$ be an inert prime with $`h\nmid L`$. There is a decomposition
```math
T_B(H_h)=
       \sum_{p\in\{2,5,17\}} c_{h,p}\log p
               +\sum_u d_{h,u}
                  \frac{L'(u/K,1)}{2\sqrt3 C^2 (u,u)_{e_u}},
              \qquad c_{h,p}\in\mathbb Q,\quad
                     d_{h,u}\in\overline{\mathbb Q}.               \tag{2}
```
Here $`u`$ runs over normalized weight-two newforms of trivial character of conductor $`e_u\mid Lh`$, including all embeddings. The possible terms satisfy
```math
h\mid e_u,\quad 5\cdot17\mid e_u,\quad
   v_2(e_u)\in\{1,3,5\},\qquad
   W_3 u=+u\ \text{ if }3\mid e_u .
```
In this list $`L(u/K,s)=L(u,s)L(u\otimes\chi,s)`$ has sign $`-1`$. The inner products are unnormalized Petersson integrals. The coefficient $`c_{h,p}`$ comes entirely from forms with a single odd gap at $`p`$ between the level and the conductor exponents at the inert primes. We give projection and trace rules specifying all the coefficients. For the remaining $`h`$ there is a general finite algorithm in §3. The behavior of these two families under separate summation is studied in [`marked-moving.md`](marked-moving.md), [`marked-jumps.md`](marked-jumps.md) and [`marked-kernel.md`](marked-kernel.md).

We use the analytic input of [`marked-eisenstein.md`](marked-eisenstein.md), the standard newform decomposition, multiplicity one, Deligne's Hecke bound, the root-number and twist rules specified below, and rationality of the degeneracy, trace and Atkin–Lehner operators on weight-two differentials on $`X_0`$. We use no Gross–Zagier assertion in (1) or (2).

## 1. The contribution inherited from the base level

For a prime $`p\nmid3`$, the weight-one family $`A_t`$ has Hecke eigenvalue $`p^{-t}+\chi(p)p^t`$ at $`p`$. This follows by the lattice Hecke formula in [`marked-eisenstein.md`](marked-eisenstein.md) or from the mode recurrence there. The character trace of $`V_p A_t`$ down from a newly adjoined prime $`p`$ is
```math
\tau_p(t) A_t,\qquad \tau_p(t)=p^t+\chi(p)p^{-t}.
```
Indeed the trace of $`V_p`$ with the character is $`\chi(p)T_p`$ at weight one. This identity applies also in the presence of dilations prime to $`p`$. In a product the trace is the ordinary weight-two trace when the undilated factor has the same character. At an inert prime $`\tau_p(0)=0,\ \tau'_p(0)=2\log p`$.

Use determinant-normalized slash operators and the unnormalized $`V_a F(z)=F(az)`$. For $`r\mid R`$ with $`(r,3R/r)=1`$, consider $`W_r`$ at level $`3R`$ represented by
```math
\begin{pmatrix}r\alpha&\beta\\3R\gamma&r\delta\end{pmatrix}
                          \quad\text{of determinant }r.
```
On $`V_a A_t`$, $`a\mid R/r`$, slash gives $`\chi(r\delta)\sqrt r\, V_{ra}A_t`$. On $`V_{ra}A_t`$ it gives $`\chi(\delta)V_a A_t/\sqrt r`$. These follow by moving the diagonal dilation through the matrix and taking the character of the resulting level-three determinant-one matrix. Thus in a product where exactly one factor carries the whole $`r`$, the prime powers move to the other factor with scalar $`\chi(r)`$. This remains true after differentiation.

Put $`Z_0=X_0 Y_0`$, a cusp form at level $`L`$ by the disjoint cusp supports. For either $`i`$, at the inert prime $`h\nmid L`$,
```math
\operatorname{Tr}_{Lh/L} H_h^i=0,\qquad
   \operatorname{Tr}_{Lh/L}(H_h^i|W_h)=-2\log h\, Z_0 .             \tag{3}
```
Here $`W_h`$ moves the $`h`$ onto the differentiated factor with scalar $`-1`$. Projection commutes with these operations by adjunction against cusp forms. Write the $`h`$-old part as $`U+hV_h V`$, $`U,V\in S_2(\Gamma_0(L))`$. The trace of $`hV_h`$ is $`T_h`$, and $`W_h`$ exchanges the two normalized embeddings. Consequently
```math
(h+1)U+T_h V=0,\qquad T_h U+(h+1)V=-2\log h\, Z_0 .
```
The operator $`(h+1)^2-T_h^2`$ is invertible by the Hecke bound. Hence
```math
U=2\log h\, T_h((h+1)^2-T_h^2)^{-1} Z_0.
```
By the central vanishing in the fixed-curve Rankin integral, $`\mathcal T(Z_0)=0`$. The old-level reductions and split-prime traces in [`marked-green.md`](marked-green.md) §1 apply already at zero derivatives. Also $`\mathcal T T_h=a_h(f)\mathcal T`$ by self-adjointness. Thus $`\mathcal T(U)=0`$. If $`h>B`$, the other summand has zero coefficients through $`B`$. This proves exact cancellation of the entire $`h`$-old part of each $`T_B(H_h^i)`$.

## 2. The ramified prime 3

Use $`W_3^{(3)}=\left(\begin{smallmatrix}0&-1\\3&0\end{smallmatrix}\right)`$. At weight one
```math
\theta|W_3^{(3)}=-i\theta,\qquad
      D|W_3^{(3)}= i D-i\log3\,\theta .                             \tag{4}
```
For the first equality use the hexagonal theta transformation, or compare constants by the valence formula. For the second, the lowering operator $`-2iy^2\partial_{\bar z}`$ sends $`D`$ to $`y\overline{\theta}`$ by its Fourier expansion, and commutes with slash with the corresponding change of weight. Thus $`D|W_3^{(3)}-iD`$ is holomorphic, also at cusps by its at most logarithmic growth. It is a multiple of $`\theta`$ since a weight-one form at level three vanishing at infinity would contradict the valence formula.

To compute this multiple, the two constant terms of $`A_t`$, at infinity and after $`W_3^{(3)}`$, are
```math
L(\chi,1+2t)y^t,\qquad
      -i\sqrt{\pi/3}\,
           \frac{\Gamma(t+1/2)}{\Gamma(1+t)}L(\chi,2t)(3y)^{-t}.
```
These are the cusp formulas of [`marked-eisenstein.md`](marked-eisenstein.md) §2. Use
```math
(L'/L)(\chi,0)+(L'/L)(\chi,1)
                    =\log(\pi/3)+\gamma_{\rm Euler}+\log2 ,
```
from the functional equation of the odd character. Taking the derivatives minus $`\kappa`$ gives exactly (4).

At level $`3M`$, $`3\nmid M`$, on $`V_a F`$, $`a\mid M`$, $`F=\theta,D`$, one has
```math
(V_a F)|W_3=\chi(M\gamma/a)V_a(F|W_3^{(3)}),
```
with $`W_3`$ written as in §1. Indeed the intervening determinant-one matrix has lower-right entry $`M\gamma/a`$. In every term of $`H_h^i`$ the product of the two dilation characters is $`\chi(Nh)=1`$ when $`h`$ is an odd power of an inert prime. Let $`Z_h^i`$ denote the corresponding holomorphic product with $`D`$ replaced by $`\theta`$. Then
```math
H_h^i|W_3=H_h^i-\log3\, Z_h^i,\qquad
       Z_h^i|W_3=-Z_h^i,\qquad
       (H_h^i)^+=H_h^i-\tfrac12\log3\, Z_h^i .                     \tag{5}
```
The product $`Z_h^i`$ has no coefficients through $`B`$ for $`h>B`$ because both factors have zero constant and one is dilated by $`h`$.

There is a minor point in using (3) and (5) together. The $`h`$-old part of $`Z_h^i`$ vanishes since the two traces, before and after $`W_h`$, both vanish. The dilated factor is holomorphic in both traces and $`\tau_h(0)=0`$. Thus in (2) we may restrict exactly to $`h`$-new and $`W_3=+1`$.

## 3. A finite algorithm at any prime power

We give the general evaluation first. It allows proper and improper divisors of the level, including powers of 3. Define the two scalars for each newform $`u`$ of conductor $`e=e_u`$, writing $`u^\chi=u\otimes\chi`$ for the primitive twist of conductor $`e'`$,
```math
A_u=\frac{L(u,1)L(u^\chi,1)}{2\sqrt3 C^2 (u,u)_e},\qquad
       B_u=\frac{L'(u/K,1)}{2\sqrt3 C^2 (u,u)_e}.
```
The prime on the $`L`$-function is differentiation in its classical variable. The letter $`A_u`$ for the scalar is distinguished by the subscript being a newform.

### Reduction of dilates

In any summand with dilations $`a,b`$ first remove their common divisor $`d`$. The product is $`V_d`$ of a product with relatively prime dilations. The latter has level $`3R`$, where $`R=(a/d)(b/d)`$. For a pairing against a cusp form move the outside $`V_d`$ to the test form by its Petersson adjoint from the actual ambient level. For the next calculation rename the relatively prime dilations $`a,b`$.

For $`V_a\theta\, V_bD`$, if $`3\nmid a`$, apply $`W_a`$ to obtain $`\chi(a)\theta V_R D`$, moving the same involution to the test. If $`3\mid a`$, then $`3\nmid b`$. The full Fricke operator $`W_{3R}`$ gives
```math
V_b\theta\, V_a D
                        -\log3\, V_b\theta\, V_a\theta .
```
Indeed at weight one
$`(V_a F)|W_{3R}=\sqrt{b/a}\,V_b(F|W_3^{(3)})`$
for $`W_{3R}=\left(\begin{smallmatrix}0&-1\\3R&0\end{smallmatrix}\right)`$, and one uses (4) on both factors. Now $`W_b`$ moves the $`b`$ to the other factor. For $`V_a D\, V_b\theta`$ in the second product the original differentiated dilation is always prime to three, so $`W_a`$ gives $`\chi(a)D V_R\theta`$. The holomorphic product is treated by the same rule. All these computations are valid against cusp forms even if an individual summand does not decay rapidly at every cusp.

It remains to evaluate $`A_t V_R A_s`$ and its first derivatives against the oldvectors $`V_a u`$ at $`3R`$, now with $`a\mid 3R/e`$. Define $`B_{R,s}`$ by (2) of [`marked-eisenstein.md`](marked-eisenstein.md) with $`N=R,\ M=3`$. The formula remains valid when $`3\mid R`$ since $`\chi(d)=0`$ at divisors divisible by 3. Möbius inversion gives
```math
V_R A_s=R^s\sum_{d\mid R}\chi(d)d^{-1-2s} B_{R/d,s}.           \tag{6}
```
In each term use the unnormalized trace on the test from $`3R`$ to $`3R/d`$, and decompose the result in the oldvectors there. A term with $`e\nmid 3R/d`$ vanishes.

These finite reductions cost only algebraic coefficients. Indeed the degeneracy maps on differentials are the $`V_a`$ times $`a`$, and their unnormalized adjoints are traces. They and the indicated involutions are defined over $`\mathbb Q`$ on the weight-two spaces. They preserve the eigenvalues away from the levels, so by multiplicity one they remain in the oldspace of the same newform or give zero. Within an oldspace all Gram entries divided by $`(u,u)_e`$ are algebraic, by composing degeneracy maps with adjoints back to the newform line at $`e`$. The resulting operators and the coordinates in a basis of oldvectors can also be computed by finite Fourier linear algebra. Inverting the Gram matrix computes the orthogonal projection from the normalized pairings.

### The primitive integral

For $`e\mid 3R,\ a\mid3R/e`$ use
```math
\begin{aligned}
 \mathcal K(s,t)&=(4\pi)^{-s}(\pi/9)^t
     \frac{\Gamma(1+s+t)\Gamma(1+s-t)}
                    {\Gamma(1+s)\Gamma(1+t)},\\
 X_p&=p^{-1-s-t},\qquad Y_p=\chi(p)p^{-1-s+t},\\
 D_p(X)&=1-a_p(u)X+\mathbf1_{p\nmid e}\,p X^2,\\
 P_{p,\nu}&=
   \frac{X_p^{\nu+1}D_p(Y_p)-Y_p^{\nu+1}D_p(X_p)}{X_p-Y_p}.
 \end{aligned}
```
The last expression is polynomial, so use its regular value also when $`X_p=Y_p`$. Let $`D_3^\chi`$ be the corresponding Euler polynomial for the primitive twist, including its actual conductor at 3. Then
```math
\begin{aligned}
 \langle A_t B_{R,s}, V_a u\rangle_{3R}
    &=
    \frac{\mathcal K(s,t)}{2\sqrt3}
       L(u,1+s+t)L(u^\chi,1+s-t)\,P(s,t),\\
 P(s,t)&= D_3^\chi(3^{-1-s+t})
                      \prod_{p\mid 3R} P_{p,v_p(a)} .              \tag{7}
 \end{aligned}
```
The normalized coefficients of $`u`$ are real since the character is trivial. Unfold as in [`marked-eisenstein.md`](marked-eisenstein.md) §1. The new Dirichlet sum includes $`a_{ij/a}(u)`$, zero if $`a\nmid ij`$, in place of $`a_{ij}(u)`$. Its local factor is
```math
\sum_{r+t'\ge\nu} a_{p^{r+t'-\nu}}(u) X_p^r Y_p^{t'}
       =\frac{P_{p,\nu}}{D_p(X_p)D_p(Y_p)}
                    \quad (r,t'\ge0).
```
Outside $`3R`$ the numerator is $`1-p X_p Y_p`$, canceled by the extracted $`L^{(R)}(\chi,1+2s)`$. At 3, $`Y_3=0`$, and the missing primitive twist Euler factor is removed exactly by $`D_3^\chi`$. This uses the usual twist rule away from 3, also when a prime divides $`e`$. The computation in the convergent region and continuation justify the two derivatives at zero.

### Constants and logarithms

The scalar $`A_u`$ is algebraic. In (7) take $`R=e/(3,e)`$, $`a=1`$. At zero $`P`$ is just $`D_3^\chi(1/3)`$, nonzero by the local Hecke bounds. Both factors $`A_0/C`$ and $`B_{R,0}/C`$ have rational Fourier expansions including constants. Their product is a holomorphic weight-two form. Its cuspidal projection is algebraic by the Hecke decomposition. For detail, the Eisenstein part pairs to zero against cusp forms by self-adjointness at a sufficiently large good prime. The cusp eigenvalues have absolute value at most $`2\sqrt\ell`$, whereas the weight-two Eisenstein eigenvalues have absolute value at least $`\ell-1`$, by the usual Eisenstein eigenvalue formula. These separated Hecke summands are defined over $`\overline{\mathbb Q}`$. The normalized pairing with $`u`$ is therefore algebraic by the Gram calculation above. This proves the assertion for $`A_u`$.

Let $`w_u,w_{u^\chi}\in\{\pm1\}`$ be the signs of the two primitive $`L`$-functions. Divide (7) by $`C^2(u,u)_e`$. To apply the first derivatives to a term of (6), incorporate the scalar $`R^s\chi(d)d^{-1-2s}`$ into $`P`$ and use the primitive integral at $`R/d`$ with its traced test. Write the resulting factor as $`P^*`$, allowing also linear combinations from the traces. It has algebraic value at zero and derivatives in the algebraic span of $`\log p`$ for $`p\mid3R`$.

If $`w_u=w_{u^\chi}=+1`$, the derivatives $`\partial_s-\kappa,\ \partial_t-\kappa`$ give respectively
```math
\begin{aligned}
      A_u\big(\partial_s P^*+
                   (\log9-\tfrac12\log(ee'))P^*\big),\\
      A_u\big(\partial_t P^*+
                        \tfrac12\log(e'/e)P^*\big)
 \end{aligned}                                                       \tag{8}
```
at zero. Indeed the completed sign-plus functional equation gives
$`L'(u,1)=(\log(2\pi/\sqrt e)+\gamma_{\rm Euler})L(u,1)`$,
even when the value is zero, and likewise for the twist. The derivatives of $`\log\mathcal K`$ are $`-\log(4\pi)-\gamma_{\rm Euler}`$ and $`\kappa`$. This proves (8) without dividing by either central value. If both signs are negative both derivatives vanish. With opposite signs they give respectively
```math
B_u P^*(0,0),\qquad
                   -w_u\, B_u P^*(0,0).                            \tag{9}
```
Thus every coefficient for each fixed $`h`$ involves only the algebraic span of logarithms of rational primes and the $`B_u`$ for opposite-sign pairs. The finite extra term from (4) also has this property. No claim of algebraicity is made for $`B_u`$.

## 4. Odd gaps in the inert conductor exponents

Return now to an inert prime $`h\nmid L`$. We show directly how the logarithms in (2) are restricted to $`2,5,17`$, with rational coefficients.

First fix any $`R`$ prime to three, $`p\mid R`$ inert, $`r=v_p(R)`$, $`S=R/p^r`$. For a newform of conductor $`e\mid3R`$ put $`f_p=v_p(e)`$. Call $`r-f_p`$ its gap at $`p`$. We work with pairings against the entire oldspace of this form at level $`3R`$. Consider
```math
F_R(t,s)= C^{-2} A_t V_R A_s .
```

**Trace rule.** If $`r=1`$, the trace to $`3R/p`$ is $`\tau_p(s) F_{R/p}(t,s)`$. If $`r\ge2`$, it is
```math
\tau_p(s) F_{R/p}(t,s)
                     -\frac{\chi(p)}p F_{R/p^2}(t,s).              \tag{10}
```
Here the second term is read at level $`3R/p`$. After $`W_{p^r}`$, the analogous formula moves $`p^r`$ to the first factor, with outside scalar $`\chi(p)^r`$. In particular the $`\tau_p`$ then has variable $`t`$.

For (10) put $`M=3S`$, $`U_s=V_S A_s`$. Representatives for the trace at $`r\ge2`$ are the matrices with diagonal entries one, upper-right entry zero and lower-left entry $`M p^{r-1}j`$, $`j\bmod p`$. On $`V_{p^{r-1}}(V_p U_s)`$, passing through the first dilation replaces this entry by $`Mj`$. These give $`p`$ of the $`p+1`$ classes of $`\Gamma_0(Mp)\backslash\Gamma_0(M)`$, indexed by their lower rows modulo $`p`$. The missing row is $`(1,0)`$ projectively. For a representative $`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma_0(M)`$ with $`p\mid d`$, factor
```math
\begin{pmatrix}p&0\\0&1\end{pmatrix}\gamma
           =\begin{pmatrix}pa&b\\c&d/p\end{pmatrix}
                             \begin{pmatrix}1&0\\0&p\end{pmatrix}.
```
The first matrix is in $`\Gamma_0(M)`$. The missing term in the character trace of $`V_p U_s`$ therefore equals $`\chi(p)U_s(z/p)/p`$. After the outside dilation it gives the subtraction in (10). The same proof with the $`p`$-power on the first factor gives the formula after $`W_{p^r}`$.

**Consequence.** If a gap at an inert $`p`$ is odd, the pairing at $`t=s=0`$ is zero on the entire oldspace. Both first derivatives, including the subtractions by $`\kappa`$, have projection to that space equal to $`\log p`$ times a form with algebraic coefficients. More precisely the form divided by $`\log p`$ can be computed by rational operations on the projections of holomorphic products of the two theta factors. If two distinct inert primes have odd gaps, both first derivatives have zero projection to the oldspace.

Here are the details of the induction. The gap is positive, so the test vectors can be taken either from level $`3R/p`$ or as their transforms by $`W_{p^r}`$. Indeed the oldvectors $`V_a u`$ with $`v_p(a)<r-f_p`$ already occur at the lower level. The remaining ones are scalar multiples of the transforms of the vectors with $`v_p(a)=0`$, by the usual oldform Fricke relation at a prime power. To see the latter, apply $`W_{p^r}`$ to $`V_b u`$, $`p\nmid b`$. Factoring out the dilation $`p^{r-f_p}`$ on the right leaves an Atkin–Lehner matrix of determinant $`p^{f_p}`$ at level $`e`$, with the other dilation $`b`$ carried through. In detail, for
$`W_{p^r}=\left(\begin{smallmatrix}p^r A&B\\3R C'&p^r D'\end{smallmatrix}\right)`$
the remaining matrix is
```math
\begin{pmatrix}
              p^{f_p} A & b B\\
              3R C'/(b p^{r-f_p}) & p^r D'
          \end{pmatrix}.
```
Its lower-left entry is divisible by $`e`$, and it has determinant $`p^{f_p}`$. The slash scaling is nonzero. This also covers $`f_p=0`$.

Use adjunction and the trace rule for these two sets of test vectors. At the origin the first term vanishes. Its first derivative is zero or $`2\log p`$ times the corresponding holomorphic product, up to an outside rational sign. If $`r\ge2`$ the second term has $`p`$-exponent $`r-2`$. Trace the test down one more level against it. If $`r-2<f_p`$, this is zero. Otherwise the same gap is reduced by two and remains odd. This proves the first two assertions by induction, including the products with $`p`$-power on the other factor since $`W_{p^{r-2}}`$ interchanges them when $`r\ge3`$. When two gaps are odd the first derivative term vanishes as well by the central vanishing at the other prime. The lower step preserves that other gap. This proves the last assertion.

For rationality, one can group all newforms with the prescribed conductor exponents and prescribed Atkin–Lehner signs at the other primes. The grouped spaces are defined over $`\mathbb Q`$ by old and new decompositions and rational involutions. At the origin the holomorphic theta products have rational cuspidal projections. For example, the separating Eisenstein and cuspidal factors of a good Hecke polynomial used in §3 are rational since each set of roots is Galois-stable. The trace computation after division by $`\log p`$ uses only rational maps and rational constants on these grouped spaces. For an explicit linear-algebra description, the two embeddings from the lower level in the induction have images spanning the grouped oldspace. The adjoints of the embeddings are the two traces used above. On their span the sum of the two compositions of each embedding with its adjoint is positive definite, hence invertible over $`\mathbb Q`$. Thus the grouped projection divided by $`\log p`$ is rational. One may equivalently compute in the separate newform blocks and use Galois equivariance of the rational trace algorithm after the one logarithm has been removed.

Apply this to the products in §3 for $`h`$ inert and prime to $`L`$. Removing common split dilations and moving factors by $`W_a`$ changes none of the inert exponents in $`R`$. Those are $`5,1,1,1`$ at $`2,5,17,h`$ respectively. On the $`h`$-new space only the first three can have a gap. A single odd gap therefore gives just the claimed rational multiples of $`\log p`$, and two or more give zero. The additional projection to $`W_3=+1`$ is rational and preserves these grouped spaces.

## 5. The remaining terms have the derivative sign

Suppose there is no odd gap. Put $`e=3^j m,\ 3\nmid m`$. We have $`j=0`$ or 1 and $`\chi(m)=+1`$, since the four inert primes still have odd exponents. In the $`j=0`$ case the standard coprime twist rule is
```math
w_{u^\chi}/w_u=\chi(-m)=-1 .
```
For $`j=1`$ the local representation at 3 is an unramified twist of Steinberg with $`a_3(u)=\pm1`$. We use the usual local epsilon-factor formula
```math
w_{u^\chi}/w_u=\chi(m)\,a_3(u).
```
Indeed the original local sign at 3 is $`-a_3(u)`$, and after the ramified quadratic twist the local sign is $`\chi_3(-1)=-1`$ by the product of the two ramified character epsilon factors. Away from 3 the unramified twist contributes the conductor character $`\chi(m)`$, and infinity is unchanged. The $`W_3=+1`$ condition gives $`a_3(u)=-1`$ in this case. Thus in both cases the two signs are opposite, and (9) applies. Equations (3), (5), (9) and (10) now prove (2).

### An explicit component

For a normalized newform $`u`$ of exact conductor $`Nh`$, let $`Z_u=\prod_{\ell\mid b_0}(\ell+1-a_\ell(u))`$. Then
```math
\frac{\langle H_h,u\rangle_{Lh}}{(u,u)_{Nh}}
                      = Z_u\,(a_h(u)-w_u)\,B_u .                   \tag{11}
```
The other degeneracy copies of $`u`$ require their own pairings to compute the entire projection.

Indeed apply $`W_h`$ on the first product in §1. The scalar on that product is $`-1`$, and the test has eigenvalue $`-a_h(u)`$. This leaves the $`s`$-derivative of $`A_t V_{Nh}A_s`$, with multiplier $`a_h(u)`$, and the second product gives the $`t`$-derivative without this multiplier. At each split auxiliary prime the trace factor at zero is $`a_\ell(u)-\ell-1`$ in either order, by the four product traces of [`marked-eisenstein.md`](marked-eisenstein.md) §2. There are four such primes and the central value vanishes by sign. In (6) all proper lower levels give zero by exact conductor. In (7) the factor at zero is one for this test, including at 3 since the primitive twist ramifies there. This gives (11) by (9). In particular the component vanishes unless $`W_N u=-u`$, since $`w_u=-W_N(u) W_h(u)=W_N(u)a_h(u)`$.

## 6. Scope of the comparison

The statement is an analytic and finite Hecke decomposition. For each $`h>B`$ in (2) every $`B_u`$ involves a first derivative with the odd inert exponents allowed by the quaternionic setting. An arithmetic interpretation would require a Gross–Zagier formula in those particular levels and test vectors, including the coefficient-field pairing, the power of 2 in the level, the simultaneous ramification when $`3\mid e_u`$, and the normalization of the periods, the six CM units and the field height. No such general normalized input is supplied by the split-prime comparison for conductor $`1088`$ and discriminant $`-151`$.

Even given a separate height formula for all the $`B_u`$, (1) is a series over varying newforms with signed algebraic coefficients and rational logarithm terms. Its convergence was proved for the stated grouping. Splitting the series, or converting the resulting combination to the determinant of the two rational point heights on $`E`$, needs further justification. The original newform $`f`$ itself cannot contribute through $`B_f`$, by its central double zero.
