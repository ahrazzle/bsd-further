# A count over quadratic fields one level above the twist

Argument. Section 1 is a finite counting formula and needs no hypothesis that Sha is finite. The averaging in §2 uses the proposed law of [`cassels-intrinsic.md`](cassels-intrinsic.md). In §3 an odd part can be included exactly to recover the full finite order on the original curve under its finiteness assumption. No leading coefficient formula on that curve is used. These steps need independent review.

## 1. A finite identity

Write $`A/\mathbb Q`$ for the original elliptic curve with full mod-two image, $`B=A_d`$ for a positive quadratic twist and $`K=\mathbb Q(\sqrt d)`$ with $`d>1`$ squarefree. Take $`d`$ supported on good odd three-cycle primes and locally square at 2 and all bad primes of $`A`$. Then $`\operatorname{Sel}_2(A)=\operatorname{Sel}_2(B)=V`$ in the common cohomology, of dimension $`m`$. Use $`V_j,B_j`$ of [`cassels-higher.md`](cassels-higher.md) §1 and put
```math
U_j=V_j(A)\cap V_j(B),\qquad
  C_j=\operatorname{rad}\big((B_{j,A}+B_{j,B})|_{U_j}\big).
```
For $`n=2^j h,\ j\ge1,\ h`$ odd, write $`S_n(E/F)=\#\operatorname{Sel}_n(E/F)`$, with $`S_1=1`$ and base $`\mathbb Q`$ suppressed. I obtain
```math
\boxed{\displaystyle
         S_n(A/K)= S_{n/2}(A)\,S_{n/2}(B)\ |U_j|\ |C_j| .}         \tag{1}
```
Cardinalities of binary spaces are used here. Also $`C_j=\operatorname{cor}V_j(A/K)`$, as in the higher note. The count includes all rational Kummer classes at every level.

Use the groups
```math
P=\operatorname{Sel}_{2^\infty}(A)\oplus\operatorname{Sel}_{2^\infty}(B),
 \qquad L=\operatorname{Sel}_{2^\infty}(A/K).
```
The finite Selmer groups at $`2^j`$ identify with their subgroups killed by $`2^j`$, by Kummer exactness and absence of two-torsion over $`K`$ or either base. The perfect pairings modulo the divisible parts are the pullbacks of Cassels–Tate. This follows from its kernel theorem and divisibility of the rational Kummer term. Every group here is cofinitely generated at two by finite descent. Let $`f:P\to L`$ be the sum of restrictions and $`f^*:L\to P`$ the pair of traces, using the twist identification over $`K`$. Thus $`f^*f=2,\ ff^*=2`$, and the maps are adjoint for the pulled-back pairings.

The kernel $`N=\ker f`$ is the diagonal $`V`$ in $`P[2]`$. Indeed it is killed by two and restriction is injective on the common mod-two cohomology by $`A(K)[2]=0`$. The kernel of $`f^*`$ is $`\operatorname{res} V`$, also of size $`2^m`$. To see this, it is killed by two, the two traces on the two-torsion coefficients agree, and zero trace is equivalent to invariance by restriction-corestriction and that injectivity. The invariant mod-two Selmer classes over $`K`$ are exactly $`\operatorname{res} V`$. They descend cohomologically by inflation-restriction. At split places the local condition descends, at ramified primes the base $`H^1`$ vanishes, and at remaining good odd primes an unramified restriction to the unramified extension is already unramified. This proves the kernel assertion.

We have $`{\rm im}\, f^*=N^\perp`$. Both maps surject on the respective divisible parts since their composites are multiplication by two. Thus the kernel in the finite quotient is the projection of the actual kernel, and the result follows by finite duality and adjunction, with the divisible part restored.

The image of $`L[2^j]`$ under $`f^*`$ is exactly the group of $`a\in N^\perp`$ with $`2^{j-1}a\in N`$, by $`ff^*=2`$. Counting under multiplication by $`2^{j-1}`$ gives
```math
|L[2^j]|=2^m\,
             |P[2^{j-1}]\cap N^\perp|\,
             |N\cap2^{j-1}N^\perp|.                               \tag{2}
```
Now $`N\cap2^{j-1}P`$ identifies with $`U_j`$ by the two coefficient reductions. The annihilator of $`P[2^{j-1}]`$ is $`2^{j-1}P`$ by the finite quotient pairing and divisibility. Therefore the characters of $`N`$ supplied by $`P[2^{j-1}]`$ are exactly those killing $`U_j`$, so the middle cardinality in (2) equals $`|P[2^{j-1}]|\,|U_j|/2^m`$.

An element of $`U_j`$ has a $`2^{j-1}`$-division in $`N^\perp`$ precisely when a division in $`P`$ pairs trivially against $`U_j`$: the changes to a chosen division give exactly the characters just described. By the layer definition this is precisely the radical test giving $`C_j`$. Thus the last cardinality in (2) is $`|C_j|`$. The image of the corresponding classes in $`N`$ is the diagonal common trace, proving also the corestriction assertion. This gives (1) at powers of two, including $`j=1`$. At every odd $`h`$ the restriction sum and trace maps on the finite Selmer groups are isomorphisms up to the invertible scalar two. Chinese remaindering proves (1) in general.

## 2. The mean count at a fixed level

Take the shell $`X<d\le2X`$ in the family of [`cassels-intrinsic.md`](cassels-intrinsic.md) §1, with uniform expectation $`\mathbb E_X`$. Write $`t_j=\dim V_j(A)`$, and $`v_j=\dim V_j(B)`$ for the varying twist. Assume $`m>0`$. Put
```math
\theta_j=\frac{\mathbb E_{\rm law}(2^{v_j}-1)}{2^m-1},
```
where the law starts at $`v_1=m`$ with transition (5) of [`cassels-density.md`](cassels-density.md). The shell has this same finite-level law by subtracting the two counts in that note. Then (1) gives
```math
\boxed{\displaystyle
       \lim_{X\to\infty}\mathbb E_X
                 \frac{S_n(A/K)}{S_{n/2}(B)}
       =S_{n/2}(A)\left[1+3(2^{t_j}-1)\theta_j\right].}            \tag{3}
```
For the proof, condition on all preceding twist pairings. Then $`U_j`$ is known, and restriction of the next uniform alternating form to $`U_j`$ is uniform. Adding the original form there is just translation. If $`\dim U_j=u`$, each of its nonzero vectors belongs to the radical with probability $`2^{1-u}`$, since this sets $`u-1`$ independent entries to zero. It follows also at $`u=0`$ that
```math
\mathbb E_{\rm law}(|U_j|\,|C_j|\mid U_j)
                      =3|U_j|-2 .
```
Given $`v_j`$, the twist space is uniform among subspaces of that dimension by linear invariance. Each fixed nonzero member of $`V_j(A)`$ is therefore included with average probability $`\theta_j`$. This gives (3), since $`|U_j|\,|C_j|\le2^{2m}`$ at every level. For $`m=0`$ the factor in brackets is identically one.

Two refinements are helpful. First,
```math
S_{n/2}(A)2^{t_j}=S_n(A)
```
by the coefficient reduction on Selmer groups at two. Thus (3) is a linear combination of the two successive counts, and $`\theta_j>0`$ for each finite $`j`$ when $`m>0`$. Second, if one restricts to the event $`V_j(B)=V`$, of limiting probability $`2^{-(j-1)\binom m2}`$, the conditional mean in (3) is exactly
```math
3 S_n(A)-2 S_{n/2}(A).              \tag{4}
```
The varying denominator at the two-primary part is then simply $`2^{(j-1)m}`$. These formulas require no uniform integrability of twist Sha orders.

## 3. All primes with a bounded integrand

Suppose now $`A`$ has known algebraic rank $`r`$, torsion order $`t`$ and finite Sha. Let $`h_j`$ be the odd part of $`j!`$ and set $`n_j=2^j h_j`$. Define
```math
Y_j(d)=\frac{S_{n_j}(A/K)}
           {(n_j/2)^r\,t\,S_{n_j/2}(A_d)} .
```
The Kummer sequence gives $`S_{n_j/2}(A)/((n_j/2)^r t)=\#\mathrm{Ш}(A)`$ eventually, and at all levels the ratio is at most $`\#\mathrm{Ш}(A)`$. By (1) the functions $`Y_j(d)`$ are bounded by $`2^{2m}\#\mathrm{Ш}(A)`$, independently of both parameters. Put $`e=m\bmod2`$ and
```math
\kappa_{m,r}=1+3(2^r-1)\frac{2^e-1}{2^m-1}
```
when $`m>0`$, and 1 otherwise. Then
```math
\boxed{\displaystyle
         \lim_{j\to\infty}\lim_{X\to\infty}\mathbb E_X Y_j(d)
                        =\kappa_{m,r}\#\mathrm{Ш}(A).}                   \tag{5}
```
Indeed $`t_j=r`$ eventually and $`v_j`$ in the law reaches $`e`$ almost surely, giving the required limit of $`\theta_j`$.

In this case the two limits in (5) can also be **interchanged**, or taken with arbitrary joint growth. For each twist, the spaces $`V_j(B)`$ decrease and stabilize. Once stabilized the corresponding pairing is zero by the radical formula. The same is true for the original curve. Thus (1) gives eventual stabilization of $`Y_j(d)`$ for each $`d`$, with eventual value denoted $`Y_\infty(d)`$. Once the original counts and spaces have stabilized after normalization, and $`v_k=e`$, we have $`Y_j(d)=Y_\infty(d)`$ for all $`j\ge k`$. Indeed dimensions never drop below $`e`$ by alternation and the spaces are nested. For those $`j`$,
```math
Y_\infty(d)=\#\mathrm{Ш}(A)
                       |V_\infty(A)\cap V_k(B)|^2 .
```
The remaining proportion has limiting upper bound $`\Pr_{\rm law}(v_k>e)\to0`$ as $`k\to\infty`$. Uniform boundedness and (3) now give the joint limit. This uses no finiteness hypothesis on the varying twists. In even dimension the eventual ratio equals the original Sha order on a subfamily of relative density one. In odd dimension it equals that order or four times it, depending on whether the eventual line is outside or inside $`V_\infty(A)`$. Finite Sha for $`A`$ identifies the latter space with the rational Kummer image.

## 4. Using the same real weights as the analytic test

Let $`s>1`$ be real and $`g`$ a bounded finite function of local quadratic signs. Use the shell above. Subject to [`cassels-mean.md`](cassels-mean.md) (1), its product version and §3 above,
```math
\lim_{\substack{j\to\infty\\ X\to\infty}}
       \mathbb E_X\big[Y_j(d)\, g(\chi_d)L(A_d,s)\big]
    =\kappa_{m,r}\#\mathrm{Ш}(A)\ \mathbb E[g(x)\mathcal A(s)] .          \tag{6}
```
Indeed for each fixed $`k`$, (1) makes $`Y_k`$ a bounded function of the finite pairing path, so that the mean note applies after separating its finitely many values. For $`j\ge k`$ large the difference from $`Y_k`$ is supported on $`v_k>e`$. Its contribution against the displayed weights is bounded by a fixed constant times $`\Pr_X(v_k>e)^{1/2}`$ by the second moment at $`s>1`$. Thus the same joint limiting argument works. It also works for $`Y_\infty`$, and the uniform exponential tail in the test $`\mathcal F`$ of the mean note permits this test as $`g`$. The argument does not bound the second moment uniformly as $`s\downarrow1`$.

In particular take $`r`$ also equal to the positive analytic rank and put
```math
G_A=\frac{\Omega_A\,\operatorname{Reg}_A P_A}{t^2}.
```
For the original strong BSD statement the following is an equivalent comparison under the indicated hypotheses:
```math
\lim_{s\downarrow1}\lim_{\substack{j\to\infty\\ X\to\infty}}
 \frac{\mathbb E_X\!\left[L(A_d,s)
       \left(\mathcal F(d)-G_A\,Y_j(d)/\kappa_{m,r}\right)\right]}
      {\mathbb E_X L(A_d,s)}=0.                                    \tag{7}
```
In fact the two terms evaluate separately to $`L^{(r)}(A,1)/r!`$ and $`G_A\#\mathrm{Ш}(A)`$ by (5) of the mean note and (6) above. All finite Selmer counts in the test on the left of (7) are over the quadratic field or on the twist. The fundamental issue remains the cancellation in (7). Formula (6) shows why merely imposing further finitely many signs will not compute that cancellation.

## 5. Finite calculations

The C++20 check [`cassels-quadratic-check.cc`](../checks/cassels-quadratic-check.cc) passed with GCC 16.2.1, optimization level two, the extra and pedantic warnings, and the undefined behavior sanitizer. It tested 1,872 finite kernel counts. For two even alternating matrices $`P,Q`$ it constructed the integral block matrix with diagonal blocks $`(P+Q)/2`$ and off-diagonal blocks $`(P-Q)/2`$, then enumerated the kernel and compared it with (1) using the two separate layer calculations. It also tested 90 conditional means from 29,032 subspace and form choices through dimension five. These checks concern finite modules, without constructing Galois fields or computing any actual Selmer group.
