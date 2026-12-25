# Removing all four exceptional towers from the real height formula

Let $`E:y^2=x(x-10)(x-17)`$, $`N=19040=2^5\cdot5\cdot7\cdot17`$, and let $`f`$ be the normalized newform of $`E`$. Keep the period $`\Omega_E`$, $`K=\mathbb Q(\sqrt{-3})`$, $`\chi`$, $`\theta,D`$, the split multipliers $`\mathcal A,\mathcal B`$, their level $`b_0`$, $`L=3Nb_0`$, and $`Z=\prod_{l\mid b_0}\#E(\mathbb F_l)`$ of [`marked-green.md`](marked-green.md) and [`marked-spectrum.md`](marked-spectrum.md). We change the dilation of the second factor to
```math
A=N\cdot5^2\cdot17^2,\qquad L^*=3Ab_0 .
```
A different finite Fourier test then telescopes the powers of $`2,3,5,17`$ in the prime series. The very small terms needed at the ends of the telescopes are annihilated by a single fixed Hecke polynomial. At 3 there is an additional finite holomorphic term.

The resulting formula (6) has a logarithmically averaged height tail only at odd powers of **new** inert primes. It replaces the formula of [`marked-height-tail.md`](marked-height-tail.md) for purposes of removing all the infinite exceptional families. The earlier formula keeps the smaller level and smaller support restrictions. This argument does not require the separate ramified-prime tower of [`marked-three-tower.md`](marked-three-tower.md) or a calculation at any nonsplit Cartan level. Section 7 describes the remaining hypotheses.

## 1. Notation and statement

For a dilation $`a`$ define
```math
\begin{aligned}
     X_0&=\mathcal A\theta, & X&=\mathcal A D,\\
     Y_{a,0}&=\mathcal B V_a\theta, & Y_a&=\mathcal B V_a D,\\
     H[a]&=\operatorname{pr}(X Y_a),&
     g[a]&=X^+Y_a^+,\\
     H_h[a]&=\operatorname{pr}\big((V_h X_0)Y_a+X(V_hY_{a,0})\big),&
     \Theta_h[a]&=(V_hX_0)Y_{a,0}+X_0(V_hY_{a,0}).
 \end{aligned}
```
Here $`V_d F(z)=F(dz)`$, $`+`$ on individual factors takes positive Fourier modes, and $`\operatorname{pr}`$ is the weight-two holomorphic cusp projection at $`3ab_0`$ or $`3ab_0 h`$ respectively. Denote the individual rows of $`H_h[a]`$ and $`\Theta_h[a]`$ by superscripts 1 and 2. We allow $`h=1`$ in these definitions. On sequences use $`(U_l v)_n=v_{ln}`$. Put
```math
\begin{gathered}
       F_2=(1-U_2^2)(1-U_2^2/4),\quad
       F_3=1-U_3,\quad F_5=1-U_5^2,\quad F_{17}=1-U_{17}^2,\\
       c_p=p^{-2}-1\quad(p=5,17),\qquad C_\ast=c_5 c_{17}.
 \end{gathered}                                                       \tag{1}
```

Take $`P_f`$ to be a rational polynomial in good split Hecke operators giving projection onto the $`f`$-isotypic space at the **fixed** level $`L^*\cdot 2^3\cdot5\cdot17`$. Section 1 of [`marked-height-tail.md`](marked-height-tail.md) proves the required separation verbatim since this level still has exponent one at 3. In particular the quadratic twist of $`f`$ by $`\chi`$ has too large an exponent there. The same polynomial gives the $`f`$-isotypic projection at every divisor level containing $`N`$. Extend its action to sequences by the usual good Hecke coefficient rules. Define
```math
\begin{aligned}
    A_f^*&=\prod_{l\mid 3b_0}(l+1+a_l(f)),&
    S(v)&=A_f^*(P_f v)_1,\\
    \mathfrak t&=S F_2 F_3 F_5 F_{17},&
    \mathfrak t_{(p)}&=S\!\!\prod_{q\in\{2,3,5,17\}\setminus\{p\}}\!\!F_q
                                      \qquad(p=5,17).
 \end{aligned}                                                       \tag{2}
```
The support of $`S`$ consists of integers made from split primes away from $`L`$. Let $`B\ge1`$ exceed all indices in these tests, allowing all terms of the products before cancellations.

For $`p=5,17`$ put $`A_p=A/p^2`$, with $`v_p(A_p)=1`$. For $`p\nmid h`$ let
```math
Q_{p,h}=J_p H_h[A_p],\qquad
      \mathscr L_p^*=\operatorname{Av}_Y
                 \sum_{\substack{h\le Y\\p\nmid h}}
                         \lambda_h\,\mathfrak t_{(p)}(Q_{p,h}),       \tag{3}
```
where $`J_p`$ is the entire $`p`$-old projection at $`3A_p b_0 h`$. The weights are $`\lambda_{l^k}=-(1-\chi(l)^k)\log l`$, zero elsewhere, and
```math
\operatorname{Av}_Y v(Y)=\lim_{T\to\infty}
                           \frac1{\log T}\int_1^T v(Y)\frac{dY}{Y}.
```
The expressions (3) admit the fixed-level evaluation of [`marked-fixed.md`](marked-fixed.md) (1), with $`N`$ there replaced by $`A_p`$ and with the displayed test. In particular their fixed quaternion parameters are $`A_p/p`$.

Define for all $`h`$
```math
\Phi_h=\mathfrak t(H_h[A])
               -\sum_{\substack{p=5,17\\p\nmid h}}
                       c_p\mathfrak t_{(p)}(Q_{p,h}),\qquad
      B_3=- (\log 3)^2\sum_{j\ge1}
                         S F_2 F_5 F_{17}\big(\Theta_{3^j}[A]\big). \tag{4}
```
The sum defining $`B_3`$ is finite because each product has zero coefficients through $`3^j`$. Write
```math
\mathcal I=\{l^a:\ l\text{ inert prime},\
                                  l\nmid 3N b_0,\ a\ge1\text{ odd}\}.
```
For $`h\in\mathcal I,\ h>B`$, take the two divisors $`Z_i(n)`$ on the diagonal split-Cartan quotient with quaternion parameter $`Ah`$ as in [`marked-norms.md`](marked-norms.md), with base dilation $`A`$ in place of $`N`$. Use the global pairing of [`marked-exceptions.md`](marked-exceptions.md) (3), and put
```math
\mathcal H_h[A](n)=H(Z_1(n),E_0)+H(Z_2(n),E_0).
```
The symbol $`H(\ ,\ )`$ here denotes the absolute Jacobian height, distinct from the cusp projections.

**Theorem under the inputs of §7.** For $`h\in\mathcal I,\ h>B`$,
```math
\Phi_h=\frac1{18}\mathfrak t(\mathcal H_h[A]).       \tag{5}
```
The real comparison is
```math
\boxed{\begin{aligned}
    -2 C_\ast \frac Z{192}\frac{L''(E,1)}{2\Omega_E}
       ={}&-\mathfrak t(g[A])+B_3+
                  \sum_{p=5,17}c_p\mathscr L_p^*\\
         &+\sum_{\substack{h\in\mathcal I\\h\le B}}\lambda_h\Phi_h\\
         &+\frac1{18}\operatorname{Av}_Y
                \sum_{\substack{h\in\mathcal I\\B<h\le Y}}
                              \lambda_h\mathfrak t(\mathcal H_h[A]).
 \end{aligned}}                                                      \tag{6}
```
The separate height cutoff in (6) has nonconstant periodic corrections, described in §6. Its ordinary limit does not exist. Replacing the last line by the mean of $`\sum_{B<h\le Y,\ h\in\mathcal I}\lambda_h\Phi_h`$ gives a purely analytic version, independent of all the local intersection and Jacobian inputs.

## 2. Why the higher dilation still detects the desired scalar

First project $`H[a]`$ onto the $`f`$-isotypic space, writing the result as $`R[a]`$. Every undifferentiated or once-differentiated product at the same dilations has zero projection to this space, including all degeneracy copies of $`f`$. This follows from the primitive Rankin integral of [`marked-spectrum.md`](marked-spectrum.md) §3, since $`L(f,s)`$ has a double zero at 1. Its reductions multiply by regular functions and the local Euler corrections have no poles. The argument applies as well to $`H_h[a]`$ at any of the levels used in the fixed projector. If the dilation $`h`$ is on the first factor, use the reduction of the two dilates in that section. We only need the latter vanishing at $`h=1`$ or at powers of the inert primes $`2,5,17`$ dividing the fixed enlarged level.

Fix $`p=5`$ or $`17`$, and $`b`$ prime to $`p`$ such that $`N\mid bp`$ and $`bp^3\mid A`$. Use the embeddings $`I,K`$ of [`marked-local.md`](marked-local.md) §1 between consecutive levels in the $`p`$-tower, $`I v=v,\ K v=pV_p v`$. Here the embedding $`K`$ is distinguished from the quadratic field by its argument. The two traces and the double vanishing give
```math
I^* R[bp^3]=p^{-1} I R[bp],\qquad
                K^* R[bp^3]=p^{-1} K R[bp].                        \tag{7}
```
Indeed the first derivative of the coefficient $`\tau_p`$ of the trace leaves a product of derivative order at most one and $`\tau_p(0)=0`$. In the transform by the prime-power Atkin–Lehner operator the lower term has sign $`(-1)^3(-1)^1=1`$. Projection to the good Hecke system commutes with these maps.

Since $`f`$ has conductor exponent one at $`p`$, $`R[bp^3]`$ belongs to the sum of the old images. Apply the commuting old projections of [`marked-local.md`](marked-local.md) (4) and $`K^*I=U_p`$ at positive lower exponent, obtaining
```math
R[bp^3]=p^{-2} II R[bp]+p^{-2} KK R[bp]
                                      -p^{-3} I K U_p R[bp].
```
Consequently for $`p\nmid n`$,
```math
R[bp^3](n)=p^{-2}R[bp](n),\qquad
      R[bp^3](p^2 n)=R[bp](n).                                    \tag{8}
```
In the second equality the first and third terms cancel exactly. Formula (8) applied at 5 and 17 accounts for $`C_\ast`$ in (6).

Finally $`R[N]`$ is given by (4) of [`marked-height-tail.md`](marked-height-tail.md), with the sum of the normalized oldvectors over all subsets of primes of $`3b_0`$. At good split support the only contribution is $`f`$, at three times that support it is $`a_3(f)+3=3`$ times that contribution. Indeed $`E(\mathbb F_3)`$ consists of the three points with $`y=0`$ and infinity. The additional factors of 2 in $`F_2`$ contribute zero on $`R[N]`$, since $`a_2(f)=0`$ and the extra dilations are odd. Thus
```math
\mathfrak t(H[A])
          =-2C_\ast\,\mathcal T(H[N])
          =-2C_\ast\frac Z{192}\frac{L''(E,1)}{2\Omega_E}.          \tag{9}
```
In particular the negative sign at 3 and the two nonzero factors $`c_p`$ are essential. Although $`1-U_p^2`$ kills $`f`$ itself at the two multiplicative primes, the tested projection at the raised level has the different coefficient ratio (8).

## 3. Four telescopes

The analytic prime-order comparison of [`marked-three.md`](marked-three.md) gives
```math
\mathfrak t(H[A])=-\mathfrak t(g[A])
                               +\sum_h\lambda_h\,\mathfrak t(H_h[A]).
                                                                        \tag{10}
```
The shift estimates apply with the same fixed split multipliers. The new dilation has the same prime support and character as $`N`$, and the arguments use only fixed dilates prime to 3, with the split auxiliary primes disjoint from them. In particular the positive convolution in (10) is subtracted once. Taking the logarithmic mean of its cutoff, the mean of the subtracted $`Q_{p,h}`$ terms in (4) is given by (3). To apply [`marked-fixed.md`](marked-fixed.md) note that $`\mathfrak t_{(p)}`$ kills the $`p`$-old subspace at the base level $`3A_p b_0`$. The split projector separates $`f`$ from all these systems since $`p\parallel N`$ and none of them ramifies at $`p`$.

For any $`q\in\{2,3,5,17\}`$ let $`\Psi_q(k)`$ be the expression for $`\Phi_{q^k}`$ with the following conventions.
1. Remove the factor $`1-U_q^2`$ for $`q\ne3`$, or $`1-U_3`$ at $`q=3`$, from every test occurring in (4). In particular the $`1-U_2^2/4`$ factor remains when $`q=2`$.
2. In the inner sum use the primes $`p=5,17`$ different from $`q`$, including when $`k=0`$.

We have $`\Psi_q(k)\to0`$ as $`k\to\infty`$ through the powers in the weight support. In fact the complete projected coefficients are absolutely summable along each of these towers by [`marked-shifts.md`](marked-shifts.md) (5), since for fixed Fourier support the finite convolutions vanish at sufficiently high powers. The same is true of the subtracted $`Q_{p,h}`$ terms for $`p\ne q`$ by the absolute bound in [`marked-fixed.md`](marked-fixed.md) §3. The tests with the factors omitted are also fixed finite tests. These bounds concern powers at a **fixed** prime, so no interchange of the prime sum with the local $`Q_p`$ series is used here.

### The inert primes in the base dilation

For $`q=2,5,17`$ let $`r=v_q(A)`$, equal to $`5,3,3`$ respectively. The inner tests defining $`\Psi_q`$ use only indices with even $`q`$-valuation $`e\le r-3`$. We claim for every odd $`k\ge r`$ that
```math
\Phi_{q^k}=\Psi_q(k)-\Psi_q(k-2).           \tag{11}
```

To see this, first take any index $`n`$ of the indicated valuations. The row-1 coefficients of $`H_{q^k}[A]`$ at $`q^2 n`$ and of $`H_{q^{k-2}}[A]`$ at $`n`$ are zero. In the first product both inputs have indices divisible by $`q^r`$, and in the other both have indices divisible by $`q^{r-2}`$. This applies to positive and negative modes. In row 2, in the notation $`a(j)`$ for the coefficients of $`X_0`$, $`x(j)`$ for the positive coefficients of $`X`$, we use
```math
a(q^2 j)=a(j),\qquad
          x(q^2 j)-x(j)=-2\log q\,a(j/q).                           \tag{12}
```
These follow from $`r_K(m)=\sum_{d\mid m}\chi(d)`$ and the prime-power expansion of $`x`$ in [`marked-green.md`](marked-green.md) §2. The multipliers of $`X_0`$ are coprime to $`q`$. In the finite convolution at $`q^2 n`$, divide both mode indices by $`q^2`$. The index $`j`$ of the first factor after division has valuation $`e`$, since the new second index is still divisible by $`q^{r+k-2}`$. Therefore $`a(j/q)=0`$ by the even valuation and the inert norm condition. In the negative contribution use the first identity in (12) and
```math
w_{q^2 n,U}(q^2 m)=w_{n,U/q^2}(m).
```
Taking the individual Green limits proves the exact row-2 recurrence. There is no size restriction on $`n`$ in this argument.

The same recurrence holds for the holomorphic products in $`Q_{p,h}`$ with $`p\ne q`$. Indeed (4) of [`marked-fixed.md`](marked-fixed.md) expresses these terms by a linear combination of their $`p`$-shifted theta coefficients. The shifts preserve $`e`$; the second dilation after removing the $`p`$-part has the same $`q`$-valuation $`r`$. The preceding proof uses only $`a(q^2j)=a(j)`$ in row 2 for theta products, and the shifts converge absolutely at fixed $`h`$. This proves (11).

For $`1\le k<r`$ odd, $`\Phi_{q^k}=0`$, and $`\Psi_q(r-2)=0`$ as well. All the levels in question divide the fixed enlarged level in (2). The $`H_{q^k}[A]`$ have zero $`f`$-projection by the first-derivative vanishing in §2, and the $`Q_{p,q^k}`$ are $`p`$-old at exponent one. The split projector commutes with every displayed $`U`$ on these levels. Since $`\lambda_{q^k}=-2\log q`$ for all the odd $`k`$, summing (11) proves
```math
\sum_{k\ge1,\ k\ {\rm odd}}\lambda_{q^k}\Phi_{q^k}=0
                                      \quad(q=2,5,17).              \tag{13}
```

### The prime 3

Now $`a(3j)=a(j)`$ and $`x(3j)=x(j)-\log3\,a(j)`$, and the corresponding two identities hold on the $`Y`$ side since $`3\nmid A`$. The positive convolutions and the rescaled Green kernels give, for $`k\ge1`$,
```math
U_3 H_{3^k}[A]=H_{3^{k-1}}[A]
                                   -\log3\,\Theta_{3^{k-1}}[A].
```
For $`Q_{p,h}`$ one uses the undifferentiated recurrences only, obtaining $`U_3 Q_{p,3^k}=Q_{p,3^{k-1}}`$ by the same $`p`$-shift argument as above. Thus
```math
\Phi_{3^k}=\Psi_3(k)-\Psi_3(k-1)
                    +\log3\, S F_2 F_5 F_{17}(\Theta_{3^{k-1}}[A]).
```
The boundary $`\Psi_3(0)`$ and the test on $`\Theta_1[A]`$ are zero by the same fixed-level vanishing. Multiplying by $`-\log3`$ and summing gives exactly $`B_3`$ in (4). This proves the analytic form of (6) using (9) and (10).

## 4. The local comparison for $`h\in\mathcal I,\ h>B`$

Apply the absolute Néron comparison (5) of [`marked-exceptions.md`](marked-exceptions.md) to each row at quaternion parameter $`Ah`$. All tested indices $`n`$ satisfy $`n<h`$, so all the finite norm counts $`L_{i,w}(n)`$ are zero. In particular $`d^i_{h,n}=0`$ in the original positive convolution. We need the actual local symbols, including vertical corrections. In §5 we treat the prime 3.

### Good and split places

At a good inert prime $`w`$ the test indices are prime to $`w`$. A meeting of the reductions would give an element of the definite norm list of [`marked-good.md`](marked-good.md) §3 with the same nonzero split weight. Its equation is either
```math
h\mathrm N(x)+A w\mathrm N(y)=n,
                   \qquad\text{or}\qquad Ah\mathrm N(y)+w\mathrm N(x)=n .
```
The first forces $`x=0`$, the second $`y=0`$. Either gives zero weight. Thus no lift-length calculation is needed. At a good split prime the ordinary centralizer argument of [`marked-good.md`](marked-good.md) §2 gives zero when $`w\nmid n`$. When $`w\mid n`$ one can use directly the same reduction argument with the isogeny extended over a field of good reduction, as in §5 below. A meeting would give a reduced endomorphism in $`K`$, hence with zero off-diagonal coordinate at the auxiliary split markings away from the residue characteristic, contradicting the weight. In these comparisons one uses the principal marked cover or the diagonal quotient with the usual normalized base subtraction. The degree-zero vertical term on a smooth connected fiber is zero. At 7 and at each auxiliary split prime the arguments of [`marked-split.md`](marked-split.md) apply unchanged, since none divides a tested index and $`A`$ has the same exponent one at 7 and no auxiliary factors.

### The division primes from $`A`$

For $`p=2,5,17`$ write $`r=v_p(A)`$, and start with $`p\nmid m`$ such that the indicated indices are tested. For $`0\le2j\le r-1`$, the local symbols at the order of exponent $`r`$ satisfy
```math
I_{v,r}(Z_{r,i}(p^{2j}m),E_{0,r})
        = I_{v,r-2j}(Z_{r-2j,i}(m),E_{0,r-2j})
        = p^{1-r+2j}I_{v,1}(Z_{1,i}(m),E_{0,1}).                    \tag{14}
```
Here the subscript $`s`$ uses the parameter $`Ah/p^{r-s}`$, and $`v\mid p`$ in $`K`$. The first step uses the divisor pullback of [`marked-core.md`](marked-core.md) §3. To allow an intermediate index divisible by $`p`$, note that at exponent $`s\ge3`$ a local element in $`\mathcal O+\mathcal O j_s`$ of norm valuation $`2a<s`$ is precisely $`p^a`$ times a unit at exponent $`s-2a`$. This follows from the minimum of the two norm valuations of opposite parity. For the second row first divide by $`j_s`$ as in that proof. Hence the full pullback from $`s-2a`$ follows in one step, with the same split weights and no elliptic ramification on the principal cover.

The second equality in (14) is the core scaling argument of [`marked-core.md`](marked-core.md) §4, applied also to $`p=5,17`$. All three primes are inert and the local order has odd exponent. In the first row a common bottom vertex would require
```math
h\mathrm N(x)+(A/p^r)\mathrm N(y)=m,
```
impossible for nonzero weight since $`m<h`$. In the second row the bottom vertex colors already differ. The level degrees, constant toric ranks and separation argument of that note therefore give (14) at all three primes.

At 2 the symbols at $`m,4m,16m`$ are proportional to $`1,4,16`$, so the test $`F_2`$ kills them. For $`p=5,17`$ the difference at $`m,p^2m`$ has factor $`p^{-2}-1=c_p`$ relative to the bottom symbol. The latter is given by [`marked-division.md`](marked-division.md) (1) applied at $`A_p h`$, since $`p\parallel A_p`$. The finite count there is zero. With the residue degree two in the absolute global comparison, the tested discrepancy times $`\log p`$, summed over both rows, is therefore
```math
36 c_p\,\mathfrak t_{(p)}(Q_{p,h}).           \tag{15}
```
All other filters commute with these two-index calculations, since the other dilations are prime to $`p`$.

### The moving division prime

For $`h=l^a\in\mathcal I`$, $`l\nmid n`$ at each tested index. Both rows have the opposite vertex color from the test at the bottom exponent of $`l`$. Hence the scaling argument of [`marked-core.md`](marked-core.md) §5 gives the bottom symbol times $`l^{1-a}`$. The finite count at the bottom is zero already by $`l\nmid n`$. By [`marked-division.md`](marked-division.md) (1) the discrepancy at $`l`$ is therefore determined by the $`l`$-old projection at level $`L^*l`$. Just as in [`marked-height-tail.md`](marked-height-tail.md) §2, its value under $`\mathfrak t`$ is zero. Indeed the $`l`$-dilated vector contributes nothing at these indices, and the undilated vector is obtained from $`X_0Y_{A,0}`$ by rational functions of $`T_l`$ times $`\log l`$. That product has zero $`f`$-projection by the central vanishing. This argument allows $`l\le B`$ when the power $`l^a`$ itself exceeds $`B`$.

## 5. Small indices divisible by the ramified prime

The support now includes $`3m`$, so the comparison restricted to $`3\nmid n`$ in [`marked-three-local.md`](marked-three-local.md) is insufficient. We use the stronger **size** restriction $`n<h`$. In that range both the horizontal and vertical intersections at 3 vanish without a lifting calculation.

Work on the principal split cover with the two-component cyclic-level model of [`marked-three-local.md`](marked-three-local.md) §1. The quaternion parameter is $`D'=Ah\equiv1\bmod3`$. Let $`\mathcal O=\mathcal O_K`$ and $`b_1=h,\ b_2=D'`$. Over a sufficiently large finite extension use the proper smooth integral moduli of the underlying objects after forgetting cyclic level 3. The generic isogeny of the underlying objects for
```math
\alpha\in b_i\mathcal O+\mathcal O j,\qquad
             \operatorname{nrd}\alpha=b_i n,\qquad j^2=D'
```
extends on the abelian schemes by the Néron mapping property, also when $`3\mid n`$. Its reduction is an isogeny, since the quasi-inverse with denominators cleared also extends and the two compositions are multiplications by a nonzero integer. The markings and Tate maps away from 3 are unchanged by specialization. In particular all sources reduce to supersingular underlying objects and hence to nodes on the cyclic model. This argument does not need the isogeny to be an isomorphism of 3-divisible groups.

A meeting at the node of the test CM point gives an isomorphism of the reduced underlying marked objects there. Compose its inverse in the appropriate direction with the reduced isogeny to obtain an endomorphism $`\beta`$ of the reduced CM object. Its reduced norm is $`b_i n`$, as can be tested away from 3. By the definite comparison of [`marked-three-local.md`](marked-three-local.md) §3 and [`marked-good.md`](marked-good.md) §3, it lies in $`K+KJ,\ J^2=-D'`$ and satisfies the original lattice and weight conditions away from 3. At 3 this definite order $`\mathcal O_3+\mathcal O_3J`$ is maximal division, since $`-D'\equiv-1\bmod3`$. This follows exactly as for the bottom order of [`marked-three-tower.md`](marked-three-tower.md) §1, or from the valuation ring of the unramified quadratic subfield generated by $`J`$ and the uniformizer $`\sqrt{-3}`$. Thus at 3 integrality follows from its norm alone. Since $`3\nmid b_i`$, no further local lattice condition is required there. Consequently
```math
\beta=b_i x+yJ,\quad x,y\in\mathcal O,\qquad
                  b_i^2\mathrm N(x)+D'\mathrm N(y)=b_i n .
```
For $`i=1`$ this gives $`h\mathrm N(x)+A\mathrm N(y)=n`$; for $`i=2`$ it gives $`D'\mathrm N(x)+\mathrm N(y)=n`$. In either case $`x=0`$, which has zero split weight. Therefore no nonzero-weight source meets this node.

For the vertical correction one must allow different ramification depths for the remaining nodes. Over an extension of absolute ramification index $`e`$, the resolution of each edge $`xy=3`$ is a chain of $`e-1`$ inserted components between the two main components. Every source meets an interior position $`1\le j<e`$ on such a chain. Let $`s_{y,j}`$ be the total signed multiplicity there at node $`y`$, using the same main component as the initial endpoint for every chain. The split deck action preserves both main components, since it preserves the connected or étale type of the cyclic line. It therefore preserves the position $`j`$. The source divisor has zero deck average by the split-weight sum, so
```math
\sum_y s_{y,j}=0
                              \qquad(1\le j<e).
```
Take zero vertical coefficients at the main components and solve
```math
2v_{y,j}-v_{y,j-1}-v_{y,j+1}=s_{y,j},
                            \quad v_{y,0}=v_{y,e}=0 .
```
The solution exists uniquely on each chain, and $`\sum_y v_{y,j}=0`$ by the zero-sum relation. The endpoint intersection equations are therefore satisfied as well. On the entire test chain the coefficients are zero. Take the normalized test subtraction over a general ordinary point, so its lifts meet only the main components and do not meet sources. Both parts of the local pairing now vanish, including after restoring absolute valuation units. Descent by the projection formula gives
```math
I_v(Z_i(n),E_0)=0
                                 \quad(v\mid3,\ n<h).               \tag{16}
```
Only the specified supported indices are required. The proof uses no formula for the horizontal length of a pair reducing to a common node.

By (15) and (16) the only terms left in the test on the absolute Néron comparison are $`36\mathfrak t(H_h[A])`$, $`2\mathfrak t(\mathcal H_h[A])`$, and the two terms (15). This proves (5). Inserting it in the analytic comparison proves (6).

## 6. The separate height cutoff still oscillates

Let $`P^*_{n,p}(Y)`$ be (1) of [`marked-jumps.md`](marked-jumps.md) using $`M=A_p/p`$ in the densities of [`marked-moving.md`](marked-moving.md). The mean of the cutoff
```math
V(Y)=\sum_{\substack{h\in\mathcal I\\ B<h\le Y}}
                              \lambda_h\mathfrak t(\mathcal H_h[A])
```
exists by (6), and
```math
V(Y)=\operatorname{Av}V+
                   72\sum_{p=5,17} c_p\log p\
                        \mathfrak t_{(p)}((P^*_{n,p}(Y))_n)+o(1).    \tag{17}
```
Indeed the full $`H_h[A]`$ sum converges in ordinary order. The correction for each $`Q_{p,h}`$ sum is $`-4\log p`$ times its tested $`P^*`$ by [`marked-moving.md`](marked-moving.md). The finite and absolutely summable terms do not affect these corrections. Subtracting the two sums with the factors $`c_p`$ and multiplying by 18 yields (17).

Here the old nonconstancy criterion with $`\mathfrak t(f)`$ cannot be applied directly, since our filters kill $`f`$ at the unraised dilation. We give the jump check. Fix $`p=5`$ or $`17`$ and write $`q`$ for the other. In the jump formulas (2)–(6) of [`marked-jumps.md`](marked-jumps.md) the new parameter is $`M=2^5\cdot7q^3`$. The $`p`$-valuation is zero throughout $`\mathfrak t_{(p)}`$, and $`s_2\in\{0,2,4\}`$, $`s_3\in\{0,1\}`$, $`s_q\in\{0,2\}`$. Take $`t=1`$ in those formulas so the orientation is 1. Take $`b=1`$ for the threshold at 3, retaining just $`s_3=1`$ with nonzero constant probability factor. Use $`d_2=5`$ minus $`d_2=3`$ to retain $`s_2=0`$. At $`q`$ use $`d_q=3`$ minus $`d_q=1`$. Indeed, for $`s=0,2`$ the two factors in (3) of that note give
```math
F_{1,q}(s,3)-F_{1,q}(s,1)=\mathbf1_{s=0},
```
since $`E_q(0)=1`$ on these even valuations for $`w>s`$, and the other factor is $`r_q(w-3)`$. At 7 and the remaining primes the same finite triangular combinations as in [`marked-jumps.md`](marked-jumps.md) §3 apply. Thus one can prescribe the coefficients $`a_m(f)`$ on the remaining split support $`m`$, after division by a common nonzero tail product. The test on the resulting vector is $`-S(f)=-A_f^*\ne0`$, from the $`-U_3`$ term. This gives a nonzero derivative jump of each of the two tested periodic functions. Their nonzero frequencies in $`\log Y`$ are disjoint by unique factorization, and both $`c_p`$ are nonzero. Hence (17) admits no ordinary limit.

## 7. Dependencies and remaining problem

For clarity, the analytic and arithmetic assertions have different inputs.

* Equations (9)–(13), the 3-telescope and the analytic version of (6) use the Rankin integral and period normalization of [`marked-eisenstein.md`](marked-eisenstein.md) and [`marked-green.md`](marked-green.md), the prime-order convergence in [`marked-shifts.md`](marked-shifts.md) through [`marked-three.md`](marked-three.md), the trace and Gram calculations of [`marked-spectrum.md`](marked-spectrum.md) and [`marked-local.md`](marked-local.md), the mean comparison of [`marked-moving.md`](marked-moving.md) and [`marked-fixed.md`](marked-fixed.md), and split Hecke separation as in [`marked-height-tail.md`](marked-height-tail.md) §1. All level changes are by fixed factors. The analytic part of [`marked-fixed.md`](marked-fixed.md) only requires the cusp projection and its coefficient bounds. Its additional fixed-surface interpretation of (3) uses the Green comparison at $`A_p/p`$, still a division-algebra parameter because two inert exponents remain odd. The jump claim uses the density and jump formulas of [`marked-moving.md`](marked-moving.md) and [`marked-jumps.md`](marked-jumps.md) with the changed $`q`$-exponent checked in §6. The split projector uses the standard characteristic-zero Galois representations and open-image and conductor inputs of [`marked-height-tail.md`](marked-height-tail.md).
* For (5) use the canonical models and Hecke compatibilities of [`marked-norms.md`](marked-norms.md), absolute Néron-symbol conventions of [`marked-exceptions.md`](marked-exceptions.md) and local moduli, integral order and uniformization inputs of [`marked-good.md`](marked-good.md), [`marked-split.md`](marked-split.md), [`marked-division.md`](marked-division.md) and [`marked-core.md`](marked-core.md) **at the indicated fixed raised exponents**, including exponents three at 5 and 17. For the old-projection comparison at a maximal division prime one uses the full Hecke-orbit argument of [`marked-division.md`](marked-division.md). Its intermediate indices need not be below $`h`$. Use the Čerednik–Drinfeld, toric rank and compatible semistable skeleton inputs of [`marked-core.md`](marked-core.md) at all the inert division primes, in particular at 2. For orientation on these theories see also the references in [`marked-three-tower.md`](marked-three-tower.md) §2 on classical maximal-order uniformization, semistable skeleta and monodromy. The local norm on the order units here is surjective at every division prime in these arguments, so no extra norm component or quadratic twist count arises.
* At the prime 3 only the two-component fine cyclic model of [`marked-three-local.md`](marked-three-local.md) §1, its underlying good moduli and supersingular endomorphism comparison are required. For isogenies whose norms are divisible by the residue characteristic at 3 or at a good split prime, the required form of the moduli input is the underlying proper good model with prime-to-characteristic markings after finite extension. The generic lattice isogenies extend as in §5. We do not assume that their sources are canonical lifts when the degree is divisible by the residue characteristic. The good and ramified lifting-depth formulas, branch differential and local power-series obstruction of the earlier notes are unnecessary in this tail range. No first-level Drinfeld torsor, no stable model at nonsplit Cartan level and no Euler-factor normalization of a Gross–Zagier formula enter (5).

The named geometric inputs are conditional in the same sense as in the cited notes. In particular their simultaneous level and CM marking conventions are not verified here from original integral-model references. The algebraic cancellation of the four exceptional towers requires none of them. It does not express the remaining height mean or fixed corrections through the two independent rational points of $`E`$. To obtain the desired strong formula, one would still have to evaluate the full right side of (6) as $`-2 C_\ast Z R_E/192`$, with $`R_E`$ the rational-point regulator.
