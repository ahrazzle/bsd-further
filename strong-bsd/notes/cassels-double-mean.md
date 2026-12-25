# A rank-one average with a quadratic Selmer denominator

Proof attempt. The aim is to use arithmetic weights at the actual center and a ratio of finite Selmer counts over two fields. This replaces the iterated real shift in (7) of [`cassels-quadratic.md`](cassels-quadratic.md) with a second twist variable. It yields another explicit test for strong BSD. The test has not been evaluated independently of the analytic expansion.

The analytic inputs are those of [`prime-spectrum.md`](prime-spectrum.md) §2, including its Dedekind ERH hypothesis, and the symmetric-square regularity used in [`selmer-sign-trace.md`](selmer-sign-trace.md) §3. For the arithmetic interpretation use the low-corank rank and finiteness statements and the full rank-one formula as in [`cassels-signs.md`](cassels-signs.md) §7. The varying Selmer law is the proposal in [`cassels-intrinsic.md`](cassels-intrinsic.md). These inputs are not independently established here.

## 1. The test

Let $`A/\mathbb Q`$ have full mod-two image, equal positive algebraic and analytic rank $`r`$, and initially finite Sha. Put $`m=\dim V`$ for $`V=\operatorname{Sel}_2(A)`$, $`e=m\bmod2`$, $`t=\#A(\mathbb Q)_{\rm tors}`$, $`P_A=\prod_p c_p(A)`$. When $`m`$ is even suppose $`p_0`$ is an odd multiplicative prime of odd minimal discriminant valuation. Use the full period $`\Omega_A`$, the full logarithmic canonical $`x`$-height $`h`$, its regulator $`R_A`$, and $`C_A=L^{(r)}(A,1)/r!`$.

Take $`H=24N_A`$, enlarged if necessary for the fixed prime conditions below. Write $`L_H=\prod_{p\mid H}L_p(A,1)`$; let $`L_H^\eta`$ be that same product with local quadratic signs $`+1`$ except at $`p_0`$ if $`m`$ is even, where the sign is $`-1`$. Fix
```math
0<\beta<1-\frac8{3\pi},\quad
  \alpha,\gamma>0,\quad \alpha/2+\gamma<\beta,\qquad
  X=(\log Y)^\alpha,\quad T=\gamma\log\log Y .
```
Let $`\mathcal D_X`$ be the squarefree $`d\in(X,2X]`$ congruent to 1 modulo $`H`$ with only three-cycle prime divisors. Set $`K_d=\mathbb Q(\sqrt d)`$, and use the notation $`S_n`$ of the quadratic note for finite Selmer counts. Let $`N=N_j=2^{j-1}\operatorname{oddpart}(j!)`$, with $`j\to\infty`$ at any rate as $`Y\to\infty`$. Use the coefficient
```math
B_j(d)=\frac{t\,S_N(A_d)}{S_{2N}(A/K_d)} .
```
The letter $`B_j(d)`$ in this note is a positive ratio, distinct from the pairing notation elsewhere. Put
```math
\kappa^-_{m,r}=1-\frac34
             \frac{(2^r-1)(2^e-1)}{2^m-1} .
```
In particular $`\kappa^-_{m,r}=1`$ when $`m`$ is even.

For each $`d`$ select a set of primes $`\mathcal P_d`$ of density $`\delta_d>0`$ from a fixed finite list by §2. For $`q`$ in it the curve $`A_{dq}`$ has rank one and elementary two-primary Sha. Fix a smooth nonnegative $`\Phi`$ supported in $`(1,2)`$ of integral one. For a function $`f`$ of $`q`$ define
```math
\mathcal W_d(f)=\frac1{2\delta_d Y\log Y}
     \sum_{q\in\mathcal P_d}(\log q)\Phi(q/Y)
     \frac{P_{A_{dq}}R_{A_{dq}}\#\mathrm{Ш}(A_{dq})}
          {\#A_{dq}(\mathbb Q)_{\rm tors}^2\sqrt{dq}}\ f(q).
```
In these sums $`q\nmid dH`$ for large $`Y`$. Let $`w`$ be smooth, compactly supported in $`(-1,1)`$, and identically one near zero. Set
```math
\mathcal T_{N,T}(d,q)=
 \sum_{\substack{l\ {\rm squarefree}\\ (l,H)=1}}
     \chi_{dq}(l)
 \sum_{P,Q\in A(\mathbb Q)}
      w\left(\frac{\log l+\pi h(P)/N^2+\pi h(Q)}{T}\right).
```
Only finitely many terms occur. For $`p\mid d`$ put $`L_p=L_p(A,1)=p/\#A(\mathbb F_p)`$.

My proposed limit is
```math
\boxed{\displaystyle
  \frac{L_H}{\kappa^-_{m,r}P_A L_H^\eta}\,
   \frac1{|\mathcal D_X|}\sum_{d\in\mathcal D_X}
     B_j(d)\left(\prod_{p\mid d} L_p\right)
                    \mathcal W_d(\mathcal T_{N,T}(d,\cdot))
       \longrightarrow
          \frac{C_A t^2}{\Omega_A R_A P_A\#\mathrm{Ш}(A)} .}              \tag{1}
```
The finite expression on the left uses no leading coefficient, period, regulator or Sha order of the original curve. The torsion and rank there are arithmetic data. Strong BSD would make this limit one.

## 2. Choosing the prime classes

Write $`B^{(d)}`$ for the first pairing on the full $`V`$ of $`A_d`$. Fix $`U=V`$ if $`m`$ is odd, or a fixed hyperplane of $`V`$ if $`m`$ is even. Fix an alternating form $`D`$ on $`U`$ with one-dimensional radical. Use the prescribed prime construction of [`cassels-signs.md`](cassels-signs.md) §§1–4 on **the original** $`A`$, taking the matrix shift
```math
J(q)=D+B^{(d)}|_U .
```
Use a three-cycle in the first case and a transposition cutting to $`U`$ in the second. Fix the compatible cyclotomic classes with local signs $`\eta`$ at $`H`$. There are only finitely many possible right sides, so the prime classes and fields can all be fixed before varying $`d`$. The fields are unramified off $`H`$.

The resulting twist $`A_{dq}`$ has two-Selmer group $`U`$ and pairing $`D`$. In fact the prime comparison can still use the original cocycles and scalar primitives on the classes in $`U`$. At $`p\mid d`$, the mod-two local cohomology is zero, and the original representative $`x`$ is a local coboundary $`dt_p`$ in the common module. Use $`t_p`$ as primitive on both curves $`A_d,A_{dq}`$ with the same geometric half. In the comparison the difference of the local correction cochains is the cup of the character of $`q`$ with $`t_p`$, as in (7) of the signs note. It is unramified since $`p\ne q`$ and $`A[2]`$ is unramified, even though the individual curves are bad there. The original scalar primitive is unramified there as well. All other local terms are as in that note: at $`q`$ the same comparison works for an unramified local twist by $`d`$, since the two actions on $`M`$ agree, and at $`H`$ the twist by $`d`$ is split. This explains why $`q`$ need not split at the possibly growing list of primes of $`d`$.

By the low-corank input and alternation the resulting twists have rank one, their Kummer line is the fixed radical and their two-primary groups have order $`2^{\dim U-1}`$. Their full periods are $`\Omega_A/\sqrt{dq}`$. Thus under the full rank-one formula the arithmetic weight inside $`\mathcal W_d`$ is $`L'(A_{dq},1)/\Omega_A`$.

## 3. Uniform prime estimate

For $`p\nmid H`$ write
```math
K_p(z)=\frac{1+p^{-1-2z}}{(1+p^{-1-2z})^2-a_p^2p^{-2-2z}},
   \quad K^H(z)=\prod_{p\nmid H}K_p(z),\qquad
   \mu_l=\prod_{p\mid l}\frac{a_p}{p+1}
```
for squarefree $`l`$ prime to $`H`$. Use symmetric-square continuation at zero. Uniformly for these $`l\le e^T`$ and $`d\in\mathcal D_X`$,
```math
\mathcal W_d(\chi_{dq}(l))
  =\frac{L_H^\eta K^H(0)}{\Omega_A}
       \left(\prod_{p\mid d}K_p(0)^{-1}\right)
        \mathbf1_{(l,d)=1}\mu_l
          +O_\epsilon\big(d^{1/2+\epsilon}(\log Y)^{-\beta}\big).   \tag{2}
```

If $`l`$ meets $`d`$ both terms vanish. Otherwise use the derivative approximate functional equation in [`prime-mean.md`](prime-mean.md) with coefficients $`\lambda_A(n)\chi_d(n)`$ for the form of $`A_d`$. The conductor scale is now $`\sqrt{N_A}\,d q/(2\pi)`$. The prime classes are from the fixed list of §2. For $`nl`$ nonsquare outside $`H`$, apply the smoothed prime estimate (3) there with the additional quadratic sign of $`l`$. This costs $`O(\sqrt Y\log(2nlY))`$ times the kernel seminorm. The latter is bounded by a fixed multiple of
```math
(1+\log^+(dY/n))\min(1,(dY/n)^3)
```
as there. The absolute coefficient bound with logarithmic saving $`\beta`$ in [`prime-spectrum.md`](prime-spectrum.md) §2 holds also after multiplying by $`\chi_d(n)`$. Dyadic summation about $`dY`$ gives total error $`O(\sqrt d\,(\log Y)^{-\beta})`$ after normalization. In particular this step does not use a Chebotarev estimate with growing base field.

For diagonal terms the series in the Mellin integral, including the external $`\chi_d(l)`$, is
```math
L_H^\eta(z)K^H(z)\prod_{p\mid d}K_p(z)^{-1}
                  \prod_{p\mid l}\frac{a_p p^{-1-z}}{1+p^{-1-2z}} .
```
Here the superscript at $`H`$ retains its fixed signs at $`1+z`$. Indeed the two signs from $`d`$ multiply to one on the surviving diagonal. The factors at $`d`$ are deleted because the coefficients vanish at multiples of those primes. A missing $`q`$ term on the diagonal has $`q^2\mid n`$, negligible since $`d`$ is at most a power of $`\log Y`$. The $`l`$-product is uniformly bounded down to $`\Re z=-1/8`$; the deleted $`d`$-factors cost $`O_\epsilon(d^\epsilon)`$ there by the displayed formula for $`K_p`$. The same holds for their derivatives at zero by Cauchy's estimate. The double pole of the kernel gives the value at zero times $`\log q`$, with an error $`O_\epsilon(d^\epsilon(1+\log d))`$ before division by $`\log Y`$, by the contour shift in the prime mean note. Smoothed Chebotarev on the fixed prime classes now proves (2).

## 4. Height scaling and local cancellation

Let
```math
F(z)=\prod_{p\nmid H}(1+\mu_p p^{-z}),\qquad
      F_d(z)=F(z)\prod_{p\mid d}(1+\mu_p p^{-z})^{-1}.
```
These are the model series for the squarefree test in (2). As in §7 of the signs note, the local factor of $`L^H(A,1+z)/K^H(z)`$ is $`1+a_p p^{-1-z}/(1+p^{-1-2z})`$. Its difference from the factor of $`F`$ is $`O(p^{-3/2+3\epsilon})`$ near zero. The quotient correction is regular with value one there, hence
```math
F(z)=\frac{C_A}{L_H K^H(0)}z^r+O(z^{r+1}).
```
For sufficiently small fixed $`\epsilon_0>0`$, the deleted factors at $`d`$ are regular on $`\Re z\ge-2\epsilon_0`$, since $`|\mu_p|<1`$ and $`|\mu_p|\le2/\sqrt p`$. They are bounded in product by $`\prod_{p\mid d}(1+C p^{-1/2+2\epsilon_0})`$.

For the point pairs use the Gaussian
```math
\Theta_N(z)=\sum_{P,Q\in A(\mathbb Q)}
                \exp[-\pi z(h(P)/N^2+h(Q))].
```
The lattice proof in [`selmer-sign-trace.md`](selmer-sign-trace.md) §4 gives
```math
N^{-r}\Theta_N(z)=\frac{t^2}{R_A z^r}
        \sum_{\xi,\zeta\in\Lambda^*}
                  \exp[-\pi(N^2\|\xi\|^2+\|\zeta\|^2)/z] ,         \tag{3}
```
where $`\Lambda^*`$ is the dual of the original free height lattice in Euclidean coordinates. In particular $`N`$ is unrestricted: the nonzero frequencies only decrease in absolute value as $`N`$ grows. The point count for the original compact cutoff is $`O_A(N^r T^r)`$. Also
```math
N^r B_j(d)\le t
```
by (1) of the quadratic note and the Kummer sequence, uniformly in $`d,j`$.

Insert (2) in the left side of (1). The total prime error is
```math
O_\epsilon\big(T^r e^T X^{1/2+\epsilon}
                                            (\log Y)^{-\beta}\big)
                       =o(1)
```
by the choice of scales, absorbing $`\prod_{p\mid d}L_p\ll_\epsilon d^\epsilon`$ into the adjustable $`\epsilon`$. For the main term, the sum over $`l,P,Q`$ after removing $`N^r`$ is the inverse Mellin integral
```math
\frac1{2\pi i}\int_{\Re v=1}
          \widetilde w(v) F_d(v/T)N^{-r}\Theta_N(v/T)\,dv,
        \qquad \widetilde w(v)=\int_{\mathbb R} w(t)e^{vt}\,dt .
```
The shift from absolute convergence uses the polynomial strip bounds for $`F`$ in [`selmer-sign-trace.md`](selmer-sign-trace.md) §3, with the deleted factors bounded as above. On $`|v|\le T^{1/4}`$ the nonzero dual terms in (3) are exponentially small in $`T^{1/2}`$, uniformly in $`N`$. On the remaining line $`N^{-r}|\Theta_N|\ll T^r`$ by the direct series. Rapid decay and Taylor expansion of $`F_d(z)/z^r`$ give the value
```math
\frac{t^2 C_A}{R_A L_H K^H(0)}\prod_{p\mid d}(1+\mu_p)^{-1}
```
with error $`O_J(T^{-J}\prod_{p\mid d}(1+C p^{-1/2+2\epsilon_0}))`$ for every fixed $`J`$. This uses flatness of $`w`$ at zero.

For the averaged error, including the outer local products, increase $`C`$ to bound their total cost by $`B(d)=\prod_{p\mid d}(1+C p^{-\sigma})`$ with some $`\sigma>0`$. The mean of $`B(d)`$ on $`\mathcal D_X`$ stays bounded. Expand over divisors $`l\mid d`$ with coefficients $`C^{\omega(l)}l^{-\sigma}`$. For $`l\le\sqrt X`$, the number of multiples is $`O(X/(l(\log X)^{2/3}))`$ by the unrestricted three-cycle count in §2 of the density note, applied to the quotient. For larger $`l`$ use $`O(X/l)`$; the tail of $`\sum C^{\omega(l)}/l^{1+\sigma}`$ saves a fixed power. Divide by $`|\mathcal D_X|\asymp X/(\log X)^{2/3}`$. This proves that the mean error tends to zero.

Finally $`K_p(0)(1+\mu_p)=L_p`$. Thus the three local products from the prime average, the Mellin extraction and the original weight cancel exactly. After all scalar normalizations the left side of (1) is
```math
\frac{t^2 C_A}{\Omega_A R_A P_A\kappa^-_{m,r}}
          \ \mathbb E_{d\in\mathcal D_X} N^r B_j(d)+o(1).          \tag{4}
```

## 5. The finite Selmer ratio

Equation (1) of the quadratic note gives exactly
```math
N^r B_j(d)=
       \frac{N^r t}{S_N(A)}\frac1{|U_j(d)|\,|C_j(d)|} ,
```
where the two spaces are the intersection and the radical of the difference of pairings there. For large $`j`$ the first fraction is $`1/\#\mathrm{Ш}(A)`$ by finiteness. By §3 of that note the other fraction tends in mean to 1 in even dimension. In odd dimension it tends to $`1/4`$ when the eventual line lies in the original rational Kummer image, and to 1 otherwise. The probability of containment is $`(2^r-1)/(2^m-1)`$ by uniformity of the line. The bounded joint limiting argument there applies to the reciprocal since this last fraction is at most 1. Hence the average in (4) tends to $`\kappa^-_{m,r}/\#\mathrm{Ш}(A)`$, proving the proposed (1).

Without assuming finite Sha of the original curve, still assuming rank equality and the other inputs, an infinite Sha would give $`N^r t/S_N(A)\to0`$ by Kummer exactness and exhaustion by the nested levels $`N_j`$. The estimates through (4) still hold since no use of finiteness was made there. In that case the proposed left side tends to zero. Thus proving independently that the left side tends to one would imply finiteness as well as the exact formula. This last step remains open.
