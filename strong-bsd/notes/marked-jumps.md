# Recovering the base Fourier coefficients from the cutoff oscillations

Use [`marked-spectrum.md`](marked-spectrum.md) (1)–(2) and the local and moving-shift proofs in [`marked-local.md`](marked-local.md) and [`marked-moving.md`](marked-moving.md). Write $`f`$ for the normalized newform of $`E:y^2=x(x-10)(x-17)`$ of conductor $`N=19040`$. Fix a positive integer $`B`$, at least the bound used for the finite functional. Allow any linear functional $`T(v)=\sum_{n\le B}\eta_n v_n`$ with complex coefficients.

**Theorem.** For each $`p\in\{5,17\}`$, the separate $`p`$-logarithm contribution of [`marked-spectrum.md`](marked-spectrum.md) (2) has a nonconstant periodic correction after applying $`T`$ whenever $`T(f)\ne0`$. More precisely, finitely many jumps of the derivative of that correction recover $`T(f)`$. In particular this holds for every realization $`T_B`$ of $`\mathcal T`$ since $`\mathcal T(f)=(f,f)_L/(f,f)_N>0`$.

Consequently the series of first derivatives alone in [`marked-spectrum.md`](marked-spectrum.md) (2), with its weights $`-2\log h`$ and the inert primes $`h>B,\ h\nmid L`$ in increasing order, does **not** converge for any such realization of $`\mathcal T`$. Its logarithmically averaged limit exists. The complete series including the three logarithm terms still converges in ordinary prime order. The distinction between the two orders is intrinsic to the projection.

## 1. The jump at a positive rational argument

Fix $`p=5`$ or $`17`$. Let $`q`$ be the other prime. Then $`M=N/p=2^5\cdot7q`$. For $`n\le B`$ write $`s_l=v_l(n)`$, $`n^\circ=n/p^{s_p}`$. In the notation of [`marked-moving.md`](marked-moving.md) take $`n_0=n`$, and mark the dependence of the densities and functions on $`n`$ by superscript $`[n]`$. The periodic part of
```math
\sum_{\substack{B<h\le Y\\h\ {\rm inert\ prime}\\h\nmid L}}
                  \log h\, (J_1 H_h)_n/(2\log p)
```
is precisely
```math
P_{n,p}(Y)=\frac{n}{2p^{s_p+1}}
               \sum_{k\in\mathbb Z}
                    f_{k\bmod 2}^{[n]}\left(\frac{Y}{n p^k}\right).  \tag{1}
```
Here $`J_1`$ denotes the projection at $`p`$ in [`marked-local.md`](marked-local.md). The two one-sided derivatives exist at every $`Y>0`$ by the locally summable Lipschitz bounds in [`marked-moving.md`](marked-moving.md) §5.

At a positive rational $`y=p^t x`$ with $`v_p(x)=0`$ let
```math
D_{n,p}(y)=-2p^{t+1}(1-p^{-2})
             \left(P'_{n,p}(y+)-P'_{n,p}(y-)\right).
```
Then
```math
D_{n,p}(y)=
       \begin{cases}
          c^{[n]}_{(t-s_p)\bmod 2}(n^\circ/x),
                               &n^\circ/x\in\mathbb Z_{>0},\\
          0,&\text{otherwise}.
       \end{cases}                                                   \tag{2}
```
Indeed a jump requires $`j=n p^k/y=(n^\circ/x)p^{s_p+k-t}`$ to be a positive integer. Only even $`v_p(j)`$ contribute by (2) of [`marked-moving.md`](marked-moving.md). Thus $`k=t-s_p+2a,\ a\ge0`$. Multiplying $`n^\circ/x`$ by $`p^{2a}`$ leaves its density unchanged because the local factor at $`p`$ is one on even valuations. The chain rule in (1) gives the factor $`-p^{-t-1-2a}/2`$ in the derivative jump before normalization. Summing these factors proves (2).

## 2. Separation into local factors

For $`l\ne p`$ put $`d_l=-v_l(x)`$ and $`w_l=s_l+d_l`$. Let $`\epsilon=(t-s_p)\bmod2`$. We specify the local factors in (2) as functions of $`s_l,d_l`$, zero for $`w_l<0`$. At $`l\ne3,p`$, abbreviate for $`s=s_l,\ w=w_l`$
```math
\begin{aligned}
     r_l(w)&=\sum_{a=0}^{w}\chi(l)^a\quad(w\ge0),
                                  \qquad r_l(w)=0\quad(w<0),\\
     E_l(b)&=\sum_{a\ge0}\chi(l)^a \rho_l(b+a),\\
     \rho_l(a)&=
        \begin{cases}
           1,&0\le a\le\min(w,s),\\
           1/\varphi(l^{a-s}),&a>s,\ w=s,\\
           0,&\text{otherwise}.
        \end{cases}
 \end{aligned}
```
At $`l\nmid b_0`$ put $`m_l=v_l(M)`$. In the two orientations the factors are
```math
F_{0,l}=r_l(w) E_l(m_l),\qquad
       F_{1,l}=r_l(w-m_l) E_l(0).                                  \tag{3}
```
At $`l\mid b_0`$, write the multipliers of $`\mathcal A,\mathcal B`$ as $`1-\alpha_l V_l,\ 1-\beta_l V_l`$. The factors are
```math
\begin{aligned}
   F_{0,l}&=(r_l(w)-\alpha_l r_l(w-1))(E_l(0)-\beta_l E_l(1)),\\
   F_{1,l}&=(r_l(w)-\beta_l r_l(w-1))(E_l(0)-\alpha_l E_l(1)).
 \end{aligned}                                                       \tag{4}
```
These are exactly the local expansions of the densities in (2). The $`p`$-factor has been accounted for in §1.

The remaining factor at 3 depends very simply on $`y`$. Let $`b=v_3(y)`$ and let $`\sigma`$ denote the residue $`3^{-b}y\bmod3`$, written as $`+1`$ or $`-1`$. On a nonzero unshifted support the 3-free part of $`j`$ is one modulo 3, as all inert norm exponents are even after removal of the prescribed dilate, and every dilate has character $`+1`$. The ratio $`n p^\epsilon/j`$ at $`j=n^\circ/x`$ has 3-adic valuation $`b`$ and unit sign $`\sigma`$. This follows since $`s_p+\epsilon\equiv t\bmod2`$. The probability in [`marked-moving.md`](marked-moving.md) §1 is therefore
```math
\Delta(y)=
           \begin{cases}
                   1,& b>0,\\
                   \mathbf1_{\sigma=1},& b<0,\\
                   \tfrac12\mathbf1_{\sigma=-1},& b=0 .
           \end{cases}                                               \tag{5}
```
For $`b=0,\ \sigma=-1`$ the two units subtract to a uniform element of $`3\mathbb Z_3`$, so their difference has either unit sign with equal probability. For $`b=0,\ \sigma=+1`$ the difference is $`2\bmod3`$. This proves (5), including the sign distinction. Combining the factors gives
```math
D_{n,p}(y)=2\Delta(y)\mathbf1_{s_3\ge b}
                            \prod_{l\ne 3,p} F_{\epsilon,l}(s_l,d_l). \tag{6}
```
If some local factor vanishes before (5) is used, (6) just gives zero. The product has the same increasing-prime convention as the density formulas.

We can now choose integer $`t`$, arbitrary integer $`d_l`$ for $`l\ne3,p`$ with finite support, and independently a nonnegative threshold $`b_0'`$ at 3. To impose $`s_3\ge b_0'`$ when $`b_0'>0`$, choose $`b=b_0'`$. For the zero threshold choose $`b=0`$ if $`\sigma=-1`$, and $`b=-1`$ if $`\sigma=+1`$. The sign $`\sigma`$ is already determined by the other valuations. In each case $`y=p^t3^b\prod_{l\ne3,p} l^{-d_l}`$ realizes the specified data and $`2\Delta(y)\ne0`$. Dividing (6) by that known constant gives a product with just the desired threshold factor at 3.

## 3. Recovering the newform

Keep the normalized jump vectors of §2 and take the difference of the two choices $`d_2=5`$ and $`d_2=3`$, with all other choices fixed. These choices also have the same $`\sigma`$. The local identities at 2 are
```math
\begin{aligned}
   F_{0,2}(s,5)-F_{0,2}(s,3)&=0,\\
   F_{1,2}(s,5)-F_{1,2}(s,3)&=\mathbf1_{s=0}.
 \end{aligned}                                                       \tag{7}
```
Indeed $`w=s+d_2>s`$ in both cases, so $`E_2(5)`$ is independent of which was chosen and $`r_2(w)`$ has the same parity indicator. For the second orientation $`E_2(0)=\mathbf1_{s\ {\rm even}}`$, and $`r_2(w-5)`$ requires $`w\ge5`$ and $`w-5`$ even. This proves (7).

Consequently the difference isolates $`s_2=0`$ and $`\epsilon=1`$. The latter means $`s_p`$ is even for $`t=1`$, odd for $`t=0`$. Taking the first choice minus the second, with the normalization from (6) in each case, gives the local factor $`(-1)^{s_p}`$. All remaining factors outside these two primes are $`F_{1,l}`$ and the specified threshold at 3.

At the other inert prime $`q`$ of $`M`$ one has
```math
F_{1,q}(s,1)=\mathbf1_{s\ {\rm even}},\qquad
      F_{1,q}(s,0)=\frac q{q^2-1}\,\mathbf1_{s\ {\rm odd}} .        \tag{8}
```
For $`d_q=1`$ the required $`w=s+1`$ is odd, and the alternating sum through $`s`$ equals one. For $`d_q=0`$ one needs $`w=s`$ odd, so the alternating sum through $`s`$ vanishes and the remaining probability series gives $`q/(q^2-1)`$. Thus a rational linear combination yields $`(-1)^{s_q}`$.

At each other prime $`l`$ only finitely many exponents $`0\le s_l\le\lfloor\log_l B\rfloor`$ occur. We can realize arbitrary local functions on these exponents by taking linear combinations.
* At 3 the chosen thresholds give a triangular basis.
* At 7 use $`d_7=1-s_0`$ for a threshold $`s_0`$. The factor vanishes below $`s_0`$ since $`w<1`$. At the threshold $`w=1`$, $`r_7(w-1)=1`$ and $`E_7(0)>0`$.
* If $`l\nmid 3p M`$, use $`d_l=-s_0`$. The factor vanishes for $`s<s_0`$ and $`w=0`$ at the threshold. For $`s_0>0`$ its value at that point is one. For $`s_0=0`$ and $`l\nmid b_0`$ it is
```math
e_l=1+\frac{\chi(l)l}{(l-1)(l-\chi(l))}\ne0 .
```
For $`s_0=0`$ at an auxiliary prime (4) gives $`1`$ or $`-1/(l-1)`$, again nonzero.

Take a finite set of primes containing all primes up to $`B`$ and all primes dividing $`L`$. Outside this set all $`d_l`$ are zero and all exponents of $`n\le B`$ are zero. The remaining constant product $`\prod e_l`$ there is nonzero by the fixed-character calculation in [`marked-shifts.md`](marked-shifts.md) §3. Divide by this common product. All finite triangular systems just described have rational entries.

The elliptic newform $`f`$ has $`a_2(f)=0`$ since $`2^2\mid N`$, and $`a_5(f)=a_{17}(f)=-1`$. At 5 the node of the displayed equation has tangent square class $`-17\equiv3`$, and at 17 it has class $`-10\equiv7`$. Both are nonsquares, giving nonsplit multiplicative reduction. Hence
```math
a_n(f)=\mathbf1_{s_2=0}\,(-1)^{s_p+s_q}
                       \prod_{l\ne2,p,q}a_{l^{s_l}}(f).
```
Choose the remaining triangular bases to give precisely these prime-power coefficients. Multiply out the finite linear combinations. We have constructed a finite linear combination of the normalized jump vectors $`(D_{n,p}(y))_{n\le B}`$ equal to the vector $`(a_n(f))_{n\le B}`$. All operations except division by the nonzero common Euler product use rational coefficients. The procedure works also with any prescribed values at the remaining primes in place of the displayed Fourier coefficients.

Applying $`T`$ proves that if $`T(f)\ne0`$, at least one derivative jump of $`\sum_{n\le B}\eta_n P_{n,p}(Y)`$ is nonzero. This proves the recovery and nonconstancy assertions.

## 4. Why the other primes cannot remove the oscillation

The actual weighted series multiplies each of these corrections by $`-4\log p`$ as in [`marked-moving.md`](marked-moving.md) §5. For $`p=2`$ the corresponding correction is again continuous and periodic in $`\log Y`$ with period $`2\log2`$, using the general exponents of [`marked-local.md`](marked-local.md) (1). All three have zero mean. The nonzero Fourier frequencies of the three periodic functions in the variable $`\log Y`$ are pairwise disjoint, since a nonzero rational ratio of two distinct prime logarithms would contradict unique factorization.

A continuous nonconstant periodic function has a nonzero Fourier coefficient at a nonzero frequency. Fix one for the $`p=5`$ correction. Averaging the sum of the three corrections against the opposite exponential over an interval $`[0,T]`$ in $`\log Y`$ and dividing by $`T`$ extracts that coefficient as $`T\to\infty`$. For each of the other two functions this follows by integration over consecutive periods and a bounded geometric sum. A combination tending to a constant would give zero in this test. Thus the combined logarithm correction has no limit, and the same holds with the $`o(1)`$ errors in [`marked-moving.md`](marked-moving.md).

Finally the full sum of the logarithms and the first-derivative terms in prime order converges by [`marked-three.md`](marked-three.md) and [`marked-spectrum.md`](marked-spectrum.md). The correction of the first-derivative terms must be the negative of the combined logarithm correction up to an additive constant and an error tending to zero. This proves the ordinary divergence and also gives direct recovery of the individual waves from the first-derivative series itself by periodic Fourier means. It does not evaluate its constant term. That term is still needed in the comparison of (1) of [`marked-spectrum.md`](marked-spectrum.md) with the real regulator.

## 5. A removable term at 2

For comparison, one can realize $`\mathcal T`$ so that the individual $`2`$-logarithm contributions are exactly zero for all sufficiently large $`h`$. Here the finite support bound may be enlarged. First there is a rational realization $`T^{\rm odd}`$ on odd Fourier indices only. Indeed project to the $`f`$-isotypic space at $`L`$ using a rational polynomial in the good Hecke operators. This is possible by multiplicity one and self-adjointness, since the target eigenvalues are rational and finitely many operators suffice to separate the finitely many eigensystems. The degeneracy copies $`V_d f`$, $`d\mid3b_0`$, are determined by odd indices, as their distinct leading indices $`d`$ are odd. Good Hecke operators preserve this property of coefficient functionals by their Fourier formula. The restriction of $`\mathcal T`$ to this rational space is rational by [`marked-eisenstein.md`](marked-eisenstein.md) §5. This proves the stated realization.

Now take
```math
\widetilde T(v)=T^{\rm odd}\big(v-\tfrac14 U_2^2 v\big).
```
On cusp forms of level $`L`$ this still equals $`\mathcal T`$, since $`U_2`$ commutes with the good Hecke projection and kills each $`V_d f`$ for odd $`d`$. For odd $`n`$ in the support and $`4n<h`$, (1) of [`marked-local.md`](marked-local.md) at $`p=2,\ r=5`$ gives
```math
(J_5 H_h)_{4n}=4(J_5 H_h)_n.
```
Both coefficients use the identical inner series at $`n_0=n`$, with respective factors $`2^{-3}`$ and $`2^{-5}`$. Thus $`\widetilde T(J_5 H_h)=0`$ as asserted. The recovery in §3 applies to every finite support bound, including this larger one, so both multiplicative-prime corrections still occur.
