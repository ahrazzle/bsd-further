# Common occurrence of many primes in one Kummer denominator

Use the curve, points and conserved integer of [`incidence-character-pencil-modular-density.md`](incidence-character-pencil-modular-density.md). Define
```math
\mathcal D=\{d\ge1:\ d\mid h(P)\text{ for some }P\in E(\mathbb Q)\},
                      \qquad h(P)=B(2P+S),\quad S=(10,0).
```
The point may vary with $`d`$. For the finite group $`A_d=\prod_{p^j\Vert d}E(\mathbb Q_p)/E_j(\mathbb Q_p)`$, put $`N_d=|A_d|`$. We prove that for each fixed real $`u`$
```math
\boxed{\displaystyle
       \sum_{\substack{d\le X\\d\in\mathcal D}}
                     (d/N_d)^u
          =X(\log X)^{\delta_*-1+o(1)},\qquad
                        \delta_*=\frac{215}{2688}.}                \tag{1}
```
In particular $`u=0`$ counts these moduli. The prime density $`383/2240`$ in the single-prime result is larger than $`\delta_*`$. The common rational point is essential. We also show that restricting the dyadic test to this support can destroy its cancellation even for fixed smooth nonnegative weights.

## 1. A common pair of two-adic coefficients

Let $`P_1=(1,12), P_2=(8,12)`$. For each good odd $`p`$ and $`m=(m_1,m_2)\in\mathbb Z_2^2`$ consider the event
```math
2(m_1\bar P_1+m_2\bar P_2)+\bar S=0
                               \quad\text{in }E(\mathbb F_p)[2^\infty],
                                                                        \tag{2}
```
where bars include projection to the two-primary subgroup. Let $`\mathcal P_m`$ denote the set of these primes. An integer belongs to $`\mathcal D`$ exactly when it is supported on $`\mathcal P_m`$ for some single $`m`$.

Indeed the bad primes never occur, and any rational point is an integral combination of $`P_1,P_2`$ up to two-torsion. This proves necessity. At the finitely many prime powers of a candidate modulus, the depth-one projection induces an isomorphism on two-primary parts since the deeper kernels have odd order. Take ordinary integer coefficients congruent to $`m`$ modulo a common annihilating two-power and divisible by the odd part of $`|A_d|`$. This is possible by the Chinese remainder theorem. They give zero for $`2P+S`$ on both primary parts of the simultaneous quotient, proving sufficiency.

For example $`37,43`$ both occur individually but $`37\cdot43\notin\mathcal D`$. The groups have orders $`40,48`$, respectively. At $`37`$ one finds $`10\bar P_1=O,\ 10\bar P_2=S`$, requiring $`m_2`$ odd. At $`43`$ one finds $`6\bar P_1=O,\ 6\bar P_2=(14,2)`$ with $`2(14,2)=S`$, requiring $`m_2\equiv2\bmod4`$. These multipliers are twice the respective odd parts, so the computations can equally be made before projection.

## 2. The prime density for fixed coefficients

For $`m\ne0`$ write $`m=2^k m'`$ with $`m'\notin2\mathbb Z_2^2`$ and $`(i,j)=m'\bmod2`$. Then
```math
\boxed{\displaystyle
   \operatorname{dens}(\mathcal P_m)=2^{-k}
          \begin{cases}
                19/336 &(i,j)=(1,0),\\
                215/2688 &(i,j)=(0,1),\\
                53/896 &(i,j)=(1,1).
          \end{cases}}                                              \tag{3}
```
For $`m=0`$ the set is empty. The same finite-level Chebotarev argument as in §2 of the density note applies. For fixed $`m`$, (2) is conjugacy invariant, and off $`\det H=0`$ depends locally on finitely many bits, including only finitely many bits of $`m`$.

Here is the calculation. Use the Haar variables of that note, including $`T=\mathbb Z_2^2`$ in this section, $`F=1+2H`$ and Kummer matrix $`U`$. Condition on $`H_2=2w`$, an event of probability $`1/4`$. Write
```math
h_1=H_1=(a+2D,c+2E')^{\mathsf t},\quad d_0=D\bmod2,\qquad
                w_2\equiv a+b+d_0\pmod2.
```
The bits $`a,b,c`$ are independent and fair. Given them, $`D,E'`$ are independent Haar integers. The vector $`V=Um'`$ is independently uniform above the fixed reduction
```math
\bar V=(a(i+j)+bj,bj)^{\mathsf t}
```
since one entry of $`m'`$ is a unit. Conditional on these variables, $`w`$ is uniform subject to the displayed parity.

In $`T/(2HT)`$, (2) says $`w+2^kV\in\langle h_1,2w\rangle`$. Equivalently
```math
w\in 2^k V+\langle h_1,2^{k+1}V\rangle_{\mathbb Z_2},
                                                                      \tag{4}
```
by moving an even multiple of $`w`$ to the left, dividing by an odd unit and reversing the operation for the converse. The unconditional Haar volume of this coset in $`T`$ is $`2^{-k-1}|\det(h_1,V)|_2`$. When $`c=1`$, conditioning on the parity of $`w_2`$ gives the same volume. When $`c=0`$ it gives twice the volume if
```math
d_0=a+b+2^k b j\pmod2 ,
```
and zero otherwise. Thus for $`c=0`$ we average the determinant under the indicated condition on $`d_0`$. The factor two cancels the probability $`1/2`$ of imposing the condition.

The averages of $`|\det(h_1,V)|_2`$ so obtained are
```math
\begin{array}{c|ccc}
 abc\ \backslash\ ij&10&01&11\\ \hline
 000&5/42&5/42&5/42\\
 001&1/3&1/3&1/3\\
 010&1/6&1/3&1/3\\
 011&1/3&1&1\\
 100&1/3&1/3&1/3\\
 101&1&1&1/3\\
 110&1/3&1&1\\
 111&1&1&1/3
\end{array}
```
For $`a=1`$ or $`c=1`$ the first column vector $`h_1`$ is primitive. The determinant is then uniform on its parity class after conditioning on $`h_1`$, giving mean $`1`$ for odd and $`1/3`$ for even. When $`a=c=0`$, write $`h_1=2h'`$. If $`bj=1`$, both coordinates of $`V`$ are odd. The second coordinate of $`h'`$ is unrestricted, so the mean is $`1/3`$ again. If $`bj=0`$, write $`V=2V'`$ with $`V'`$ uniform. The first coordinate of $`h'`$ has parity $`b`$. For $`b=1`$ the mean is $`\tfrac14\cdot\tfrac23=1/6`$. For $`b=0`$ the minimum valuation $`l`$ of the two coordinates of $`h'`$ is zero with probability $`1/2`$, otherwise one plus the minimum for two independent Haar integers. Thus $`\mathbb E 2^{-l}=5/7`$, and the mean is $`\tfrac14\cdot\tfrac23\cdot\tfrac57=5/42`$. Here we used $`\mathbb E|x|_2=2/3`$ for a Haar integer. Multiplying each column sum by $`2^{-k}/64`$ gives (3).

## 3. The union over all coefficients

For a residue class $`v\bmod 2^j`$ let $`\mathcal P_{v,j}`$ be the primes for which (2) holds for some $`m\equiv v\bmod2^j`$. This choice may depend on the prime. These prime sets have natural densities by the same Chebotarev argument. Indeed when $`v_2(\det H)<r`$ the test uses finitely many possible residues of $`m`$ modulo $`2^{r+1}`$, and the discarded measure tends to zero. Write
```math
\delta_j=\max_{v\bmod2^j}\operatorname{dens}(\mathcal P_{v,j}).
```
Then $`\delta_j`$ decreases to $`\delta_*`$. For clarity, take maximizing residue classes and choose a subsequence converging in $`\mathbb Z_2^2`$ to $`m`$. For any fixed $`j_0`$, all sufficiently late maximizing classes are contained in the class of $`m\bmod2^{j_0}`$. On the Galois side the events for this nested family decrease to the event for $`m`$ up to a Haar-null set, since for invertible $`H`$ over $`\mathbb Q_2`$ the test is locally constant in $`m`$. Continuity of Haar probability from above gives $`\lim\delta_j\le\operatorname{dens}(\mathcal P_m)\le\delta_*`$. The reverse inequality follows by using the fixed vector $`(0,1)`$.

The needed counting fact can be proved elementarily. For a set $`\mathcal P`$ of positive natural prime density $`\delta`$, let $`f(n)`$ be $`(n/N_n)^u`$ on the integers supported by $`\mathcal P`$ and zero elsewhere. On supported prime powers its value is independent of the exponent and equals $`1+O_{E,u}(p^{-1/2})`$ for good $`p`$. These positive values are bounded above and away from zero. Then
```math
\sum_{n\le X}\frac{f(n)}n=(\log X)^{\delta+o(1)},\qquad
     \sum_{n\le X} f(n)=X(\log X)^{\delta-1+o(1)} .                 \tag{5}
```
For the first upper bound take the product of $`1+f(p)/(p-1)`$ through $`X`$, using partial summation of the prime density to get $`\sum_{p\le X,\ p\in\mathcal P}1/p=(\delta+o(1))\log\log X`$. For a lower bound restrict the product to $`p\le X^\eta`$ with small fixed $`\eta>0`$. Under the normalized weights $`f(n)/n`$ in that product the mean of $`\log n`$ is $`O_{E,u}(\eta\log X)`$, by $`\sum_{p\le y}\log p/p=O(\log y)`$. Thus a fixed positive fraction lies at $`n\le X`$.

For the ordinary sum, expand $`\log n`$ as $`\sum_{p^j\Vert n} j\log p`$. Removing the coprimality restriction on the other factor gives
```math
\sum_{n\le X} f(n)\log n
            \ll_{E,u}\sum_{m\le X} f(m)
                 \sum_{p^j\le X/m} j\log p
            \ll_{E,u} X\sum_{m\le X}f(m)/m
```
by Chebyshev, with $`j\ge2`$ contributing $`O(\sqrt y\log^2(2y))`$ up to $`y`$. This gives the upper bound by separating $`n\le\sqrt X`$, which is bounded by $`\sqrt X`$ times the harmonic sum. For the lower bound take $`n=mp`$ with $`m\le X^{1/4}`$ and $`p\in\mathcal P`$ between $`X/(2m)`$ and $`X/m`$. There is no repetition since $`p>\sqrt X`$ for large $`X`$. The prime density and prime number theorem give $`\gg_\delta X/(m\log X)`$ choices uniformly for the indicated $`m`$. Use the harmonic lower bound. This argument works in any fixed proportional interval $`[c_1 X,c_2 X]`$ with $`0<c_1<c_2`$.

For (1), the lower bound follows from the integers supported on $`\mathcal P_{(0,1)}`$. For the upper bound fix $`j`$ first. Every $`d\in\mathcal D`$ is supported on one of the $`4^j`$ prime sets $`\mathcal P_{v,j}`$. Apply (5) with maximum exponent $`\delta_j`$, then let $`j\to\infty`$. Only the upper bound is needed if a prime density is zero, and its proof in (5) still applies. This proves (1) and the same logarithmic estimate in proportional intervals.

## 4. A dyadic obstruction for the restricted support

For $`\psi`$ smooth, nonnegative, supported in $`(-1,1)`$ and equal to $`x^2/2`$ near zero define
```math
D_T(\psi)=T^2\sum_{d\in\mathcal D}\frac d{N_d}
   \left(\tfrac12\psi\!\left(\frac{\log(d/2)}T\right)
                              -\psi\!\left(\frac{\log d}T\right)\right).
```
For the full set of positive integers this test tends to a finite constant by (10) of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md). For the restricted support and **each** $`0<\gamma<1`$ there is an admissible fixed $`\psi`$ for which
```math
\limsup_{T\to\infty}e^{-\gamma T}|D_T(\psi)|
                                                       =+\infty .    \tag{6}
```
This states existence of bad tests. No claim of divergence for every test is needed.

Suppose otherwise. Fix a closed interval $`J\subset(\gamma,1)`$ of positive length. Every real smooth test supported in $`J`$ is a difference of two admissible tests, by taking an admissible function sufficiently positive on $`J`$ and adding the test to it. Thus the family of continuous linear functionals $`e^{-\gamma T}D_T`$, $`T\ge1`$, is pointwise bounded on the Fréchet space of smooth functions supported in $`J`$. The bounded part of the $`T`$-range involves only finitely many terms. By uniform boundedness there are $`C,N`$ with
```math
|D_T(f)|\le C e^{\gamma T}
                         \max_{0\le j\le N}\|f^{(j)}\|_\infty
```
for this space. Take $`\beta`$ in the interior of $`J`$, fix a smooth nonnegative, nonzero function $`\varphi`$ supported in $`(1,2)`$, and use $`f_T(x)=\varphi(e^{T(x-\beta)})`$. These tests are in the space for all large $`T`$ and the derivative maximum is $`O_{\varphi,N}(T^N)`$. With $`X=e^{\beta T}`$ define
```math
A(X)=\sum_{d\in\mathcal D}
                                    \frac{d}{N_d}\varphi(d/X).
```
It follows that $`\tfrac12 A(2X)-A(X)=O(X^{\gamma/\beta}(\log X)^N)`$ for every sufficiently large real $`X`$. But $`A(X)=X(\log X)^{\delta_*-1+o(1)}`$ by (1) and its proportional-interval version, so $`A(X)/X\to0`$. Telescoping the bound on the successive differences of $`A(2^jX)/(2^jX)`$ gives $`A(X)=O(X^{\gamma/\beta}(\log X)^N)`$, impossible since $`\gamma<\beta`$. This proves (6).

If $`\mathcal X`$ is finite, (6) transfers to the dyadic torsor test of the divisor-duality note **with the additional restriction** $`d\in\mathcal D`$, by the absolute errors in (5)–(7) there and eventual constancy of $`x_M`$. It also transfers to the restricted class-square test of the modular-transfer note at its full-limit scale by its absolute errors. Without finiteness we assert (6) only for the displayed coefficient test. The unrestricted comparisons remain open as arithmetic evaluations. The obstruction here is specific to imposing single-denominator support on a difference of rational points.

## 5. Checks

The companion verifies the determinant table by finite lattice enumeration, with explicit bounds on discarded valuations. It also tests compatibility of the coefficient pairs against direct rational reductions at small composite moduli. These checks concern the finite events underlying the density calculation.

The companion calculation is in [`incidence-character-pencil-modular-support-check.py`](../checks/incidence-character-pencil-modular-support-check.py).
