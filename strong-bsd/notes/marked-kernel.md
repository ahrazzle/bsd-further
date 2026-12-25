# When the prime logarithms vanish term by term

Consider the Green series for $`E:y^2=x(x-10)(x-17)`$ with the auxiliary primes $`P,Q`$ of [`marked-green.md`](marked-green.md). Use the spectral decomposition of [`marked-spectrum.md`](marked-spectrum.md) and the coefficient, cutoff and jump formulas in [`marked-local.md`](marked-local.md), [`marked-moving.md`](marked-moving.md) and [`marked-jumps.md`](marked-jumps.md). Fix a finite functional
```math
T(a)=\sum_{n\le B}\eta_n a_n
```
with complex coefficients. It need not represent a Petersson projection. Enlarge $`B`$ with zero coefficients to include the fixed level primes. In this note $`h>B`$ ranges over inert primes with $`h\nmid L`$. Take $`p\in I=\{2,5,17\}`$, put $`r=v_p(19040)`$, and write
```math
A_p(h)=T(J_r H_h)/(2\log p).
```
Here $`J_r`$ projects to blocks where the conductor exponent at $`p`$ has the opposite parity to $`r`$. Let $`P_p(Y)`$ be the continuous periodic function of $`\log Y`$ with mean zero in the expansion
```math
\sum_{h\le Y}\log h\, A_p(h)
                       =a_p+P_p(Y)+o(1) .
```
Such an expansion is proved in [`marked-moving.md`](marked-moving.md). The coefficients $`a_p`$ here denote constants in that expansion only.

**Theorem.** Under the inputs of those notes the following four conditions are equivalent, for each $`p`$.

1. The ordinary prime sum on the left converges.
2. Every one-sided derivative jump of $`P_p`$ at a positive rational $`Y`$ vanishes.
3. The finite coefficient test below holds at $`p`$.
4. $`A_p(h)=0`$ for every indicated $`h>B`$.

The tests at 5 and 17 are identical. Each implies the test at 2. Thus the series of first derivatives alone in (2) of [`marked-spectrum.md`](marked-spectrum.md), weighted by $`-2\log h`$ and summed in prime order, converges precisely when **all three logarithm terms vanish for every $`h>B`$**. For any $`T`$ with $`T(f)\ne0`$ on the elliptic newform $`f`$, this is impossible by [`marked-jumps.md`](marked-jumps.md). There are also functionals killing $`f`$ for which the logarithm terms are essential.

## 1. The finite test

Write $`n=m 2^s 5^u17^v,\ (m,170)=1`$. In the following arrays sum the coefficients $`\eta_n`$ over the indicated indices. Use zeros for indices beyond the support.

* Ignore $`s=1,3`$.
* For $`s=0,2`$ let $`L_{s,u',v'}(m)`$ be the sum with that $`s`$ and with $`u,v`$ of parities $`u',v'`$.
* For $`s\ge4`$ let $`C_\xi(m)`$ be the sum with the three parities $`\xi=(s,u,v)\bmod 2`$. Write $`\bar\xi`$ for the vector with all three bits reversed.

For $`p=5,17`$ require both lower arrays $`L`$ to be zero and put $`D=C`$. For $`p=2`$ impose no separate condition on $`L`$, and put
```math
\begin{aligned}
       D_{0,u',v'}(m)&=C_{0,u',v'}(m)
             +L_{0,u',v'}(m)/16+L_{2,u',v'}(m)/4,\\
       D_{1,u',v'}(m)&=C_{1,u',v'}(m).
 \end{aligned}
```
Use the five split primes $`S=\{7\}\cup P\cup Q`$. Complete the test by requiring
```math
\begin{aligned}
      D_\xi(m)+D_{\bar\xi}(m)&=0
                             &&\text{for every }\xi,m,\\
      \sum_{j\ge0}D_\xi(l^j m)&=0
                             &&\text{for each }l\in S,\ l\nmid m
                                      \text{ and every }\xi .
 \end{aligned}                                                       \tag{1}
```
Thus for each split prime, fix all other exponents and sum along just that prime. The sums are finite. No value of an $`L`$-function or Green function enters the test.

## 2. What the derivative jumps detect

We prove that condition 2 implies condition 3. Use the jump at $`y=p^t x>0,\ v_p(x)=0`$ with the normalization of [`marked-jumps.md`](marked-jumps.md) (2). For $`p=5,17`$ its coefficient at $`n`$ is given by (6) there. We may choose any $`t`$ and any finitely supported integers $`d_l=-v_l(x)`$ for $`l\ne3,p`$. We may independently impose a threshold on $`v_3(n)`$ by choosing $`v_3(x)`$ as in that note and dividing by the nonzero common factor $`2\Delta(y)`$. The local orientation is
```math
\epsilon=(t-v_p(n))\bmod2 .
```
At $`p=2`$, [`marked-local.md`](marked-local.md) (1) gives zero if $`s=1,3`$. Otherwise take $`j=\min(\lfloor s/2\rfloor,2)`$ and use the same jump formula with $`n'=n/2^{2j}`$ in place of $`n`$ and an extra scalar $`2^{-4+2j}`$. Indeed the periodic contribution before normalization is $`2^{-4+2j}`$ times (1) of [`marked-jumps.md`](marked-jumps.md) with $`p=2,\ n=n'`$, by (9) of [`marked-moving.md`](marked-moving.md). Division by $`2^{2j}`$ preserves the parity used by the orientation. This exactly accounts for the two lower arrays at $`p=2`$.

At each $`l\in I\setminus\{p\}`$ put $`a=v_l(n),\ b=v_l(N)`$ with $`N=19040`$, and $`c_l=l/(l^2-1)`$. The factors $`F_{\epsilon,l}(a,d_l)`$ of [`marked-jumps.md`](marked-jumps.md) (3) have the following simple form for $`a\ge b-1`$. Here $`e=a\bmod2`$.

| $`d_l`$ | $`F_{0,l}`$ | $`F_{1,l}`$ |
| --- | ---: | ---: |
| positive odd | $`\mathbf1_{e=1}`$ | $`\mathbf1_{e=0}`$ |
| zero | $`c_l\mathbf1_{e=0}`$ | $`c_l\mathbf1_{e=1}`$ |
| all others | 0 | 0 |

For $`l=2,\ a=0,2`$, $`F_{0,2}`$ equals $`2^{a-4}c_2`$ at zero and vanishes elsewhere. Here $`F_{1,2}`$ is the indicator of odd $`d_2\ge5-a`$. For $`a=1,3`$ both functions are zero. To check the table write $`w=a+d_l`$. A negative $`w`$ contributes zero. For $`0\le w<a`$ the finite alternating sum in either orientation vanishes whenever the unshifted norm factor is nonzero. For $`w>a`$ only the alternating sum through $`a`$ occurs. At equality the remaining geometric tail uses $`\sum_{j\ge1}(-1)^{j-1}/\varphi(l^j)=c_l`$.

For $`p=5,17`$, subtracting the choices $`d_2=5,3`$ isolates $`s=0,\ \epsilon=1`$, and subtracting $`3,1`$ isolates $`s=2,\ \epsilon=1`$. Now $`t`$ selects the $`p`$-parity. At the other odd prime in $`I`$ the choices $`d_l=1,0`$ detect the two parities separately. All other local exponents can be selected independently using the triangular systems in [`marked-jumps.md`](marked-jumps.md) §3 with orientation 1. This proves $`L=0`$. We henceforth work with $`D`$ for every $`p`$.

On this remaining array, fix $`t\bmod2`$, and at the two other primes of $`I`$ choose $`d_l=0`$ or 1. The table retains exactly two complementary parity vectors with the same nonzero scalar. Their orientations are opposite. Any chosen $`\xi`$ can be retained with orientation zero, paired with $`\bar\xi`$ in orientation one. At primes outside $`I\cup S`$ the two orientations agree. As in [`marked-jumps.md`](marked-jumps.md), use the thresholds at three and the triangular local systems at the other primes to prescribe any exponents there. It suffices to work on a finite box including all the support, since outside the box of primes the common Euler product is nonzero. Within the box include zero coefficients at every unused index.

### The five split primes

For each $`l\in S`$, as $`d_l`$ varies the pairs of functions on $`0\le a\le A`$
```math
(F_{0,l}(a,d_l),F_{1,l}(a,d_l))                 \tag{2}
```
span **all pairs whose difference is constant**, for every $`A`$. We check both types of prime. Write $`d=d_l,\ w=a+d,\ b_l=l/(l-1)^2`$. When $`w<0`$ the pair is zero.

At 7 the formulas are
```math
\begin{array}{c|cc}
   &F_{0,7}&F_{1,7}\\\hline
 d<0 &w(w+1)&w(w+1)\\
 d=0 &(a+1)(a+b_7)&a(a+1+b_7)\\
 d>0 &a(w+1)&w(a+1).
 \end{array}
```
For $`d>0`$ the intercept is the diagonal pair $`a(a+1)`$, obtained by extrapolating from 1 and 2. With $`d=-1,-2,\ldots`$ it spans the diagonal pairs vanishing at $`a=0`$ by triangularity. Removing those from the slope $`(a,a+1)`$ and from the row $`d=0`$ gives $`(0,1)`$ and $`(b_7,0)`$.

At an auxiliary prime take $`(\alpha_l,\beta_l)=(l,1)`$ in (4) of [`marked-jumps.md`](marked-jumps.md). The other choice interchanges the two entries. Here
```math
F_{0,l}=1+(1-l)w,\qquad
        F_{1,l}=1+(1-l)(\min(w,a)+b_l\mathbf1_{d=0}).
```
The negative choices give all diagonal pairs vanishing at zero by the same triangularity. For $`d>0`$ the intercept supplies a diagonal pair with value one at zero, and the slope supplies the constant pair $`(1-l,0)`$. This proves the claim.

Take diagonal pairs at all five primes to obtain the first line of (1) from vanishing jumps. Take a constant pair supported on just one orientation at $`l`$, and arbitrary diagonal pairs elsewhere, to obtain the second line of (1). The independent choices are legitimate by multilinearity of the local products, with the threshold at three and its normalizing scalar chosen separately for each term. This proves condition 3.

## 3. Exact cancellation of individual coefficients

Write $`V_d F(z)=F(dz)`$ and $`U_d F`$ for the sequence with coefficient at $`m`$ equal to the coefficient of $`F`$ at $`dm`$. For the following formal power series we use only positive indices. Put
```math
R=\sum_{j>0}r_K(j)q^j,\qquad A=\mathcal A R,\quad B'=\mathcal B R
```
with the multipliers of [`marked-green.md`](marked-green.md) and formal variable $`q`$. Both multipliers kill a constant, so these $`A,B'`$ agree with the two undilated holomorphic factors in [`marked-local.md`](marked-local.md). The letter $`B'`$ here denotes a power series. For inert $`l`$, $`U_l R=V_l R`$ by the even-valuation rule. For split $`l`$, $`U_l R=2R-V_l R`$. These rules persist under other dilations prime to $`l`$. Also
```math
U_l((V_l F)G)=F(U_l G).
```
In particular, with just one copy of an inert prime on either factor, $`U_l`$ moves it to the other and $`U_l^2`$ acts as the identity.

Fix $`p\in I`$ and put $`d=\prod_{l\in I\setminus\{p\}}l`$. Define
```math
Z_0=(V_h A)(V_{7d}B'),\qquad
             Z_1=A(V_{7dh}B').
```
For $`F`$ a series denote its coefficient at $`m`$ by $`[F]_m`$. We claim that after the lower conditions of §1 have been imposed, the expression $`A_p(h)`$ is
```math
\sum_{\xi,m} D_\xi(m)\sum_{a\ge0}p^{-a-1}
             [Z_{(a-\xi_p)\bmod2}]_{m c_\xi p^a},
       \qquad c_\xi=\prod_{l\in I\setminus\{p\}}l^{\xi_l}.           \tag{3}
```
We justify all changes of indices.

* For $`p=5,17`$ the factor $`V_{N/p}`$ originally has a 2-part $`2^5`$. For $`2^s`$ with $`s<4`$ in a product coefficient, the index on the factor without this dilation must have exact valuation $`s`$. This excludes $`s=1,3`$. For $`s=0,2`$ the coefficients in the test sum group as in $`L`$, since $`U_l^2`$ acts identically at the other odd inert prime in $`I`$, and the $`p`$-exponent reduces to its parity as explained below. For $`s\ge4`$ divide both indices in the product by 16. Indeed the undilated index at two must be a multiple of 16 as well, and removing $`2^4`$ leaves the norm coefficient unchanged. The remaining 2-part of the dilation is exactly 2. Now $`U_l^2`$ acts identically for both primes dividing $`d`$.
* For $`p=2`$ the two products already have the displayed dilations. The reduction from $`n`$ to $`n'`$ in §2 and its scalar give precisely the array $`D`$.
* In [`marked-local.md`](marked-local.md) (1) change $`k`$ to $`a=k+s'`$. The coefficient weight after the outside factor already accounted for is $`p^{-a-1}`$, and the orientation is $`a-s'\bmod 2`$. Terms with $`0\le a<s'`$ can be inserted because their original argument is less than $`h`$, and the factor dilated by $`h`$ has no constant term. Thus only the parity of the exponent at $`p`$ matters. The series remains absolutely convergent for fixed $`h`$ by that same formula.

For the high classes we can interchange the two orientations up to five explicit errors. More precisely, for $`\epsilon=0,1`$,
```math
U_d Z_\epsilon-Z_{1-\epsilon}
                          \ \in\ \sum_{l\in S}\ker(U_l-1).           \tag{4}
```
For $`Z_0`$, moving the inert factors gives $`(V_{hd}A)(V_7 B')`$. Move the dilation 7 to the other factor, then exchange the two auxiliary multipliers one prime at a time. This gives $`(V_{7hd} B')A`$, as required. For $`Z_1`$ start with $`(V_d A)(V_{7h}B')`$ and make the same changes. For each move the difference is a scalar times
```math
(V_l F)G-F(V_l G)
```
where both factors satisfy the split rule at $`l`$. For the auxiliary moves this follows by expanding the two linear multipliers and interchanging their coefficients. Applying $`U_l`$ gives $`F(2G-V_lG)-(2F-V_lF)G`$, the same series. This proves (4).

For a complementary pair, $`c_\xi c_{\bar\xi}=d`$. Thus for $`x=m p^a`$
```math
[Z_\epsilon]_{c_\xi x}
             =[U_d Z_\epsilon]_{c_{\bar\xi}x},
```
by $`U_{c_{\bar\xi}}^2 Z_\epsilon=Z_\epsilon`$. The orientation in (3) reverses on replacing $`\xi`$ by $`\bar\xi`$. Pair the two terms using the first line of (1). The difference is a sum of coefficients from (4) evaluated at $`c_{\bar\xi}m p^a`$. A coefficient in $`\ker(U_l-1)`$ is constant as the exponent of $`l`$ in $`m`$ varies. The second line of (1) therefore kills every difference at each $`a`$. This proves condition 4.

## 4. Convergence and recovery

Condition 4 implies condition 1. If the prime sum converges, $`P_p`$ tends to a constant and hence is constant by periodicity in $`\log Y`$. This implies condition 2, completing the equivalence. In particular, vanishing rational jumps here suffices even without a general assertion that such jumps determine a continuous function. The proof uses the local formulas.

For any finite $`T`$, the full series converges coefficient by coefficient by [`marked-three.md`](marked-three.md). In extending (2) of [`marked-spectrum.md`](marked-spectrum.md) to an arbitrary $`T`$, retain the inherited $`h`$-old contribution in §1 there. This term need not vanish for such $`T`$, but its coefficients through $`B`$ are $`O_B((\log h)h^{-3/2})`$. Indeed $`V_h`$ contributes nothing there and the operator $`T_h((h+1)^2-T_h^2)^{-1}`$ on the fixed level has norm $`O(h^{-3/2})`$ by the Hecke bound. Its weighted sum converges absolutely. The $`W_3`$ subtraction still has zero coefficients through $`B`$. Thus convergence of the derivative terms by themselves is equivalent to convergence of the combined three logarithm terms. Their nonzero frequencies in $`\log Y`$ are disjoint by unique factorization, so convergence forces each $`P_p`$ to be constant by the Fourier averaging argument of [`marked-jumps.md`](marked-jumps.md) §4. The asserted consequence follows.

There is a finite recovery statement. For fixed $`B,p`$, consider normalized rational jumps as linear forms on $`(\eta_n)_{n\le B}`$. Their span contains **every** form $`T\mapsto A_p(h)`$ for $`h>B`$, by the common kernel criterion in finite dimensions. A single finite set of jump locations suffices for all such $`h`$. The local triangular constructions in §2 give such locations. Thus the varying cutoff determines all individual logarithm coefficients once the linear recovery maps are known. This does not compute their sum from a mean-zero correction alone without those maps.

For example $`T(a)=a_1+a_5`$ kills $`f`$ since $`a_5(f)=-1`$, but its first lower array is nonzero. The separate derivative series diverges. A cancellation involving both high parity classes is
```math
T(a)=b_{16}-b_{2720},\qquad b=\prod_{l\in S}(1-U_l)a.
```
Here $`2720=2^5\cdot5\cdot17`$, and each factor enforces a zero sum along its prime in (1). All three logarithm terms vanish for every $`h`$ beyond the support bound.

The companion [`marked-kernel.py`](../checks/marked-kernel.py) checks the local table, the ranks of the split-prime systems, explicit coefficient examples and the formal identities used in (4) on finite truncations. The ordinary convergence comparison is analytic and uses the preceding notes. It leaves the real regulator comparison open.
