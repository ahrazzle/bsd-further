# The nonconstant Kummer projections at the pole of the torsor test

Use the curve $`E:y^2=x(x-10)(x-17)`$, the saturated free generators $`P_1=(1,12),P_2=(8,12)`$, and the torsion generators $`T_0=(0,0),S=(10,0)`$. Let $`G=E(\mathbb Q)`$, $`V=G/2G`$, and $`K_d\subset G`$ be the kernel of simultaneous reduction to $`A_d=\prod_{p^j\Vert d}E(\mathbb Q_p)/E_j(\mathbb Q_p)`$. Write $`N_d=|A_d|,\ f(d)=d/N_d`$ and
```math
H_d=(K_d+2G)/2G\subset V.
```
The probability of a difference class under uniform congruence $`P\equiv Q\bmod d`$ is uniform on $`H_d`$. This follows by working in $`G/(2G\cap K_d)`$, since every difference in the kernel has the same number of lifts to a pair.

For a character $`\chi:V\to\{1,-1\}`$ define
```math
U_\chi(d)=\frac1{|H_d|}\sum_{v\in H_d}\chi(v)
                        =\mathbf1_{\chi|_{H_d}=1}.
```
These are precisely the character projections of the original congruence condition. For each nontrivial character we compute
```math
\boxed{\displaystyle
      \sum_{d\le X} f(d)(1-U_\chi(d))
              =X(\log X)^{\delta_\chi-1+o(1)} .}                    \tag{1}
```
Here is the table in order of first applicable row.
```math
\begin{array}{c|c|c}
 \text{condition}& \#\text{characters}&\delta_\chi\\ \hline
 \chi(P_1)=-1&8&9/28\\
 \chi(P_1)=1,\ \chi(P_2)=-1&4&513/1792\\
 \chi(P_1)=\chi(P_2)=1,\ \chi(T_0+S)=-1&2&289/1792\\
 \chi(P_1)=\chi(P_2)=1,\ \chi(T_0)=\chi(S)=-1&1&643/5376
\end{array}
```
We prove below that each of these errors precludes a meromorphic germ at $`s=1`$ after the dyadic pole cancellation. The same obstruction applies to **every nonconstant positive-definite weight** on $`V`$, including the autocorrelation of any nonconstant weight. The result concerns the use of one such projection in place of the total congruence sum.

## 1. Fixed two-adic coefficients with prescribed parity

Identify $`v\in V`$ with a pair $`(e,\xi)\in\mathbb F_2^2\times\mathbb F_2^2`$ of free and torsion coordinates. For $`m\in\mathbb Z_2^2`$ with $`m\equiv e\bmod2`$ consider the set of good odd primes at which
```math
m_1\bar P_1+m_2\bar P_2+\xi_1\bar T_0+\xi_2\bar S=0
                           \quad\text{in }E(\mathbb F_p)[2^\infty] . \tag{2}
```
Bars here include projection to the two-primary subgroup. As in [`incidence-character-pencil-modular-support.md`](incidence-character-pencil-modular-support.md), for $`d`$ prime to the bad primes the condition $`v\in H_d`$ is equivalent to the existence of one such pair $`m`$ for all primes dividing $`d`$. Deeper local kernels have odd order. Lift the required coefficients modulo a common two-power and take them zero modulo the odd part of $`N_d`$, giving actual integral coefficients. The torsion term already has zero odd projection. For arbitrary $`d`$, necessity at all good odd primes remains valid. In counting exponents the bad primes thus contribute only a finite set of permitted primes in an upper bound, and may be omitted for a lower bound.

We use the joint image (2) of [`incidence-character-pencil-modular-density.md`](incidence-character-pencil-modular-density.md), including the rank, saturation and Chebotarev inputs stated there. Thus $`F=1+2H`$ with $`H`$ Haar on $`M_2(\mathbb Z_2)`$. Given $`H`$, the Kummer matrix $`U`$ is independently uniform above its entrywise parity matrix
```math
L(a,b)=\begin{pmatrix}a&a+b\\0&b\end{pmatrix},
```
where $`a,b`$ indicate the two actions on $`\sqrt{-1},\sqrt2`$ from $`\det F\bmod8`$. Put $`T_2=\mathbb Z_2^2`$ in this calculation. The event (2) reads
```math
Um+H\xi\in2HT_2 .                      \tag{3}
```
Take the entries of $`\xi`$ as zero or one. These events, and the existence of a solution in a chosen residue class of $`m`$, have prime densities equal to their Haar probabilities. As before, discard $`v_2(\det H)\ge j`$ of measure tending to zero. The other events are conjugacy invariant by the Kummer interpretation and decided at finite level, so ordinary Chebotarev suffices.

### Nonzero free parity

When $`e\ne0`$, $`Um`$ is uniform above its parity $`L(a,b)e`$. Given $`H`$ the conditional probability of (3) is exactly
```math
\mathbf1_{(H\bmod2)\xi=L(a,b)e}\ |\det H|_2
```
off the null set $`\det H=0`$. Hence the density is independent of the higher bits of $`m`$. In columns $`\xi=00,01,10,11`$ the answer is
```math
\begin{array}{c|cccc}
 e\backslash \xi&00&01&10&11\\ \hline
 10&9/28&19/168&1/14&19/168\\
 01&289/1792&643/5376&643/5376&289/1792\\
 11&513/1792&643/5376&643/5376&643/5376
\end{array}                                                         \tag{4}
```

Here are details of the finite average. Write $`H=A+2B`$, $`A`$ the matrix of parity representatives. For fixed $`A`$, $`a=\operatorname{tr}A\bmod2`$ and $`b`$ is fair, with the bit determined by $`\operatorname{tr}B\bmod2`$ and $`A`$. This follows by expanding $`\det(1+2H)\bmod8`$. The conditional means of $`|\det H|_2`$ are
```math
\begin{array}{c|cccc}
   & A\text{ invertible}& \operatorname{rank}A=1&
                   A=0,\ b=0&A=0,\ b=1\\ \hline
   &1&1/3&9/56&1/8 .
\end{array}
```
For rank one, the next determinant bit involves $`\operatorname{tr}((\operatorname{adj}A)B)`$, independent of $`\operatorname{tr}B`$ since a rank-one adjugate is not scalar. The higher determinant bits are uniform by the unit cofactor. This gives the mean for a uniform even integer. For $`A=0`$, we have $`b=\operatorname{tr}B\bmod2`$ and must multiply the determinant mean for $`B`$ by $`1/4`$. An unrestricted two-by-two matrix has mean absolute determinant $`4/7`$, by extracting the minimum valuation of one row (mean reciprocal power $`6/7`$) and a remaining uniform entry (mean $`2/3`$). Among the eight trace-zero parity matrices the ranks $`2,1,0`$ occur $`4,3,1`$ times. Among trace-one matrices the corresponding counts are $`2,6,0`$. Thus the two conditional means for $`B`$ are $`9/14,1/2`$, giving the last two entries. Averaging over the 32 choices $`A,b`$, retaining exactly $`A\xi=L(a,b)e`$, proves (4).

### Torsion parity

For $`e=0,\xi\ne0`$, we need only a uniform upper bound strictly smaller than $`643/5376`$. If $`m=0`$ the prime set is empty. Otherwise write $`m=2^{k+1}m'`$ with $`m'`$ primitive. Choose an integral two-adic basis change $`B_0`$ with second column $`\xi`$, and replace $`H,U`$ by $`B_0^{-1}HB_0,B_0^{-1}U`$. The new $`H`$ is still Haar, with the same determinant bits for $`1+2H`$. The new $`U`$ has prescribed parity depending only on these bits, uniformly distributed above that parity.

Equation (3) requires the second column $`H_2`$ even, of probability $`1/4`$. Put $`H_2=2w,\ H_1=(a+2D,c+2E')^{\mathsf t}`$ in the new coordinates. As in §2 of the support note, $`a,b,c`$ are independent fair bits, and $`w_2\equiv a+b+D\bmod2`$. With $`V'=Um'`$ the event is
```math
w\in 2^k V'+
                           \langle H_1,2^{k+1}V'\rangle_{\mathbb Z_2}.
```
The volume before enforcing the parity of $`w_2`$ is $`2^{-k-1}|\det(H_1,V')|_2`$. For $`c=1`$ this is unchanged. For $`c=0`$ the parity test doubles the volume on a single parity of $`D`$, of probability $`1/2`$, and otherwise gives zero. In all cases the determinant absolute value is at most one, and at most $`1/2`$ when $`a=c=0`$. Thus the density for any fixed $`m`$ and torsion parity is bounded by
```math
\frac14\cdot\frac12
                         \left(\frac34+\frac18\right)
                                     =\frac7{64}<\frac{643}{5376}.  \tag{5}
```

## 2. From prime events to the error for a projection

For fixed $`v\ne0`$, let $`\delta(v)`$ be the maximum of the prime densities in (2) over the allowed $`m`$. The compactness and multiplicative counting proof of §§2–3 of the support note applies unchanged, giving
```math
\sum_{\substack{d\le X\\ v\in H_d}}f(d)
                    =X(\log X)^{\delta(v)-1+o(1)}                 \tag{6}
```
when $`\delta(v)>0`$, with the upper bound sufficient at zero. Indeed, at level $`j\ge1`$, allow one fixed residue of $`m\bmod2^j`$ and let the higher bits vary with the prime. The resulting finitely many prime sets give an upper bound by their separate multiplicative semigroups. The largest prime density decreases to the maximum for a fixed $`m`$ by compactness and continuity of the nested probabilities off the determinant-zero set. A maximizing $`m`$ gives the matching lower bound by the lifting argument after (2). Adding the bad primes to the upper bound does not change the exponent. This also gives the same estimates on any fixed interval $`[c_1X,c_2X]`$, $`0<c_1<c_2`$.

Now $`U_\chi(d)=0`$ exactly when $`v\in H_d`$ for some $`v`$ with $`\chi(v)=-1`$. Take the largest corresponding exponent in (4)–(5). In the last two rows of the table for (1), $`\chi`$ is trivial on both free generators. The value $`289/1792`$ is available exactly when $`\chi(T_0+S)=-1`$. Otherwise the largest is $`643/5376`$, which exceeds $`19/168,1/14`$ and the torsion bound. This proves (1). As another consequence, among moduli $`d\le X`$ with $`H_d\ne0`$, a fraction tending to one have $`H_d=\langle P_1\rangle`$ in $`V`$. Indeed $`9/28`$ is the unique largest exponent for a nonzero $`v`$. The same proof applies with the counting weight one in place of $`f`$.

## 3. Nonconstant positive-definite weights

Let $`l(v)=\sum_{\chi}\lambda_\chi\chi(v)`$ with $`\lambda_\chi\ge0`$, the Fourier description of positive definiteness on $`V`$. Suppose some nontrivial character has positive coefficient. Write $`\delta=\max_{\chi\ne1,\ \lambda_\chi>0}\delta_\chi`$, and define for $`s>1`$
```math
\begin{aligned}
    Z_l(s)&=\sum_{d\ge1}\frac{f(d)}{d^s}
                       \frac1{|H_d|}\sum_{v\in H_d}l(v),\\
    Z_1(s)&=\sum_{d\ge1} f(d)d^{-s}.
 \end{aligned}
```
The subscript one denotes the constant test. The coefficients of $`l(0)Z_1-Z_l`$ are nonnegative. By (1) their partial sums are $`X(\log X)^{\delta-1+o(1)}`$. Consequently
```math
(2^{s-1}-1)\big(l(0)Z_1(s)-Z_l(s)\big)
                                   =(s-1)^{1-\delta+o(1)}
                                        \quad(s\downarrow1).       \tag{7}
```
For the last step use partial summation and sandwich the summatory function between fixed multiples of $`X(\log X)^{\delta-1\pm\epsilon}`$ for any $`0<\epsilon<\delta`$ and all sufficiently large $`X`$. The substitution $`y=(s-1)\log X`$ gives the stated exponent.

The function $`(2^{s-1}-1)Z_1(s)`$ is holomorphic near one by (8) of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md). Equation (7) tends to zero with unbounded quotient by $`s-1`$. Thus $`(2^{s-1}-1)Z_l(s)`$ has **no meromorphic germ at one** agreeing with its values from the right. In particular a mod-two class autocorrelation, including any single nontrivial character projection, cannot use that same meromorphic passage at one. For a complex autocorrelation the Fourier coefficients are squared absolute values and the same conclusion applies. This argument makes no assertion about continuation along paths avoiding one.

## 4. Effect on the finite torsor sums

In either (1) of the divisor-duality note or (1) of [`incidence-character-pencil-modular-transfer.md`](incidence-character-pencil-modular-transfer.md), insert the weight $`l((P-Q)\bmod2G)`$ in the pair sum for $`P\equiv Q\bmod d`$. In the second case expand each square before insertion. In a single character projection the congruence kernel is
```math
\mathbf1_{P-Q\in K_d}\chi(P-Q)
             =\frac{1}{I_d}\sum_{\rho\in(G/K_d)^\vee}
                            (\rho\chi)(P-Q),\qquad I_d=[G:K_d].
```
The zero character occurs exactly once if $`U_\chi(d)=1`$ and otherwise never. For the unweighted Gaussian of the divisor-duality note, nontrivial $`\rho\chi`$ either vanish on summing over torsion or have shifted free frequency at distance $`\gg_E 1/(2I_d)`$ from the integral dual. Thus the same Poisson estimate applies at $`t=e^{3T}`$. For the determinant version, use the joint theta expansion of the transfer note with $`\rho`$ replaced by $`\rho\chi`$. The terms nontrivial on torsion again vanish, and each other shift has order at most $`2I_d`$. Bound (5) there still gives a total $`o(1)`$ error after the $`d`$-sum at its full scale. These estimates are absolute, so inserting finitely many characters causes no loss in the cancellation.

It follows that for either projected arithmetic discrepancy, its difference from $`l(0)`$ times the original discrepancy, taken in the order original minus projected, is
```math
\frac{C_0}{x_M} T^2
       \sum_{d\ge1} f(d)\sum_{\chi}\lambda_\chi(1-U_\chi(d))
       \left(\tfrac12\psi\!\left(\frac{\log(d/2)}T\right)
                          -\psi\!\left(\frac{\log d}T\right)\right)
            +o(1).                                                  \tag{8}
```
Here $`x_M=|\mathcal X[M]|`$, and $`C_0=d_E^2/R_E`$ in the first version or $`d_E^2/(140 R_E\Theta^2)`$ in the second, with $`\Theta`$ as in the transfer note. The replacement by $`1/(x_MN_d)`$ is exactly (5) of the divisor-duality note, whose proof gives an absolute error with bounded additional weights.

For the coefficient sum in (8) including $`T^2`$ but before division by $`x_M`$, §4 of the support note applies verbatim by (1) and the proportional interval bounds. For each $`0<\gamma<1`$ there is a fixed smooth nonnegative test $`\psi`$, supported in $`(-1,1)`$ with $`\psi(x)=x^2/2`$ near zero, for which the absolute value times $`e^{-\gamma T}`$ has infinite limsup. In particular if $`\mathcal X`$ is finite the projected arithmetic discrepancy is unbounded along a sequence, although the original total converges. Without that finiteness assertion the conclusion on the coefficient sum alone still holds.

One may use a common test for all 15 nontrivial characters, with the sequences allowed to differ. Fix an interval $`J`$ and a baseline admissible test strictly positive on $`J`$ as in the uniform boundedness argument of the support note. On the Fréchet space of real smooth functions supported in $`J`$, the sets on which the resulting rescaled discrepancy of the baseline plus the perturbation is bounded by an integer $`B`$ for every $`T\ge1`$ are closed. For each character these sets have empty interior. Otherwise subtraction on a neighborhood gives uniform boundedness for perturbations alone, contradicting the short-window telescoping argument there. By the Baire theorem there is a perturbation outside their countable union, as small in supremum as necessary to retain nonnegativity.

The companion checks the parity and determinant probabilities, all 15 maxima, and the character projections in explicit finite reductions. The estimates do not address a signed combination with cancellations among Fourier coefficients, or a different analytic regularization of the singularity in (7).

The companion calculation is in [`incidence-character-pencil-modular-projections-check.py`](../checks/incidence-character-pencil-modular-projections-check.py).
