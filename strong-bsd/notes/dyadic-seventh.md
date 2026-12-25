# Primitive character moments at the seventh layer

This note uses the conventions of [`dyadic-reflection.md`](dyadic-reflection.md) and [`dyadic-octic.md`](dyadic-octic.md) for the curve of conductor $`389`$ and the ring class fields of $`\mathbb Q(i)`$. Put $`a=7,\ D=64,\ m=16`$.

Let $`L_i=L'_{\chi_i}(1)`$ where
$`\chi_i(\sigma)=\exp(2\pi\mathrm i(2i+1)/64)`$, $`0\le i<16`$, and let $`\mathcal A_E>9.73`$ be as in [`dyadic-short.md`](dyadic-short.md). The sixteen inverse characters give the same heights. By the Gross–Zagier normalization in [`dyadic-reflection.md`](dyadic-reflection.md) (8), all $`L_i>0`$. Use $`\sigma`$ with slope $`-10/17`$ as in [`dyadic-tower.md`](dyadic-tower.md). A change of generator only permutes the characters compatibly with restriction.

## 1. Trigonometric moments

For $`0\le h<16`$ write
```math
A_h=\frac1{16}\sum_{i=0}^{15}
     \cos\left(\frac{(2i+1)h\pi}{32}\right)L_i .
```
Thus $`A_0`$ is the primitive mean and
```math
L_i=A_0+2\sum_{h=1}^{15}
     \cos\left(\frac{(2i+1)h\pi}{32}\right) A_h.                  \tag{1}
```
This follows by the finite cosine orthogonality relations, or by summing the primitive characters.

Use the kernel of [`dyadic-octic.md`](dyadic-octic.md) (4) at step $`64`$,
```math
K(n)=\frac4n K_0\left(\frac{\pi\sqrt n}{64\sqrt{389}}\right).
```
The exact same character expansion before averaging can be used with a translated projection. In detail, for positive odd $`x`$, even $`y`$ of either sign, put $`u=x^2+y^2`$. Define $`j\bmod64`$ by taking the slope $`y/x\bmod128`$ of $`x+\mathrm i y`$ and writing it as the $`j`$-th power of the slope of $`\sigma`$, under the group law $`(s+t)/(1-st)`$. The character average of this ideal times the cosine in $`A_h`$ gives half the sum of the ordinary primitive averages at $`j+h,j-h`$. Each such average is $`+1`$ at $`0`$, $`-1`$ at $`32`$, and zero elsewhere. A reversal of the Artin convention has no effect by conjugate symmetry.

Accordingly it suffices to enumerate $`y\ge0`$. Put $`b=\min(j,64-j)`$ taking $`0\le j<64`$. Skip $`b=16`$. Otherwise assign the pair to $`h=\min(b,32-b)`$ with sign $`s=1`$ if $`b<16`$, $`s=-1`$ otherwise. Double $`s`$ if $`h=0,\ y>0`$. These coefficients account for the pair of signs of $`y`$, including the undoubled $`y=0`$ contribution. For each such pair the full contribution to $`A_h`$ is
```math
\sum_{\substack{d\ge1\\(d,2\cdot389)=1}}
                   s\,d\,\chi_{-4}(d)\,a_u K(d^2u).               \tag{2}
```
The conductor in [`dyadic-quartic.md`](dyadic-quartic.md) increases with $`128\mathbb Z[\mathrm i]`$ here. Exactness follows from the nontrivial order-two value at slope $`64`$, as in [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md). The normalized newform coefficients are $`a_u`$.

## 2. Error beyond $`2^{26}`$

The kernel argument is greater than $`20.35`$ at $`n=2^{26}`$, using $`\pi>3.14`$ and $`\sqrt{389}<19.73`$. We show the absolute tail is less than $`1/1000`$ for each $`A_h`$. Recall that $`|a_u|\le d_2(u)\sqrt u`$ by the Hecke prime-power recursion and Hasse. Here $`d_2`$ counts positive divisors. For any $`X\ge1`$ the following bound counts all slopes with signs omitted,
```math
\sum_{\substack{d^2(x^2+y^2)\le X\\
                       d,x>0\ {\rm odd},\ y\ {\rm even}}}
                       d_2(x^2+y^2)
                      \ \le\ 1.6X(1+\log X).                      \tag{3}
```
Indeed the pairs with $`x>0`$ odd, $`y`$ even are the unique Gaussian generators of ideals of odd norm after fixing the unit. Their number up to norm $`X`$ is at most $`X`$, by the enclosing square with side parameter $`t=\lfloor\sqrt X\rfloor`$ and
$`\lceil t/2\rceil(2\lfloor t/2\rfloor+1)\le t^2`$.
Consequently the number of ordered pairs of such ideals with product norm at most $`X`$ is at most $`X(1+\log X)`$, by partial summation.

For an odd-norm ideal $`\mathfrak a`$,
```math
d_2(\mathrm N\mathfrak a)\le
             \sum_{\substack{m\ge1\\(m)\mid\mathfrak a}}
                      d_{\mathbb Z[\mathrm i]}(\mathfrak a/(m)),
```
where the right side counts ideal divisors after removing a rational factor. At a split prime of exponents $`i,j`$, the term removing no factor already gives $`(i+1)(j+1)\ge i+j+1`$. At an inert prime of exponent $`i`$, the sum gives $`(i+1)(i+2)/2\ge2i+1`$. Multiplying the inequalities and summing over odd $`m,d`$ proves (3), since $`\sum_{m\ {\rm odd}}m^{-2}=\pi^2/8<1.25`$.

Now $`K_0(v)\le\sqrt{\pi/(2v)}e^{-v}`$ by its integral representation and $`\cosh t\ge1+t^2/2`$. For the block $`2^{26+j}<n\le2^{27+j}`$, put $`X=2^{27+j}`$ in (3). Use $`d\sqrt u=\sqrt n`$, the lower bound on $`n`$ in the remaining denominator $`\sqrt n`$, and the kernel estimate at $`20.35\cdot2^{j/2}`$. The bound for $`j=0`$ is less than
```math
4\cdot1.6\cdot2\cdot8192\cdot20\cdot0.282
                                  /(2.718^{20}\cdot1.35).
```
Successive bounds have ratio less than $`1/100`$ by exponential decay, proving the claim.

## 3. Coefficient verification

The companion [`dyadic-seventh.py`](../checks/dyadic-seventh.py) supplies proposed traces from PARI at $`8192<p\le2^{23}`$ with $`p\equiv1\bmod4`$. The C++20 verifier sieves these primes independently and checks every proposed trace. It uses the direct Legendre count of [`dyadic-quartic.cc`](../checks/dyadic-quartic.cc) at all odd primes through $`8192`$, including $`389`$, and as a fallback for supplied values. In particular the mathematical check is independent of PARI.

For a proposed trace $`a`$ use Hasse's interval $`|a|\le2\sqrt p`$. For $`x\in\{0,\ldots,11\}`$ put $`t=4x^3+4x^2-8x+1`$, skipping zero modulo $`p`$. The twist
```math
V^2=W^3-3024t^2W+46224t^3
```
has point $`(W,V)=((36x+12)t,108t^2)`$. For $`t=1`$ the model comes from $`E`$ by $`W=36x+12,\ V=108(2y+1)`$. Hence the expected group order on this twist is $`n=p+1-\left(\frac tp\right)a`$. First check $`nP=O`$ at the displayed point. For each prime $`q\mid n`$ with $`(n/q)P\ne O`$, the order of $`P`$ contains the full $`q`$-part of $`n`$. If the product of these parts exceeds $`4\sqrt p`$, the order of the twist is forced to be $`n`$ by the width of Hasse's interval. Scalar multiplication uses the ordinary short Weierstrass doubling and mixed addition formulas in Jacobian coordinates $`W=X/Z^2,V=Y/Z^3`$. The addition step uses an affine second input, with equal and opposite cases handled separately.

Form the coefficients at odd integers by the Hecke recursion. A prime $`p>8192`$ dividing a Gaussian norm $`u\le2^{26}`$ must be split since an inert prime would divide the norm to at least the second power. Thus omitted inert primes above this threshold cause no error. Primes $`p>2^{23}`$ appear at most once, only in the tail. There we substitute $`\lfloor\sqrt{4p}\rfloor+1`$ for $`a_p`$, then take absolute values. The recursion at all other primes is exact and linear in this factor, giving a valid absolute majorant.

## 4. Finite sums

The verifier uses FLINT Arb at 132 bits. Terms $`n=d^2u<2^{16}`$ are summed at their exact kernel arguments. From $`2^{16}`$ through $`2^{23}`$ take integer blocks $`v\le n<v+512`$. The function $`K`$ is positive, decreasing and convex on the positive reals. This follows from the integral expression with $`e^{-c\sqrt n}`$ for $`K_0`$, since each integrand is positive, decreasing and convex in $`n`$, and multiplication by $`1/n`$ preserves all three properties. Therefore
```math
\frac{K(v)-K(v-512)}{512}
       \le\frac{K(n)-K(v)}{n-v}
       \le\frac{K(v+512)-K(v)}{512}
                          \qquad (v<n<v+512).
```
The code accumulates the coefficient sum and the positive and negative first moments about $`v`$ in each block and slope class. A ball containing both displayed endpoints thus encloses all needed slopes of the kernel. For $`2^{23}<n\le2^{26}`$ use the absolute majorant from §3 and monotonicity, evaluating the kernel at $`1024\lfloor\sqrt n/32\rfloor^2`$. The last endpoint $`2^{26}`$ has no contribution since $`n`$ is odd.

Here are size checks for the integer arithmetic. In the point computations $`p<2^{23}`$, the group formulas reduce each product separately modulo $`p`$, and the largest unreduced terms are bounded by $`16p^2+10^5p`$ in signed 64-bit arithmetic. Additions of a fixed number of residues, including the factors through eight in the doubling formulas, fit in signed 32 bits. In the sieve one has $`|a_u|\le4u`$ even with the substituted primes, using the divisor bound $`d_2(u)\le2\sqrt u`$ and at most a factor two in the Hasse majorant. A coefficient in (2) is thus bounded by $`8d u\le8n`$. The total number of triples up to $`M`$ is at most $`1.25M`$ even before using the slope condition, by the elementary Gaussian count in §2. The absolute block sums for $`M=2^{26}`$ and the first moments for $`M=2^{23}`$ are therefore below $`10 M^2`$ and $`5120 M^2`$, respectively. Both fit in signed 64 bits. The square root estimates used for integer cutoffs are corrected by exact comparisons.

With [`dyadic-quartic.cc`](../checks/dyadic-quartic.cc) alongside, use Python 3 with cypari2, and FLINT 3 with GMP and MPFR.

```bash
g++ -std=c++20 -O3 -Wall -Wextra dyadic-seventh.cc -lflint -lgmp -lmpfr -o dyadic-seventh
python3 -B dyadic-seventh.py | ./dyadic-seventh
```

## 5. Character products and the odd index

The verifier checks $`281402`$ supplied traces, with twelve direct fallback counts. For $`n=1,8,16`$, group the sixteen indices by $`2i+1`$ modulo $`4n`$ up to sign. Let $`M_n`$ be the geometric mean of the $`n`$ class averages of $`L_i`$. To bound $`M_n`$, take positive integer weights $`w_i`$ constant on the classes. Then
```math
M_n\le
             \frac{\sum_i w_i L_i}{16(\prod_i w_i)^{1/16}} .       \tag{4}
```
Apply the arithmetic and geometric means to the weighted class averages, including all weights with multiplicity. Evaluate the numerator by (1), summing the trigonometric coefficients before multiplying by the intervals for $`A_h`$. The weights in order of the representatives $`2i+1,\ 0\le i<n`$, and the checked upper bounds are

| $`n`$ | Weights | $`M_n`$ strictly below |
|---:|:---|---:|
| 1 | 1 | 29.74 |
| 8 | 36, 136, 56, 72, 24, 43, 14, 31 | 24.33 |
| 16 | 98, 210, 69, 41, 15, 27, 7, 18, 116, 130, 96, 53, 280, 47, 100, 22 | 18.31 |

As in [`dyadic-short.md`](dyadic-short.md) §1 this gives $`H(R)=4M_1/\mathcal A_E`$ for $`R=\sigma^{16}(1-\epsilon)Y_7`$. Here [`dyadic-units.md`](dyadic-units.md) (1) implies $`W_7<239`$, hence $`W_7=1`$ by [`dyadic-thirty-two.md`](dyadic-thirty-two.md). With the earlier exclusions of [`dyadic-fricke.md`](dyadic-fricke.md) this proves
```math
\boxed{\qquad \ell\mid J_7\quad\Longrightarrow\quad
                                      \ell\equiv\pm1\bmod32 .\qquad} \tag{5}
```
The possible primes are still split into two types by their residue degrees for the real trace field of conductor $`64`$.

For the full index let $`V=\mathbb Z[T](R/2)`$, $`T=\sigma+\sigma^{-1}`$, and use $`L,\Lambda`$ of [`dyadic-minimum.md`](dyadic-minimum.md). Then $`J_7=[\Lambda:V]`$, $`[\Lambda:L]=32`$. The determinant of [`dyadic-reflection.md`](dyadic-reflection.md) §4, in the same normalization as [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md) §5, gives
```math
\operatorname{covol}(V)=
            \frac{1}{\sqrt2}\left(\frac{2M_{16}}{\mathcal A_E}\right)^8
                <28467,\qquad
           \operatorname{covol}(T^2L)=\frac{128}{J_7}
                                      \operatorname{covol}(V).      \tag{6}
```
This also follows directly from the weights. The $`i`$-th real eigenspace for $`T`$, indexed by $`\{\chi_i,\bar\chi_i\}`$, contributes $`4L_i/(16\mathcal A_E)`$ to $`H(R)`$. Indeed both primitive projections of $`Y_7`$ have height $`H_{\chi_i}/64^2`$, the factor $`1-\epsilon`$ multiplies squared lengths by four, and $`H_{\chi_i}=128 L_i/\mathcal A_E`$. The trace form in the basis $`1,S_1,\ldots,S_{15}`$ has diagonal $`16,32,\ldots,32`$ by cosine orthogonality, for $`S_j=\sigma^j+\sigma^{-j}`$. This proves the covolume formula for the orbit of $`R/2`$. The determinant of $`T`$ has absolute value two.

For the degree-two factors put
```math
Z=\left(\prod_{\substack{\ell\mid J_7\\
                                      \ell\equiv31,33\bmod64}}
                           \ell^{v_\ell(J_7)}\right)^{1/2}.
```
Take $`U=\sigma^2+\sigma^{-2}`$, $`O=\mathbb Z[U]`$, and use [`dyadic-marked.md`](dyadic-marked.md) (4) at $`h=6`$ with (5). Then $`Z`$ is integral and for a fractional ideal $`I\supset O`$ of index $`Z`$ one has $`IR\subset L`$. The eigenspaces for $`U`$ collect the pairs $`i,15-i`$. By the same trace calculation in degree eight,
```math
\operatorname{covol}(O R)=
           2^{7/2}\left(\frac{4M_8}{\mathcal A_E}\right)^4 <113300,
   \qquad
  \operatorname{covol}(U^{-5}I R)=
           \frac{\operatorname{covol}(O R)}{32Z}.                  \tag{7}
```
The real span for this calculation has dimension eight. The division by $`U^5`$ stays in $`L`$ by the argument of [`dyadic-units.md`](dyadic-units.md) §2, since $`I`$ has odd index and $`U`$ has $`T`$-valuation two.

## 6. Packing with congruence conditions

Here is an elementary refinement of the packing used in [`dyadic-marked.md`](dyadic-marked.md). Suppose a Euclidean lattice $`M`$ of even rank $`r`$ has a decreasing filtration $`M=M_0\supset M_1\supset\cdots`$ with successive indices two and nonzero squared lengths in $`M_j`$ at least $`h+cj`$, $`h,c>0`$. For $`k=2`$ or $`3`$, set $`b=h+(1-2^{-k})c`$. Then
```math
\operatorname{covol}(M)^{-1}\le
          \frac{h+kc}{b}\left(\frac r2+1\right)!
                          \left(\frac2{\pi b}\right)^{r/2}.        \tag{8}
```

For a proof take $`N`$ distinct lattice points $`x_i`$. At each level $`j\ge1`$ the number of unordered pairs in the same residue class modulo $`M_j`$ is at least
$`\sum_{i=0}^{N-1}\lfloor i/2^j\rfloor`$, by distributing them as evenly as possible among the $`2^j`$ classes. Thus
```math
\sum_{i<j}\|x_i-x_j\|^2
       \ge(h+c)\binom N2-c\sum_{i=0}^{N-1}s_2(i),
```
where $`s_2`$ is the binary digit sum, using $`\sum_{j\ge1}\lfloor i/2^j\rfloor=i-s_2(i)`$.
We use $`2\sum_{i<N}s_2(i)/N\le k-1+N/2^k`$. This is checked directly for $`1\le N<64`$. For $`N\ge64`$, each bit is one at most half the time so the left side is at most $`\lceil\log_2 N\rceil\le N/8`$.

At any center $`y`$, take the lattice points with positive contribution to $`\sum_x(1-2\|x-y\|^2/b)_+`$. If there are $`N>0`$, use $`\sum_i\|x_i-y\|^2\ge N^{-1}\sum_{i<j}\|x_i-x_j\|^2`$. The displayed estimates then bound the sum by $`(h+kc)/b`$. Integration over a fundamental domain proves (8).

At $`D=64`$ a nonzero point of formal depth $`v`$ has squared length exceeding $`f(v)=0.254+0.693v/32`$, by the archimedean minimum and the dyadic contribution in [`dyadic-units.md`](dyadic-units.md). Apply (8) as follows.

* In (6) take $`M_j=T^{2+j}L`$ and $`k=3`$. The minimum depths are $`31+4j`$ by [`dyadic-minimum.md`](dyadic-minimum.md) (10), so take $`h=f(31),\ c=f(35)-h`$.
* In (7) take $`M_j=U^{j-5}I R`$ and $`k=2`$. The depths are at least $`27+8j`$ since $`R`$ starts at $`67`$, so use $`h=f(27),\ c=f(35)-h`$.

Both filtrations have the stated successive indices by their operator determinants. The resulting bounds, checked by [`dyadic-seventh.py`](../checks/dyadic-seventh.py) with $`\pi>3.141`$, are
```math
\boxed{\qquad J_7<42\cdot10^9,\qquad Z<97100 .\qquad}
```
These upper bounds impose no primitivity assertion for the remaining factors or absolute leading-term comparison over $`\mathbb Q`$.

The companion calculation is in [`dyadic-seventh.cc`](../checks/dyadic-seventh.cc).
