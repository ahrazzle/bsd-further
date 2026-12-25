# The eighth layer at level 389

Use the fields, points and conventions of [`dyadic-tower.md`](dyadic-tower.md), [`dyadic-reflection.md`](dyadic-reflection.md) and [`dyadic-minimum.md`](dyadic-minimum.md). Write $`a=8,\ D=128,\ m=32,\ R=\sigma^{32}(1-\epsilon)Y_8`$ and retain the normalization $`\mathcal A_E>9.73`$ from [`dyadic-seventh.md`](dyadic-seventh.md). For $`g=8,16`$ let
```math
Z_g=\left(\prod_{\substack{\ell\mid J_8\\
                   v_2(\ell^2-1)\le 3+\log_2 g}}
                  \ell^{v_\ell(J_8)}\right)^{g/32}.
```
We prove
```math
\begin{split}
     \ell\mid J_8&\ \Longrightarrow\quad \ell\equiv\pm1\bmod32,\\
     Z_8&<204\,617,\qquad Z_{16}<432\,000\,000\,000,\\
     J_8&<5.62\cdot10^{24}.                                       \tag{1}
\end{split}
```
Both $`Z_g`$ are integers. The first concerns residue degree four and the second includes the degree-two factors as well. The residue degree is for primitive traces, so degree one requires $`\ell\equiv\pm1\bmod128`$. These bounds apply also with $`s_8`$ in place of $`J_8`$ by divisibility.

## 1. Moments and coefficient cutoff

Use the 32 positive derivatives $`L_i`$ of [`dyadic-seventh.md`](dyadic-seventh.md) §1 at exponents $`2i+1\bmod128,\ 0\le i<32`$, and
```math
A_h=\frac1{32}\sum_{i=0}^{31}
       \cos\big((2i+1)h\pi/64\big)L_i,\qquad 0\le h<32.
```
Inversion gives $`L_i=A_0+2\sum_{h=1}^{31}\cos((2i+1)h\pi/64) A_h`$. The kernel and slope law from that note become
```math
K(n)=\frac4n K_0\left(\frac{\pi\sqrt n}{128\sqrt{389}}\right),
 \qquad s\oplus t=\frac{s+t}{1-st}\bmod256.
```
The character is primitive because the last rotation, of slope 128, has value $`-1`$. For $`u=x^2+y^2`$ with odd $`x>0`$ and even $`y\ge0`$, write $`y/x`$ as the $`j`$-th multiple of $`-10/17`$ under this law, $`0\le j<128`$. Set $`b=\min(j,128-j)`$ and skip $`b=32`$. Use $`h=\min(b,64-b)`$, with $`s=1`$ for $`b<32`$, $`s=-1`$ otherwise. Double $`s`$ for $`h=0,\ y>0`$. Just as in [`dyadic-seventh.md`](dyadic-seventh.md) (2), the summand for each positive $`d`$ coprime to $`2\cdot389`$ is
```math
s\,d\,\chi_{-4}(d)\,a_u K(d^2u).                 \tag{2}
```

The verifier [`dyadic-eighth.cc`](../checks/dyadic-eighth.cc) uses exactly the 281402 candidate split-prime traces of [`dyadic-seventh.py`](../checks/dyadic-seventh.py), for $`8192<p\le2^{23}`$. It repeats the proof by point orders and Hasse in [`dyadic-seventh.md`](dyadic-seventh.md) §3, with twelve fallback direct counts. At odd primes through 8192 and also inert primes through $`\sqrt{2^{27}}`$ it uses direct counts. Inert primes above that bound cannot divide a Gaussian norm $`u\le2^{27}`$.

Compute the coefficients at odd $`u\le 2^{27}`$ by the Hecke recursion, retaining the sign at every $`u`$ where all required primes are known. The only uncertainty is a split prime $`p>2^{23}`$, appearing at most once. Then the recurrence is linear in $`a_p`$ and the verifier marks the coefficient, using $`\lfloor2\sqrt p\rfloor`$ for $`a_p`$. The resulting absolute value majorizes the true one. The marker propagates from the quotient by the smallest prime factor since a removed prime is at most $`\sqrt{2^{27}}`$.

For exact coefficients use the convex secant method of [`dyadic-seventh.md`](dyadic-seventh.md) §4 with 132-bit Arb balls. Evaluate $`K(n)`$ directly below $`2^{16}`$, then use blocks of width 512 up to $`2^{23}`$ and width 4096 thereafter through $`2^{27}`$. Recompute both neighboring secants at the width change. At the marked terms of (2) use the absolute majorant and monotonicity at $`1024\lfloor\sqrt n/32\rfloor^2`$, where $`n=d^2u`$.

For the integer arithmetic put $`M=2^{27}`$. The point-order checks retain the bounds of [`dyadic-seventh.md`](dyadic-seventh.md) §4. Also $`|a_u|\le2u`$ by Hasse and $`d_2(u)\le2\sqrt u`$, including at substituted primes, so the coefficient in (2) is at most $`4M`$ in absolute value. The total number of triples is at most $`1.25M`$ as in that note. In a block of width $`w\le4096`$ there are at most
```math
\sum_{d\le\sqrt M}\frac{\sqrt M}{d}
                        \left(1+\frac{\sqrt w}{d}\right)
             \le \sqrt M(1+\log\sqrt M+2\sqrt w)<1\,620\,000 .
```
Indeed the allowed $`y^2`$ for each $`d,x`$ cover an interval of length at most $`w/d^2`$. Hence every first moment has absolute sum at most $`4M\cdot4096\cdot1\,620\,000<2^{63}`$. All cutoff square roots are checked by integer comparisons.

## 2. Tail in one slope class

For $`2^{27}<n\le2^{28}`$ we use a bound on a single slope. Include both signs of $`y`$, undoing the doubling in (2). Then the absolute weights of the character projection for $`A_h`$ are the average of the indicators of $`j\equiv h,-h\bmod64`$, with equal indicators at $`h=0`$. Each indicator specifies one slope modulo 128. For each such slope we claim
```math
\sum_{\substack{d^2\mathrm N\mathfrak a\le2^{28}\\
             \mathfrak a\ {\rm of\ fixed\ slope\ mod}\ 128}}
                d_2(\mathrm N\mathfrak a)\ \le\ 28\,939\,102.       \tag{3}
```
Here $`d`$ is positive odd and ideals of $`\mathbb Z[i]`$ are integral of odd norm with generators chosen as in §1, allowing signed $`y`$.

As in [`dyadic-seventh.md`](dyadic-seventh.md) §2, bound the divisor function by counting factorizations $`\mathfrak a=(b)\mathfrak b\mathfrak c`$ with positive odd $`b`$. Put $`r=2^{14},\ c=db`$, and double the count restricted to $`\mathrm N\mathfrak b\le r/c`$, since at least one of the two ideal factors has this property. The rational factor has trivial slope. For fixed $`\mathfrak b`$ of norm $`z`$, the second ideal therefore has prescribed slope and a generator with coordinates bounded by $`t=\lfloor r/(c\sqrt z)\rfloor`$. There are at most $`\lceil t/2\rceil`$ possible positive odd real coordinates, and for each at most $`1+\lfloor t/64\rfloor`$ signed imaginary coordinates by the congruence modulo 128. Summing the doubled product over $`d,b,\mathfrak b`$ gives (3). The routine slope_bound enumerates the norms $`z`$ with multiplicity by direct Gaussian counting.

Using $`K_0(v)\le\sqrt{\pi/(2v)}e^{-v}`$, $`d|a_u|\le\sqrt n\,d_2(u)`$, and an argument exceeding $`14.4`$ on this interval, the resulting error is less than
```math
28\,939\,102\frac{4\cdot0.331}
                              {11585\cdot2.718^{14}\cdot1.4}.
```
Beyond $`2^{28}`$ use the unrestricted dyadic blocks of [`dyadic-seventh.md`](dyadic-seventh.md) §2, with argument greater than $`20.35`$ at the initial endpoint. The first block has $`1+\log(2^{29})<22`$, and taking this linear factor at successive blocks preserves a ratio below $`1/100`$ for the bounds. The remaining tail is less than
```math
\frac{4\cdot1.6\cdot2\cdot16384\cdot22\cdot0.282}
                               {2.718^{20}\cdot1.35}\frac{100}{99}.
```
The sum of the two bounds is below $`1/250`$, added as a symmetric error to every $`A_h`$.

## 3. Character products

For $`g=1,8,16,32`$, group the 32 exponents modulo $`4g`$ up to sign and let $`M_g`$ be the geometric mean of the class averages. The verifier applies the weighted arithmetic-geometric mean inequality of [`dyadic-seventh.md`](dyadic-seventh.md) (4), combining trigonometric factors before using the moment intervals. In the order of representatives $`2i+1,\ 0\le i<g`$, it uses the following positive weights.

| $`g`$ | weights | $`M_g`$ strictly below |
|---:|:---|---:|
| 1 | 1 | 33.49 |
| 8 | 146,96,78,116,68,89,86,76 | 32.68 |
| 16 | 442,53,98,225,64,71,243,157,50,51,124,73,78,67,468,89 | 27.48 |
| 32 | 409,29,54,196,36,88,197,667,327,315,495,417,58,302,401,255,56,569,37,121,38,70,28,27,86,391,64,274,331,410,210,514 | 20.10 |

With [`dyadic-quartic.cc`](../checks/dyadic-quartic.cc) alongside, use C++20, FLINT 3 with GMP and MPFR, and Python 3 with cypari2.

```bash
g++ -std=c++20 -O3 -Wall -Wextra dyadic-eighth.cc -lflint -lgmp -lmpfr -o dyadic-eighth
python3 -B dyadic-seventh.py | ./dyadic-eighth
python3 -B dyadic-eighth-bounds.py
```

The raw moment and separate bound for the uncertain coefficients are printed before adding the symmetric errors. Each upper comparison for a product is an Arb inequality on the full ball, independent of rounding in its printed summary.

## 4. Three covolumes

We have $`H(R)=4M_1/\mathcal A_E<13.77`$ by the same projection as [`dyadic-seventh.md`](dyadic-seventh.md) §5. Thus $`W<239`$ by [`dyadic-units.md`](dyadic-units.md) (1). It follows that $`W=1`$ by [`dyadic-thirty-two.md`](dyadic-thirty-two.md), proving the first part of (1) together with the previous exclusions in [`dyadic-fricke.md`](dyadic-fricke.md).

Put $`T=\sigma+\sigma^{-1}`$, $`L=\ker(1+\epsilon:E(B_8)\to E(B_8))`$ and $`V=\mathbb Z[T](R/2)`$. In [`dyadic-minimum.md`](dyadic-minimum.md) we have $`d=11`$ and $`\Lambda\supset V,L`$ of indices $`J_8,2^{11}`$, respectively. The covolume formula of [`dyadic-seventh.md`](dyadic-seventh.md) §5 gives
```math
J_8\operatorname{covol}(L)
             =\frac{2^{11}}{\sqrt2}
                   \left(\frac{2M_{32}}{\mathcal A_E}\right)^{16}
                <10\,438\,218\,000\,000 .                           \tag{4}
```
Indeed each pair of characters contributes $`4L_i/(32\mathcal A_E)`$ to $`H(R)`$, and the trace Gram matrix on $`1,S_1,\ldots,S_{31}`$, $`S_j=\sigma^j+\sigma^{-j}`$, is diagonal with entries $`32,64,\ldots,64`$.

For $`g=8,16`$, put $`U_g=S_{32/g}`$ and $`O_g=\mathbb Z[U_g]`$. By [`dyadic-marked.md`](dyadic-marked.md) (4) with its parameter $`h=3+\log_2 g`$, a fractional ideal $`I_g\supset O_g`$ of index $`Z_g`$ satisfies $`I_g R\subset L`$. The eigenweights coalesce by grouping the $`2i+1`$ modulo $`4g`$ up to sign. The projected squared lengths of $`R`$ are therefore $`4/(g\mathcal A_E)`$ times the respective class averages. Using the diagonal trace Gram matrix with entries $`g,2g,\ldots,2g`$, we get
```math
\operatorname{covol}(O_g R)=
              2^{(g-1)/2}\left(\frac{4M_g}{\mathcal A_E}\right)^{g/2}.
```
The operator $`U_g`$ has determinant of absolute value two in this span and $`T`$-valuation $`32/g`$ at two. Put $`b_8=5,\ b_{16}=10`$. Then $`U_g^{-b_g}I_g R`$ still lies in $`L`$. Its order valuation at two drops by 20 from $`32-d=21`$, and all other primes are unchanged.

Use the following filtrations of successive indices two. Each $`M_j`$ in this table denotes a lattice, distinct from the character products of §3. The depth bounds follow from [`dyadic-minimum.md`](dyadic-minimum.md) (10), since $`R`$ starts at depth 131. The last column bounds the covolume at $`j=0`$ multiplied by the indicated index.

| rank $`r`$ | lattice $`M_j`$ | depth $`v+s j`$ at least | index | product below |
|---:|:---|:---|:---|---:|
| 32 | $`T^j L`$ | $`47+4j`$ | $`J_8`$ | $`10\,438\,218\,000\,000`$ |
| 16 | $`U_{16}^{j-10}I_{16}R`$ | $`51+8j`$ | $`Z_{16}`$ | $`46\,896\,027`$ |
| 8 | $`U_8^{j-5}I_8 R`$ | $`51+16j`$ | $`Z_8`$ | $`11\,517.87`$ |

By [`dyadic-green.md`](dyadic-green.md) (1), each nonzero vector of $`M_j`$ has squared length exceeding $`h+cj`$ with
```math
h=\frac12+\frac{10\cdot1.098}{32\cdot128}
                   +0.693\frac{27v}{2048},\qquad
    c=0.693\frac{23s}{2048}.
```
Here $`v<64`$, and the smaller slope after depth 64 may be used throughout. Apply [`dyadic-seventh.md`](dyadic-seventh.md) (8) with $`k=3,3,2`$ in the three rows. Explicitly the factor bounding the inverse covolume is
```math
\frac{h+kc}{b}(r/2+1)!
              \left(\frac{2}{3.14159 b}\right)^{r/2},
            \qquad b=h+(1-2^{-k})c .
```
Multiplication by the last column gives (1). The rational comparisons for the tails and the three covolumes are checked by [`dyadic-eighth-bounds.py`](../checks/dyadic-eighth-bounds.py). The remaining prime classes are open.
