# Four nested Poisson sums at the seventh layer

With $`J_7,Z`$ as in [`dyadic-seventh.md`](dyadic-seventh.md) we obtain
```math
\boxed{\qquad J_7<7\,943\,000\,000,\qquad
                            Z<42\,882 .\qquad}                     \tag{1}
```
We use the character products in that note and [`dyadic-green.md`](dyadic-green.md). The extra packing calculation is an exact polynomial certificate. In particular the remaining primes dividing $`J_7`$ in classes $`31,33\bmod64`$ are all below $`42\,882`$. The classes $`\pm1\bmod64`$ retain the larger bound.

## 1. Filtrations

In a real Euclidean space of dimension $`2n`$ let $`M_0\supset M_1\supset M_2\supset M_3`$ be full lattices of successive indices two. Put
```math
h(v)=\frac12+\frac{10\cdot1.098}{32\cdot64}
                   +0.693\left(\frac{27v}{1024}
                                   -\frac{(v-32)_+}{256}\right).
```
We take the following data.

| $`n`$ | $`M_j`$ | $`v_j`$ | $`\alpha`$ | Upper bound on $`\operatorname{covol}(M_0)`$ |
|---:|:---|:---|---:|:---|
| 8 | $`T^jL`$ | $`23+4j`$ | $`0.12`$ | $`32\cdot28467/J_7`$ |
| 4 | $`U^{j-5}I R`$ | $`27+8j`$ | $`0.14`$ | $`113300/(32Z)`$ |

These are the two lattices of [`dyadic-seventh.md`](dyadic-seventh.md) §§5–6, starting at $`L`$ itself in rank sixteen. Formula (1) of [`dyadic-green.md`](dyadic-green.md) shows every nonzero vector in $`M_j`$ has squared length exceeding $`h(v_j)`$, since the depths are at least $`v_j`$ and the bound increases with depth.

## 2. Polynomial test

Use the normalized Laguerre polynomials
```math
P_i(x)=\sum_{k=0}^i\binom{i}{k}
                        \frac{(-2x)^k}{n(n+1)\cdots(n+k-1)}.
```
Write $`\mathcal T P_i=(-1)^i P_i`$, extending by linearity. With Fourier character $`e^{-2\pi \mathrm i y\cdot z}`$, a polynomial $`A`$ gives the transform
```math
e^{-|y|^2/\alpha}A(|y|^2/\alpha)\quad\longmapsto\quad
    (\pi\alpha)^n e^{-\pi^2\alpha|z|^2}
                     (\mathcal T A)(\pi^2\alpha |z|^2).
```
To see this, use
```math
\sum_{i\ge0}\binom{n+i-1}i P_i(x)t^i
         =(1-t)^{-n}\exp\big(-2xt/(1-t)\big)
```
by the binomial series. Multiply by $`e^{-x}`$, take $`x=|y|^2/\alpha`$ and apply the Gaussian transform. The result is the same generating expression with $`t`$ replaced by $`-t`$, after the displayed changes of scale. Coefficients can be taken by differentiation at zero, dominated locally by a polynomial times a decreasing Gaussian for each derivative order.

Take four real polynomials $`B_0,\ldots,B_3`$, and put $`B_4=0`$. Set
```math
A_j=\mathcal T(B_j-B_{j+1}/2),\qquad
             C_j=\sum_{k=0}^j A_k .
```
The certificate verifies
```math
\begin{gathered}
          B_j(x)\ge0\quad(x\ge0),\qquad
          C_j(x)\le0\quad(x\ge h(v_j)/\alpha),\\
                       B_0(0)>0,\qquad C_3(0)>0 .                 \tag{2}
 \end{gathered}
```
Apply Poisson summation to the four functions with polynomials $`A_j`$, each on $`M_j`$, and sum. On the original side a nonzero $`y`$ belongs to the initial segment through some $`M_j`$, so its combined contribution is nonpositive by (2). The sum is therefore at most $`C_3(0)`$. On the dual side a frequency $`z`$ belongs to a final segment starting at some $`M_i^*`$. After extracting the common Gaussian and $`(\pi\alpha)^n/\operatorname{covol}(M_0)`$ its combined polynomial is
```math
\sum_{j=i}^3 2^{-j}(B_j-B_{j+1}/2)=2^{-i} B_i,
```
nonnegative by (2). Keeping the zero frequency gives
```math
\operatorname{covol}(M_0)
                      \ \ge\ (\pi\alpha)^n B_0(0)/C_3(0).          \tag{3}
```
All series are absolutely convergent.

## 3. Exact certificate

Run with Python 3.10 or later and assertions enabled.

```bash
python3 -B dyadic-packing.py
```

The arrays B16 and B8 give the successive $`B_j`$ by coefficients in the $`P_i`$ basis, in order from $`i=0`$, of degrees at most 17 and 15 respectively. A numerical linear program suggested these integers. Verification uses only integer and rational arithmetic. When converting to monomials the program scales by the positive common factor $`n(n+1)\cdots(n+d-1)`$, $`d`$ the degree limit. For the primal inequalities it tests $`-2C_j`$.

For $`p(x)\ge0`$ on $`x\ge r`$, form the polynomial
```math
(1-t)^d p\big(r+t/(1-t)\big)
                               \qquad(0\le t\le1).
```
Its degree-$`d`$ Bernstein coefficients are the coefficients of $`x^k`$ in $`p(r+x)`$ divided by $`\binom dk`$. The code clears denominators and checks nonnegativity of all coefficients on each accepted subinterval. Otherwise it subdivides at the midpoint with the two edge lists of the repeated pairwise averaging triangle. This formula follows by substituting $`t/2`$ and $`(1+t)/2`$ in the Bernstein basis and expanding by the binomial theorem. Omitting the divisions by two and shifting each edge entry by the remaining power of two scales both lists by $`2^d`$.

The checks use 204 accepted subintervals in rank sixteen and 169 in rank eight, summed over all polynomials. For (3), the script uses $`\pi>3.14159`$ by alternating Taylor sums for $`16\arctan(1/5)-4\arctan(1/239)`$. The two comparisons with the first table give (1).

The companion calculation is in [`dyadic-packing.py`](../checks/dyadic-packing.py).
