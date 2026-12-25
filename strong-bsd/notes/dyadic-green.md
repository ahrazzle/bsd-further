# A lower height bound with three linear factors

Use $`E:y^2+y=x^3+x^2-2x`$, the full canonical height $`H`$ of the abscissa, and the notation $`L\subset E(B_a)`$, $`D=2^{a-1}`$, $`h(P)`$ of [`dyadic-minimum.md`](dyadic-minimum.md). For $`0\ne P\in L,\ a\ge4`$, put $`\beta=h(P)/D`$ and $`t_+=\max(t,0)`$. We prove
```math
\boxed{\quad H(P)>
     \frac12+
     \left(\frac{27}{32}\,2\beta-\frac{(2\beta-1)_+}{8}\right)\log2
                         +\frac{10\log3}{32D} .\quad}               \tag{1}
```
One may always take the maximum with $`0.254+2\beta\log2`$, from the archimedean minimum in [`dyadic-fifth.md`](dyadic-fifth.md) §1. At the seventh layer (1) gives $`H(P)>0.925`$ even at the minimum possible depth $`23`$.

## 1. Product formula

For $`z=x(P)`$ over the complex numbers, write $`g(z)`$ for the archimedean duplication limit of [`dyadic-uniform.md`](dyadic-uniform.md) §4. It depends only on the abscissa. Section 2 below proves
```math
g(z)>\frac12+\frac1{32}\log|W(z)|,\qquad
                    W(z)=z^4(z-1)(2z-1)^4,                       \tag{2}
```
for $`W(z)\ne0`$. For the point of (1), the abscissa $`x=x(P)`$ has normalized dyadic valuation $`-2\beta`$, which is negative and different from $`-1`$ since $`h(P)`$ is odd. Thus all three factors are nonzero.

Use valuations with $`v_\mathfrak p(p)=1`$ over a rational prime $`p`$, and average with local degree weights. By [`dyadic-minimum.md`](dyadic-minimum.md) §2 there is no finite correction to the ordinary local logarithmic height of $`x`$, including at $`389`$. Apply (2) to all archimedean terms and use the product formula. At each finite place the remaining contribution, in units of $`\log p`$, is
```math
(-v_\mathfrak p(x))_+
                        +\frac{v_\mathfrak p(W(x))}{32}.           \tag{3}
```
This term is nonnegative away from two by integrality and the degree nine. At two it is $`2\beta-(10\beta+4(2\beta-1)_+)/32`$. In particular the linear factors consume part of the original dyadic term.

For the additional term at three, average over the $`D`$ rotations of $`P`$ at a fixed place of $`H_a`$. This gives the correct local weights since $`P`$ is fixed by the reflection $`d`$ defining $`B_a`$, so the rotations represent all embeddings of $`B_a`$. Three is inert in $`K`$ and unramified in the tower, so Frobenius is a reflection. It fixes $`B_2=\mathbb Q(\sqrt{-2})`$ because three splits there. Thus it is conjugate to $`d`$, since the reflections $`\sigma^j d`$ fixing $`B_2`$ are precisely those with $`j`$ even. Take the place so its Frobenius is $`d`$.

At $`j=0,D/2`$, Frobenius fixes the reductions of $`\sigma^jP`$, and the finite abscissas modulo three are among $`0,1,-1`$. Thus (3) is at least $`1/32`$. At $`j=D/4,3D/4`$, Frobenius sends the reductions to their negatives by $`\epsilon P=-P`$. They lie in the kernel of Frobenius plus one, of order two. Indeed $`E(\mathbb F_3)`$ has order six and $`E(\mathbb F_9)`$ has order twelve, and the trace onto $`E(\mathbb F_3)`$ is surjective since Frobenius plus one is a surjective isogeny over the algebraic closure and each inverse image of a rational point is fixed by Frobenius squared. The sole nonzero point in the kernel has $`x=-1`$, as $`4x^3+4x^2-8x+1=(x+1)(x^2+1)`$ modulo three. Hence $`2x-1`$ vanishes modulo three there and (3) is at least $`4/32`$. At a pole (3) is at least $`23/32`$ in either case. This proves the extra term in (1).

## 2. An integer disk check

Let $`F,G`$ be the homogeneous duplication forms of [`dyadic-minimum.md`](dyadic-minimum.md) §2,
```math
F(u,v)=u^4+4u^2v^2-2uv^3+3v^4,\qquad
 G(u,v)=4u^3v+4u^2v^2-8uv^3+v^4 .
```
From [`dyadic-short.md`](dyadic-short.md) (2) and the archimedean minimum of [`dyadic-fifth.md`](dyadic-fifth.md) §1,
```math
g(z)>\max(\log|z|-0.083,\ 0.254).
```
Indeed $`(\log0.78)/3>-0.083`$ and $`(\log2.78)/4>0.254`$. At $`|z|\ge4`$ this proves (2) immediately using $`|W(z)|\le(5/4)(9/4)^4|z|^9`$. It suffices by conjugation to cover the rectangle $`[-4,4]\times[0,4]`$.

For a square of center $`(x+\mathrm i y)/d`$ and half-side $`1/d`$, let $`A_0=dz,\ B_0=d`$, and iterate
$`(A_{j+1},B_{j+1})=(F(A_j,B_j),G(A_j,B_j))`$. Then for $`0\le j\le3`$,
```math
g(z)>4^{-j}\max\big(\log|A_j|-0.083,\ \log|B_j|+0.254\big)-\log d .
```
This is the homogeneity of the duplication limit, with the same bound at $`B_j=0`$ by the leading terms. Put $`m=64/4^j`$. If $`|dz|,|dz-d|,|2dz-d|`$ are bounded by $`u,v,w`$, it is enough to check at least one of
```math
\begin{aligned}
      |A_j|^m &\ge e^{32+0.083m}d^{46}(u^4vw^4)^2,\\
      |B_j|^m &\ge e^{32-0.254m}d^{46}(u^4vw^4)^2 .
 \end{aligned}
```
The exponent $`46=64-2\cdot9`$ retains the denominators in the three linear factors.

Run with Python 3.10 or later and assertions enabled.

```bash
python3 -B dyadic-green.py
```

The script uses centers in $`\mathbb Z[\mathrm i]`$, rounding upper bounds for absolute values by the integer square root plus one. For the first step it expands in the first input to the quartics at $`x+\mathrm i y,d`$ with error of absolute value at most $`\sqrt2`$, bounding the four Taylor terms separately. For subsequent steps on two disks with center absolute values bounded by $`a,b`$ and radii $`r,s`$, the error of a monomial $`u^iv^j`$ is bounded by
$`(a+r)^i(b+s)^j-a^ib^j`$ by expansion. Lower bounds for output absolute values subtract the radius from the rounded-down center length. The exponential bounds use rational Taylor sums through degree 180 with twice the next term added for the tail, valid for arguments between zero and 38. Each uncertified square is subdivided into four. Starting at the eight squares of half-side one, the check visits 24112 squares and certifies $`134,1416,11733,4803`$ of them at iterations $`0,1,2,3`$, respectively. This proves (2).

The companion calculation is in [`dyadic-green.py`](../checks/dyadic-green.py).
