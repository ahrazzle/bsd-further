# Independent calculation of the ordinary regulator at 11

For $`p=11`$ use the short equation for the curve of conductor 19040,
```math
E_0:\quad y^2=f(X)=X^3-73X+72,\qquad
       P=(-8,12),\quad Q=(-1,12).
```
The change of variable to $`y^2=x(x-10)(x-17)`$ is $`x=X+9`$. It preserves the differential $`dX/(2y)`$ and the minimal discriminant. These points give the free basis of [`tame-height.md`](tame-height.md) §5.

Here is an independent rational-arithmetic calculation of a scalar needed in [`tame-ordinary.md`](tame-ordinary.md). We use the cyclotomic height with logarithm $`\log_p(p)=0`$, full abscissa normalization and the ordinary unit-root splitting. In particular we take the unit-root sigma formula in §2 as the height convention. With $`\mathcal H`$ the bilinear form divided by $`\log_p 2`$, the result on $`P,Q`$ modulo $`11^{15}`$ is
```math
\mathcal H\equiv
 \begin{pmatrix}
 689458419915728&245467610057050\\
 245467610057050&926115550014134
 \end{pmatrix},\qquad
 \boxed{\det\mathcal H\equiv3947004961769190}.                     \tag{1}
```
The proposed comparison with the ordinary Selmer connecting map is in [`tame-splitting.md`](tame-splitting.md), together with a second calculation of the slope using two formal coefficients. No comparison with an analytic leading coefficient is used to select a slope or a sign.

## 1. The slope

Put $`\omega=dX/(2y),\ \eta=X\omega`$. We use the standard identification of good-reduction crystalline Frobenius with the overconvergent de Rham pullback on the affine curve with $`y\ne0`$, taking the minus eigenspace under $`y\mapsto-y`$. The two classes above give the basis. Removing the fixed points of the involution adds only plus classes by the residue sequence. We give the truncation and reduction details so that the arithmetic in this application of the usual Frobenius calculation can be reproduced.

With $`\Delta=f(X^p)-f(X)^p`$, the lift of Frobenius sends
```math
X\mapsto X^p,\qquad y\mapsto y^p(1+\Delta/f(X)^p)^{1/2}.
```
Thus on $`X^i\omega`$, $`i=0,1`$, the pullback is the sum over $`j\ge0`$ of
```math
p\binom{-1/2}j X^{p(i+1)-1}\Delta^j
                          \frac{dX}{2y^{p(2j+1)}} .                \tag{2}
```
Here $`\Delta\in p\mathbb Z[X]`$ has degree $`3p-2`$. For a numerator $`U`$ over $`2y^{2r+1}`$ with $`r>0`$, write $`U=D f+V f'`$ with $`\deg V<3`$, using invertibility of $`f'`$ modulo $`f`$. Replace $`U`$ by $`D+2V'/(2r-1)`$ and $`r`$ by $`r-1`$, subtracting an exact differential by the formula for $`d(V/y^{2r-1})`$. At $`r=0`$ subtract multiples of
```math
d(X^l y)=(2lX^{l-1}f+X^l f')\omega
```
until the degree is at most one. We use exact fractions, removing the denominators only after the full reduction of each term.

For an integral numerator of degree $`d`$ the reduction loses at most
```math
\left\lfloor\log_p\max(1,2r-1,2d-6r-1)\right\rfloor
```
digits. To see this, collect the subtracted exact terms as $`dH`$, with $`H`$ a sum of fractions $`V_l/y^{2l-1}`$ for $`1\le l\le r`$ and a polynomial times $`y`$. At the three simple roots of $`f`$, work over the unramified splitting extension with local coordinate $`y`$. The original differential has integral Laurent coefficients and pole order at most $`2r`$. The principal parts of $`H`$ are determined by integration with denominators at most $`2r-1`$. Starting with the most negative power, recover the three values of each $`V_l`$ from these principal parts after removing the previously found fractions. Interpolation costs no further digits since the root differences are units. At infinity take the odd uniformizer $`t`$ with $`X=t^{-2}`$ and $`y=-t^{-3}(1+O(t^4))`$. The fractions just treated have at worst a simple pole. The polynomial times $`y`$ has triangular leading powers $`t^{-2l-3}`$ with unit coefficients. These powers of the primitive come from pole orders at least four of the original differential, since $`1,X`$ times $`\omega`$ have pole order at most two. They use integration denominators at most $`2d-6r-1`$. The remaining coefficients in the basis have the same bound by subtraction.

In (2) the loss is therefore at most $`1+\lfloor\log_p(2j+1)\rfloor`$. The binomial coefficient is $`p`$-integral. Each reduced term has valuation at least $`j-\lfloor\log_p(2j+1)\rfloor`$. We can discard $`j\ge n+2`$ for the precisions $`4\le n\le52`$ used in the program, by monotonicity and $`2(n+2)+1<p^2`$. In particular at $`n=17`$ the two columns give
```math
F\equiv\begin{pmatrix}
      446706207522207578&76432513709509937\\
      436661508826496855&58740820977086189
    \end{pmatrix} \pmod {11^{17}} .
```
We check trace $`-4`$, determinant $`11`$, and that the first column vanishes modulo $`11`$. For $`F=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$, the iteration $`s\mapsto(as+b)/(cs+d)`$ on $`\mathbb Z_p`$ is a strict contraction since $`d`$ is a unit and the determinant has valuation one. Starting at zero, $`n`$ steps suffice. The unit eigenvector is $`\eta+s_2\omega`$ with
```math
s_2\equiv272626343409054346,\qquad
 \alpha=c s_2+d\equiv445907342391952162\pmod {11^{17}} .
```

## 2. A formal height with no square-root choices

For $`U=P,Q,P+Q,P-Q`$, put $`V=[16]U`$. The script checks that $`V`$ is formal at 11 and has nonsingular reduction at the bad primes $`2,5,7,17`$. Write $`X(V)=u/d`$ in lowest terms, $`d>0`$, and set $`z=d/u=t^2`$, with $`t`$ as at infinity in §1. Thus $`v_p(z)\ge2`$.

For the full cyclotomic sigma height use
```math
H_p(U)=
          \frac{\log_p d-2\log_p\sigma_{s_2}(t)}{16^2},\qquad
       -d\left(\frac{d\log\sigma_{s_2}}{\omega}\right)
                                      =(X+s_2)\omega .             \tag{3}
```
The formal sigma is odd with leading term $`t`$. Here and throughout $`\log_p`$ on scalars denotes the branch zero on $`p`$ and on roots of unity. The slope term corresponds to the unit-root line for the given abscissa coordinate. The arithmetic below also gives a direct check of this convention under translations.

Put $`C(z)=(1-73z^2+72z^3)^{-1/2}=\sum C_i z^i`$ and $`C_{-1}=0`$. Then $`\omega=C(t^2)dt`$. Integrating (3) once gives
```math
\frac{d\log\sigma_{s_2}}{\omega}
         =t^{-1}\sum_{i\ge0} b_i t^{2i},\qquad
            b_i=-\frac{C_i+s_2 C_{i-1}}{2i-1}.
```
There is no integration constant by oddness. In particular $`b_0=1`$. Multiplying by $`C(t^2)`$ and integrating again,
```math
16^2 H_p(U)=\log_p u
                -\sum_{i\ge1}\frac{z^i}{i}\sum_{j=0}^i b_j C_{i-j}. \tag{4}
```
In this formula the choice of sign of $`t`$ has disappeared. The $`C_i`$ are $`p`$-integral by the binomial series. Each summand has valuation at least
$`2i-\lfloor\log_p i\rfloor-\lfloor\log_p(2i-1)\rfloor\ge i`$, using $`p=11`$. Thus terms $`i\ge n`$ can be discarded modulo $`p^n`$, and replacing $`s_2`$ by its residue in §1 also suffices. For $`\log_p u`$ expand $`\log(1+(u^{10}-1))/10`$, truncating after $`2n`$ terms. The argument of the power series lies in $`p\mathbb Z_p`$, so the omitted terms vanish at this precision.

Polarize (4) by $`(H_p(P+Q)-H_p(P)-H_p(Q))/2`$, checking also the subtraction formula with $`P-Q`$. All three entries are multiples of 11. Since $`v_p(\log_p 2)=1`$, the calculation modulo $`11^{17}`$ suffices for (1). With $`e_p=(1-\alpha^{-1})^2`$ it gives
```math
e_p\equiv3915341117407384,\qquad
         2 e_p\det\mathcal H\equiv832181069669838\pmod{11^{15}} .   \tag{5}
```
Equation (5) uses multiplication of the computed quantities. The analytic calculation of the last residue is independent.

## 3. Checking the coordinate change

Run [`tame-sigma.py`](../checks/tame-sigma.py) with Python 3.10 or later, with assertions enabled. The default calculation of (1)–(5) needs only the standard library. The optional `--pari` comparison uses cypari2. On the short equation, PARI 2.19.1 agreed on the entire Frobenius matrix at the displayed precision, the ordinary slope, the height matrix and its determinant. A discrepancy occurred on translations of the equation. Here is a way to reproduce and detect it.

Set $`x=X+r`$, and take the equation
```math
y^2=x^3-3r x^2+(3r^2-73)x+72+73r-r^3 .
```
Then $`\eta_r=\eta+r\omega`$ and $`s_{2,r}=s_2-r`$. Thus the differential on the right of (3) is unchanged. The denominator of the rational abscissa is unchanged as well. For a height vector $`f\omega+g\eta`$, ordinary projection is $`f-s_2g`$. Changing basis gives
```math
f_r=f-rg,\qquad g_r=g .
```
These identities apply to each entry of a bilinear height matrix. The optional check compares all entries. In the observed version `ellpadics2` transformed by $`-r`$ as expected, but `ellpadicheightmatrix` gave $`f_r=f+rg`$ and $`g_r=g`$ to the tested precision. Thus the projected matrix had an additional $`2rg`$. Removing that term restored agreement for every shift checked. For illustration these are the raw determinants from `ellpadicregulator` after division by $`\log_p(2)^2`$.

| $`r`$ | −9 | −3 | −1 | 0 | 1 | 2 | 3 | 9 | 11 | 33 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| residue modulo 121 | 101 | 13 | 24 | 90 | 35 | 101 | 46 | 79 | 90 | 90 |

At $`r=9`$ the unadjusted value 79 would give a ratio of 13 instead of 2 modulo 121 in the ordinary comparison. Shifts divisible by 11 require more digits to see the discrepancy. The test also accepts a library returning the invariant projected result with the expected coordinate change. This observation concerns the indicated version, models and precision. It supplies no assumption about other library versions.
