# A two-direction test at primes congruent to 7 or 9 modulo 16

Use the notation and hypotheses of [`dyadic-uniform.md`](dyadic-uniform.md). In particular
```math
E:y^2+y=x^3+x^2-2x,\quad N=389,\quad D=2^{a-1},\quad
 m=D/4,\quad \epsilon=\sigma^{D/2},\quad R=\sigma^m(1-\epsilon)Y_a .
```
Here $`J_a`$ is the odd index of the projected plus columns in the full projected lattice and $`s_a\mid J_a`$ is the relative Sha square root. We prove
```math
\boxed{\qquad a\ge66,\quad \ell\equiv7,9\bmod16
              \quad\Longrightarrow\quad \ell\nmid J_a\qquad}         \tag{1}
```
for every prime $`\ell`$. Combining with [`dyadic-uniform.md`](dyadic-uniform.md), at these levels every prime divisor of $`J_a`$, $`s_a`$, or $`J_a/s_a`$ is $`>47`$ and $`\equiv\pm1\bmod16`$.

For $`6\le a\le65`$ we give a finite list criterion leaving only the following possible exceptions in the two residue classes. The counts refer to distinct primes in the union over the indicated levels, and are upper bounds for the actual prime divisors.

| Levels | Candidate count | Largest candidate |
|---|---:|---:|
| 6 through 18 | 125 | 3769 |
| 19 through 27 | 26 | 647 |
| 28 through 65 | 28 | 743 |

The computation in [`dyadic-pell.py`](../checks/dyadic-pell.py) uses only rational arithmetic and finite field operations. Run it with Python 3.10 or later and assertions enabled. The large-level statement (1) does not require the Bessel bound at the smallest levels.

## 1. A quadratic combination

Take $`a\ge6`$ throughout. Let $`\gamma=\sigma^{D/8}`$ and $`S=\gamma+\gamma^{-1}`$. It is self-adjoint on the point lattice for the absolute canonical pairing, commutes with the reflection and satisfies $`S^2=2`$ on the $`\epsilon`$-minus part. In the notation of [`dyadic-minimum.md`](dyadic-minimum.md), $`S=S_{m/2}(T)`$, with $`T=\sigma+\sigma^{-1}`$.

Fix a prime $`\ell\equiv7,9\bmod16`$. By [`dyadic-graph.md`](dyadic-graph.md) suppose $`\ell\ge53`$. Since $`v_2(\ell^2-1)=4`$, the order of $`\ell`$ modulo $`D`$ up to sign is $`m/2`$. Thus $`S_m`$ has two simple factors of degree $`m/2`$ modulo $`\ell`$. They are $`S_{m/2}\pm\theta`$, where $`\theta^2=2\bmod\ell`$, by the doubling identity for these polynomials. If $`\ell\mid J_a`$, the kernel on reducing the column lattice in the projected lattice contains at least one of these two components. Consequently, after choosing a sign of $`\theta`$, we have
```math
(u+vS)R\in\ell L
                  \qquad\text{whenever }u+\theta v=0\bmod\ell .     \tag{2}
```
Indeed such a coefficient kills the complement of a component in the kernel, and multiplying the projected generator $`R/2`$ by two puts it into the integral group $`L`$.

The ring $`\mathbb Z[\sqrt2]`$ is norm Euclidean. Round the two coefficients separately, so the absolute norm of the error is at most $`1/2`$. Choose $`u+v\sqrt2`$ generating the ideal in (2), of absolute norm $`\ell`$. Both $`u`$ and $`v`$ are nonzero modulo $`\ell`$. We can choose the generator so that
```math
P=\frac{(u+vS)R}{\ell}\in L,\qquad
                     H(P)\le\frac{\sqrt2}{\ell} H(R).                \tag{3}
```
In fact let $`H_+,H_-`$ be the squared lengths of the projections of $`R`$ on the two real eigenspaces of $`S`$. Both are nonzero since $`R\ne0`$ is rational and $`S`$ has irrational eigenvalues. The new squared length before division by $`\ell`$ is
```math
(u+v\sqrt2)^2 H_+ + (u-v\sqrt2)^2 H_- .
```
Multiplication by $`(1+\sqrt2)^j`$ changes the two terms by reciprocal factors. At the real balancing exponent both would equal $`\ell\sqrt{H_+H_-}`$. Rounding that exponent to the nearest integer bounds their sum by $`2\sqrt2\,\ell\sqrt{H_+H_-}\le\sqrt2\,\ell H(R)`$.

All translates of $`R`$ have dyadic formal depth at least $`2D+6`$ in $`H_a`$ by [`dyadic-minimum.md`](dyadic-minimum.md) §4. Thus $`P`$, formal by its sign, has at least the same depth by odd division. By the height bound (5) there
```math
H(P)>2\log2+\tfrac1{12}\log(8/5)>\sqrt2,\qquad
                                \ell<H(R).                          \tag{4}
```

## 2. Opposite labelings from two prescribed starting paths

Let $`r\ge43,\ r\equiv3\bmod4,\ r\ne N,\ell`$ be a prime. We show that if (2) holds and
```math
r\le Z=\frac{2^{(a-7)/2}}{600a},             \tag{5}
```
then $`E(\mathbb F_{r^2})[\ell]=0`$. Otherwise [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md) §4 gives a nonconstant function $`f`$ on the supersingular level pairs by reducing $`\phi`$ modulo $`\ell E(\mathbb F_{r^2})`$.

Write $`n=a-3`$. In the frame of a conductor-$`2^n`$ parent, the last eight leaves are labeled by the lines
```math
(1,bj)\bmod8,\qquad j\bmod8                     \tag{6}
```
with $`b`$ an odd constant, as in [`dyadic-graph.md`](dyadic-graph.md) §2. The increment in $`j`$ is $`\gamma`$, of parameter $`2^n b\bmod2^{n+3}`$. At all levels where (5) occurs, $`n\ge3`$. For the resulting values $`f_j`$ put $`w_j=f_j-f_{j+4}`$. Reducing (2) and all its translates gives
```math
u w_j+v(w_{j+1}+w_{j-1})=0
                                      \quad(j\bmod8).              \tag{7}
```
The initial rotation $`\sigma^m`$ is absorbed by translating.

We force two labelings of exactly the same leaves. In the nonbacktracking graph of [`dyadic-uniform.md`](dyadic-uniform.md) §2, prescribe either of the two initial paths of length two given by the CM slopes $`s=0,2\bmod4`$. These paths are prescribed on the actual torsion before passing to graph classes. Prescribe also a common final path of length three into the depth $`n`$ parent. Starting at the second initial edge, one must reach the first edge of this final path in $`n-4=a-7`$ transitions. The edge mixing estimate there gives both connections by (5). On each connection, identify the representative at the beginning of the final path with the prescribed one by an isomorphism carrying the chosen kernel to the prescribed kernel. We can therefore take exactly the same last three isogenies, with the same level data.

Here are details ensuring that this prescription controls the labeling. Fix bases of the Tate modules at the root and the common parent. For the two composite isogenies, let $`Q_i`$ be their matrices in these bases, and let $`(1,s_i)\bmod 2^n`$ denote their cyclic kernels. The determinants of $`Q_i`$ are identical by the Weil pairing, since both degrees are $`2^n`$ and the bases are fixed. Choose any lifts of $`s_i`$. The two parent frames have matrices
```math
F_i=Q_i\begin{pmatrix}1&-s_i\\s_i&1\end{pmatrix}
                         \begin{pmatrix}2^{-n}&0\\0&1\end{pmatrix}.
```
Indeed the columns are the images of $`(1,s_i)/2^n`$ and $`(-s_i,1)`$ in the quotient lattice. They are integral and form a basis. The second column generates the image of $`Q_i\bmod8`$, since $`n\ge3`$. That image is the same in both cases. It is included in the image of the common suffix matrix and both images have order eight, by cyclicity of the full kernel and of the suffix kernel. Therefore $`F_2^{-1}F_1`$ is lower triangular modulo eight, with determinant
```math
(1+s_1^2)/(1+s_2^2)\equiv5\bmod8 .
```
Its action in (6) changes the label by $`j\mapsto5j+j_0`$, since the square of every odd unit is one modulo eight. In particular this computation survives any intermediate choices of representatives.

In the second labeling the equation on the same $`w_j`$ is $`uw_j+v(w_{j+5}+w_{j-5})=0`$. As $`w_{j+4}=-w_j`$, addition to (7) gives $`2u w_j=0`$, hence $`w_j=0`$. This holds on every sibling pair in the supersingular graph. Indeed trace the pair back another two edges without backtracking to specify the depth $`n`$ parent, and choose the common suffix into it avoiding the next edge. The selected leaves then occur in both labelings. Equality on all siblings forces $`f`$ constant by connectedness and nonbipartiteness, as in [`dyadic-uniform.md`](dyadic-uniform.md). This proves the claim.

## 3. Counting configurations and collisions

At a prime in (5), the reduction of each translate of $`\ell P`$ depends only on an ordered linear combination of leaves (6). After choosing the origin and absorbing rotations, the coefficients in order are
```math
(u,v,0,-v,-u,-v,0,v).
```
There are at most 96 patterns on any fixed parent. Indeed $`{\rm PGL}_2(\mathbb Z/8)`$ has order 384. A subgroup of order four of the stabilizer is given by the changes of slope $`z\mapsto-z`$, $`z\mapsto5z/(1+4z)`$, and their products. The second transformation fixes every slope $`z\in\mathbb Z/8`$ since $`4z(z-1)=0\bmod8`$, and the two are commuting involutions distinct in the projective group. Multiplication by the odd $`b`$ in (6) simply transports the pattern. Changing $`j`$ by four negates the coefficients. Combining this change with Fricke as in [`dyadic-uniform.md`](dyadic-uniform.md) §3 gives at most
```math
48(|\mathcal S_r|+66)\le48(32.5(r-1)+1+66)\le1600 r
```
possible values. By §2, odd multiplication by $`\ell`$ is injective in the residue point group, so this bound holds for the reductions of $`P`$ as well.

The collision argument of [`dyadic-uniform.md`](dyadic-uniform.md) §3 now applies with $`100`$ replaced by $`1600`$. The point $`P`$ is a nonzero anti-invariant point, and conjugation under a change of place preserves its orbit up to reindexing. For $`a\ge100`$ we have $`\log Z\ge0.336a-15`$. Using the inert-prime estimate proved there and $`3Z/D<0.001`$, we obtain
```math
\begin{split}
 H(P)&\ge (1-1/D)\log2+\frac{\tfrac12\log Z-6}{1600}-0.001\\
     &>0.68+0.000105a .                                           \tag{8}
 \end{split}
```

## 4. A sharper slope for the height of $`R`$

Write $`H_b=H(Y_b)`$ and $`A=2\deg\phi`$, so $`1\le A\le96`$. Put $`B=390`$, $`\lambda=6(\log2)A/B<1.026`$. We show
```math
|H_b-\lambda b|\le0.013 b+680
                                                \qquad(b\ge32).   \tag{9}
```
First, a lower companion to (12) of [`dyadic-uniform.md`](dyadic-uniform.md) is
```math
6b\log2-10\le h(J_b^{\rm cm})\le6b\log2+45 .
```
Indeed the recurrence in that proof gives $`\bar b_b=b(i)+6b\log2-6(1-2^{-b})\log2`$, with $`b(i)>6\log2`$, using $`b(z)`$ for the modular function defined there. In the fundamental domain, $`b(z)\le\log^+|j(z)|+10`$. For $`y\le1.2`$ use the product bound for $`\Delta`$ directly and $`y\ge\sqrt3/2`$. For $`y\ge1.2`$, the $`E_4`$ series bound there gives $`|E_4-1|<1/2`$, which suffices by $`j=E_4^3/\Delta`$.

Use the auxiliary-polynomial inequality (11) of [`dyadic-uniform.md`](dyadic-uniform.md) with the actual degree $`A`$ and exponents $`M=10^6,\ u=\lceil M(A/B+0.003)\rceil`$. As in that inequality the parameter $`M`$ is the large separating power, named $`b`$ there. We obtain
```math
h(x(Y_b))\le (A/B+0.0031)h(J_b^{\rm cm})+663 .
```
For $`A/B>0.003`$ apply the argument with the variables interchanged and $`v=\lceil M/(A/B-0.003)\rceil`$ in place of $`u`$. The separation condition is now
```math
v A+B(A-1)<2^{31}.
```
It uses the $`2^{b-1}`$ distinct pairs, whose first coordinates are distinct even if their second coordinates coincide. Rearranging gives
```math
h(x(Y_b))\ge (A/B-0.0031)h(J_b^{\rm cm})-648.
```
For smaller $`A/B`$ this is automatic. The script verifies both dimension and height estimates for every integer $`1\le A\le96`$, using $`\log((u+1)B),\log((v+1)A)<25`$ in the respective directions. As $`|H_b-h(x(Y_b))|<1`$, these bounds prove (9).

Now write $`C_b=B_{\rm abs}(Y_b,Y_{b-1})`$. The norm relation and orthogonality of the involution give
```math
C_b=-H_{b-1}-C_{b-1}/2,\qquad
     H(R)=4H_a-4H_{a-1}+3H_{a-2}+2C_{a-2} .
```
For the second identity use $`H(Y_a-\epsilon Y_a)+H(Y_a+\epsilon Y_a)=4H_a`$ and $`Y_a+\epsilon Y_a=-2Y_{a-1}-Y_{a-2}`$. The pair of linear functions
```math
H_b^*=\lambda b,\qquad
                  C_b^*=-2\lambda b/3+4\lambda/9
```
satisfies the first recursion exactly. For $`a\ge100`$, iterate the first recursion 30 times from $`C_{a-2}`$ towards lower indices. In this range the initial error at $`a-32`$ is at most $`5a+1100`$ by Cauchy–Schwarz and (9). Therefore
```math
|C_{a-2}-C_{a-2}^*|
       \le2(0.013a+680)+2^{-30}(5a+1100).
```
The resulting upper bound is
```math
H(R)\le\lambda(5a/3+14/9)+15(0.013a+680)+2^{-30}(10a+2200)
                       <1.91a+10300.                              \tag{10}
```

## 5. Closing the large-prime range

For $`a\ge100`$, equations (3), (8), (10) imply $`\ell<26000`$, since $`26000\cdot0.000105>1.415\cdot1.91`$ and $`26000\cdot0.68>1.415\cdot10300`$. The same cutoff holds for $`a<100`$ by (4) and the earlier bounds (7), (14) of [`dyadic-uniform.md`](dyadic-uniform.md).

For each prime $`\ell\equiv7,9\bmod16`$ in $`[53,26000)`$ the program gives a prime $`r\equiv3\bmod4,\ r\ge43,\ r\ne\ell`$, and $`X\bmod r`$ such that the point with
```math
x=X,\qquad 2y+1=\sqrt{4X^3+4X^2-8X+1}
```
has order $`\ell`$ over $`\mathbb F_{r^2}`$. The data are consecutive pairs $`r,X`$ indexed by increasing $`\ell`$. They were found by trying inert primes and testing divisors of the two point counts $`r+1\pm a_r`$. Verification needs no point-counting assumptions. The script uses trial division for primality and the affine chord and tangent formulas for multiplication, writing $`2y+1`$ as a scalar times the chosen square root, checked nonzero at the input. Nonzero points killed by the prime $`\ell`$ have exact order $`\ell`$. Either square root works.

The table contains 711 pairs, with $`r\le1957147`$. For each entry set
```math
t_\ell=\min\{a\ge10: 2^{a-7}\ge(600 a r)^2\}.
```
This is at most 80, and once true the inequality persists. By (5) any remaining candidate has $`a<t_\ell`$. At $`a<80`$, apply also (4), using (7), (14) of [`dyadic-uniform.md`](dyadic-uniform.md). The final list rule is
```math
53\le\ell<26000,\quad\ell\equiv7,9\bmod16,\quad
  a<t_\ell,\qquad
  \ell<\begin{cases}
           4\cdot8600/9&6\le a\le18,\\
           700&19\le a\le27,\\
           4.53a+460&28\le a<80 .
       \end{cases}
```
The script checks the counts in the opening table and that this list is empty for $`66\le a<80`$. This proves (1). It leaves the smaller levels specified above, the other residue classes of moving primes and the absolute rational leading coefficient open.
