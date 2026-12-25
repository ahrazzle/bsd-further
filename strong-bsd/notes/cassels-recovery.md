# Recovering a higher pairing by interpolation on nontrivial twists

Conditional reduction. I use the proposed construction of [`cassels-matrix.md`](cassels-matrix.md), including its assumptions on the mod-two representation and multiplicative reduction. The interpolation in §3 is purely finite algebra. The arithmetic conclusions also require the analytic inputs in §2. No effective size bound for the twists or proof of the leading coefficient formula in high rank is asserted.

## 1. What must be fixed beforehand

Fix $`k\ge1`$. Use the notation of the matrix note and take $`J=k+2`$. For $`i\le k`$ put $`t_i=\dim V_i(A)`$, $`U=V_k(A)`$, $`t=t_k`$ and
```math
a=\sum_{i=1}^k t_i .
```
Only $`t\ge2`$ is of interest, since in smaller dimension $`B_k=0`$. Choose a basis of $`V`$ beginning with a basis of $`U`$. By §§1,4,7 of the matrix note one can make a family on $`n`$ directions such that $`V_i(A_w)=V_i(A)`$ for every $`i\le k`$ and
```math
B(w)=B_{k,A_w}|_U
```
is an alternating matrix of degree $`\le k`$ whose homogeneous part of degree $`k`$ can be freely specified. Here $`w\in\mathbb F_2^n`$ and coefficients are in the unique multilinear representation on that cube. The constant term $`B(0)=B_{k,A}`$ is the unknown.

In choosing this family, the congruence of the individual matrices is needed only modulo $`2^k`$, not at the exponent $`2^{k+1}`$ of the next Selmer group. All top tests use only the precision-one group rings and cocycles of §6 of the matrix note. The auxiliary primes still use division fields at precision $`J`$. Thus this is a reduction with nontrivial arithmetic data, even before reading any central values. If $`V_k=V`$, one may alternatively use the family of [`cassels-induction.md`](cassels-induction.md) §§3–7, which has no multiplicative prime assumption.

## 2. Sample functions

Use as hypotheses that analytic rank zero or one implies the same algebraic rank and finite Sha, and the two-primary rank and leading coefficient results at Selmer corank at most one specified in [`cassels-signs.md`](cassels-signs.md) §5. These inputs have not been independently checked here. In particular no two-primary leading coefficient formula on a rank at least two curve is assumed. Write $`P_w=\prod_p c_p(A_w)`$ and use the full real period $`\Omega_w`$. The torsion orders are odd.

When $`t`$ is even define
```math
F(w)=\frac{L(A_w,1)}{2^a P_w\Omega_w}\bmod2
                         =\operatorname{Pf}(B(w)).                 \tag{1}
```
Indeed $`\ker B(w)=V_{k+1}(A_w)`$. A zero kernel gives Selmer corank zero and $`v_2(\#\mathrm{Ш})=a`$ by the layer count. The assumed formula makes the fraction a unit. Conversely a nonzero central value gives rank zero and finite Sha. Then the valuation before division by $`2^a`$ is $`\sum_{i\ge1}\dim V_i(A_w)`$, at least $`a`$ and equal to $`a`$ exactly at zero kernel. Zero central values contribute zero. For $`w\ne0`$, with $`D=\prod_i d_i^{w_i}`$, the numerator divided by $`\Omega_w`$ is the rational modular-symbol sum $`\sum_{u\bmod D}\chi_D(u)S_A(u/D)`$ as in [`cassels-higher.md`](cassels-higher.md) §3.

When $`t`$ is odd define a vector $`F(w)`$ as follows. Use zero if $`L'(A_w,1)=0`$. Otherwise choose a generator of the free rational group, let $`c_w\in U`$ be its nonzero mod-two Kummer vector, and use its full canonical height $`R_w`$ in
```math
F(w)=\left(\frac{L'(A_w,1)}
                      {2^{a-k}P_w\Omega_w R_w}\bmod 2\right)c_w .
                                                                    \tag{2}
```
There is no sign ambiguity in $`c_w`$. In these definitions even the zero twist vertex is meaningful under the hypotheses, but none of its analytic data will be used.

To justify (2), the layer dimensions all have the same parity by alternation. Odd $`t`$ excludes analytic rank zero by the assumed rank-zero consequence and the even multiplicities of the finite Sha pairing. A nonzero derivative therefore gives rank one and finite Sha. Its two-primary valuation after removal of the local factors and regulator, before the power of two in (2), is $`\sum_{i\ge1}(\dim V_i(A_w)-1)`$. This is at least $`a-k`$, with equality precisely if $`\dim V_{k+1}=1`$. Conversely dimension one there gives Selmer corank at most one. The input and parity then give rank one and finite Sha, and the Kummer line is the whole radical of $`B(w)`$.

For odd $`t`$, the vector of principal Pfaffians obtained by deleting one row and column lies in the radical by the Pfaffian expansion with a duplicate row and column. It vanishes in rank below $`t-1`$. In rank $`t-1`$, deleting a coordinate nonzero on the radical gives a complement on which the form is nonsingular. Over $`\mathbb F_2`$ the vector is thus the unique nonzero radical vector. This proves
```math
F_i(w)=\operatorname{Pf}(B(w)_{\widehat i}).
                                                                    \tag{3}
```
The odd case uses rational points and derivatives. It gives no reduction of those data to central values alone.

## 3. Interpolating a whole matrix

The following argument applies to any alternating polynomial matrix as in §1 and uses only (1) or (3) as a Boolean observation. Write $`h=\lfloor t/2\rfloor`$. Give each unordered pair $`e`$ of indices $`k`$ disjoint blocks of $`k`$ variables apiece, with every block disjoint from every other block in the construction. Prescribe the top homogeneous part of its entry to be
```math
H_e=\sum_{b=1}^k w_{T_{e,b}},
                      \qquad |T_{e,b}|=k.                        \tag{4}
```
All lower-degree terms are arbitrary. An extra unused direction at the top is allowed. Choose $`n>kh`$, for instance $`n=1+k^2\binom t2`$.

Each component of $`F`$ has degree at most $`kh`$ by the matching expansion. Its value at zero is the sum of the values at all other vertices in **any** coordinate face of dimension $`kh+1`$ through zero, by a vanishing mixed difference. Knowing $`F`$ at nonzero vertices of weights at most $`kh+1`$ thus gives all its coefficients by ordinary Boolean inversion. In fact only one face is needed at weight $`kh+1`$.

Start with $`H`$ as the known part of $`B`$. Descend through $`d=k-1,\ldots,0`$. Suppose $`B^{>d}`$ is already known. For an entry $`e=\{i,j\}`$ and a set $`S`$ of $`d`$ variables, take a Pfaffian component retaining $`i,j`$, deleting any other index in the odd case. In its index set choose a perfect matching of the complement of $`i,j`$. From (4) choose one block for each edge in this matching avoiding $`S`$. This is possible since $`|S|<k`$ and the $`k`$ blocks for any edge are disjoint. Write $`W`$ for the union of these $`h-1`$ blocks with $`S`$.

**Recovery rule.** The coefficient of $`w_S`$ in $`B_e`$ equals the coefficient of $`w_W`$ in
```math
F_{\rm component}-
                  \operatorname{Pf}((B^{>d})_{\rm component}).     \tag{5}
```
Indeed after subtraction a surviving term has at least one factor of degree at most $`d`$. To attain the degree $`k(h-1)+d=|W|`$ it must have exactly one such factor, of degree $`d`$, and all remaining factors of degree $`k`$. No repeated variable can occur, since Boolean reduction would lower the degree. The only whole blocks contained in $`W`$ are precisely the chosen ones. The disjointness in (4) and $`|S|<k`$ exclude any others. These blocks force all the higher edges in the matching, leaving exactly $`e`$ and $`S`$. This also works with the empty matching for $`h=1`$.

This recursively determines every entry of $`B`$, including $`B(0)`$. The lower terms need no independence or field description. In odd dimension it suffices to observe the three components obtained by deleting three fixed distinct indices, since each pair remains in at least one. In dimensions two and three the direct observations are already the entries up to indexing, so (4) can be omitted there and a face of dimension $`k+1`$ suffices for the constant.

## 4. What this recovers on the original curve

With the stated inputs the procedure gives $`B_{k,A}`$ and its radical $`V_{k+1}(A)`$ in the original coordinates. At the next step the larger precision data of §1 are still required. If the rank $`r`$ is given and Sha is finite, one can stop as soon as $`\dim V_{k+1}=r`$. Then
```math
v_2(\#\mathrm{Ш}(A))=\sum_{i=1}^k i\,\operatorname{rank} B_{i,A}.
```
Finiteness ensures this happens eventually. Without that assumption a persistent divisible part cannot be identified with rational points by this argument alone. The finite tests concern one prime of the arithmetic side. Even in the even case, the interpolation uses residues and cannot identify the real normalization of the [analytic limit](twists.md).

## 5. Finite checks

The C++20 program [`cassels-higher-check.cc`](../checks/cassels-higher-check.cc) was compiled with GCC 16.2.1 and flags `-O2 -Wall -Wextra -pedantic -fsanitize=undefined`. For 96 alternating four-dimensional matrices it enumerated all vectors modulo 16, making 50,598 lift-pair comparisons and checking the radical against the next kernel image. It checked 2,048 selection parities for the block construction of [`cassels-induction.md`](cassels-induction.md) §6 and recovered 40,366 coefficients using rank observations on nonempty vertices, with random lower terms. Dimensions ranged from two through seven and degrees from one through three, omitting combinations where the number of variables reached 64. All passed. These are finite examples only.
