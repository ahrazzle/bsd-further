# Simultaneous vanishing from earlier CM parents

For the odd index $`J_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md) we improve the split bound of [`dyadic-osculation.md`](dyadic-osculation.md) to
```math
\boxed{\quad a\ge37,\quad \ell\equiv17\bmod32
                      \quad\Longrightarrow\quad\ell\nmid J_a \quad} \tag{1}
```
for primes $`\ell`$. The new levels are $`37,38,39`$. We use [`dyadic-ordinary.md`](dyadic-ordinary.md) and the two-frequency argument of [`dyadic-osculation.md`](dyadic-osculation.md). By passing to a parent one or two steps earlier we can use four or eight functions at once.

## 1. Simultaneous zeros

Suppose $`\ell\mid J_a`$ with $`\ell\equiv17\bmod32`$. Write
```math
q=2^j,\qquad b=16q,\qquad n=a-4-j ,
            \qquad j\ge1,\quad n\ge 4+j .
```
Here $`q`$ is a positive integer, independent of the Tate expansion parameter. Use the curve $`\mathcal C_b`$ of full frames at $`b`$ and cyclic level $`389`$ from [`dyadic-ordinary.md`](dyadic-ordinary.md) §3. Each depth-$`n`$ CM pair gives a parent frame in which the $`b`$ leaves are quotients by the lines $`A+iB`$ for $`i\bmod b`$, in orbit order for $`\sigma^{D/b}`$ up to a fixed odd multiplier. This is the calculation of [`dyadic-marked.md`](dyadic-marked.md) §3, using $`4+j`$ in place of $`e`$. The labels in a fixed class $`s\bmod q`$ run through the translates by $`\sigma^{D/16}`$, up to the same odd multiplier on the parameter $`x`$ in $`i=s+qx`$.

Write $`f_i=p_i^*F_\ell`$ for the leaf functions of [`dyadic-ordinary.md`](dyadic-ordinary.md). By the two vanishing frequencies there, with the fixed multiplier absorbed, some primitive sixteenth root $`\xi`$ gives
```math
\sum_{x\bmod16}\xi^{\pm x} f_{s+qx}=0
                          \qquad (s\bmod q)                        \tag{2}
```
at all these CM frames. Consequently each of the following $`2q`$ functions vanishes there,
```math
F_\lambda=\sum_{i\bmod b}\lambda^i f_i,
                    \qquad \lambda^q\in\{\xi,\xi^{-1}\}.
```
They have poles only along the supersingular divisor and have the local form $`\alpha_\lambda z^{-\ell}+G_\lambda`$ there, with at most a simple pole for $`G_\lambda`$, by [`dyadic-osculation.md`](dyadic-osculation.md) §1.

For each such CM pair at least $`b^4/256`$ distinct frames, over all components, give simultaneous zeros. Indeed consider projective reindexings
```math
g(i)=v+\frac{Ui}{1+wi},\qquad
       v\bmod b,\qquad U\equiv\pm1\bmod16,\quad w\equiv0\bmod8.
```
The denominator is odd and $`U`$ is a unit, so these are chart permutations preserving congruences. For each $`s\bmod q`$,
```math
\frac{g(s+qx)-g(s)}{q}
          =\frac{Ux}{(1+ws)(1+ws+wqx)}
          \equiv Ux\bmod16.
```
This uses $`2\mid q`$, so (2) persists by translation and possible reversal. These are $`b(b/8)^2`$ distinct projective matrices, with first denominator coefficient normalized to one. Each has $`b/4`$ scalar lifts modulo the simultaneous two signs. Even if two matrices act identically on the chart, the frames are distinct since the reduced endomorphism ring has only the two units. By the distinctness of CM reductions and the Fricke argument of [`dyadic-ordinary.md`](dyadic-ordinary.md) §§2,4 we get $`2^{n-1}`$ pairs of each level orientation, all disjoint. Thus the number of distinct ordinary common zeros is at least
```math
2^n b^4/256.                          \tag{3}
```

## 2. Cusp criterion

Use a downward-closed set of monomials of total degree at most $`d`$ in the $`2q`$ variables, with $`t<\ell`$ nonconstant members. The argument of [`dyadic-osculation.md`](dyadic-osculation.md) §2 applies in any number of variables. Translation by the vector $`(\alpha_\lambda z^{-\ell})_\lambda`$ is unit triangular on the chosen monomials and has zero derivative. Thus the same Wronskian order bounds hold, at least $`t`$ at each common zero and at least $`-d\ell-dt`$ along the supersingular divisor. If the Wronskian is nonzero on each component, (3) gives
```math
\boxed{\quad
            2^{a-4}t\le1560q\big((\ell-1)d(\ell+t)+t(t-1)\big).
                  \quad}                                         \tag{4}
```
Indeed the component degree is $`\mu=390\cdot3b^3/8`$, with $`(b/2)\mu/(12 b^4/256)=1560`$. We may choose the monomials separately on each component with the same $`d,t`$.

On each component the Tate cusp calculation of [`dyadic-ordinary.md`](dyadic-ordinary.md) §3 gives the $`2q`$ expansions in some order, up to a nonzero common scalar $`b`$,
```math
\sum_{k\ge0,\ \ell\nmid bk+r}
                    \frac{a_{bk+r}}{bk+r} z^{bk+r},
          \qquad 0<r<b,\qquad r\equiv\pm u\bmod16,                 \tag{5}
```
where $`u=1`$ or $`3`$. In detail the exponents indexing the roots $`\lambda`$ in a fixed primitive $`b`$-th root are all lifts of a pair of opposite primitive classes modulo sixteen. The cusp scales this pair by a fixed odd unit times an arbitrary square. Up to negation the result can be placed in class $`1`$ or $`3`$ modulo sixteen, since the odd squares modulo sixteen are $`1,9`$. All lifts to modulus $`b`$ remain present. The parameter $`z`$ is the $`b`$-th root of the original Tate parameter and is a cusp uniformizer. If the nonconstant monomials on (5) are independent modulo $`z^{bL}`$ with $`bL<\ell`$, elimination gives distinct leading orders modulo $`\ell`$ and hence the required Wronskian is nonzero, as in [`dyadic-osculation.md`](dyadic-osculation.md) §3.

## 3. Verification

For the three new levels, use first the bound
```math
241\le \ell<
                   \big((2379/1640)(1.965a+53)\big)^2
```
and the degree-sixteen test with $`t=142`$ from [`dyadic-osculation.md`](dyadic-osculation.md). There remain $`171`$ different primes. For each take the smallest of these levels where the prime remains, so a contradiction to (4) also applies at all larger levels. The scripts below take $`b=32`$ or $`64`$ and use all nonconstant monomials of degree less than $`d`$, then as many of degree $`d`$ as possible subject to a cap $`h`$ in each residue class of the leading power predicted by (5) modulo $`b`$. The constant monomial is understood in the downward closure and is omitted from the rank calculation.

The Python program counts the monomials by total degree and residue by adding one variable at a time, allowing any power by increasing degree order. The counts for $`u=3`$ are a permutation of those for $`u=1`$ by multiplication by three. It checks that the lower degrees fit below the cap, computes the resulting dimension $`t`$, and chooses $`L`$ sixteen larger than the largest capped class size. Only choices with $`bL<\ell`$ and violating (4) are used. The number of variables, degree and cap are chosen to reduce the cost of the rank computation.

The C++ helper generates monomials in nondecreasing variable order, reserving space in each class for all lower degrees. It multiplies the series after extracting the indicated power $`z^r`$, truncating the remaining series in $`z^b`$ at $`L`$ terms. For a product of extracted power $`z^w`$, the residue block is $`w\bmod b`$ with shift $`\lfloor w/b\rfloor`$. Pivot elimination over $`\mathbb F_\ell`$ checks both lists in (5). Each sum before modular reduction in a multiplication or elimination entry involves at most $`257`$ terms bounded in absolute value by $`40000^2`$, within signed 64-bit range.

With [`dyadic-uniform.py`](../checks/dyadic-uniform.py) and [`dyadic-osculation.py`](../checks/dyadic-osculation.py) alongside, run with assertions enabled and Python 3.10 or later.

```bash
g++ -std=c++17 -O3 -Wall -Wextra dyadic-frames.cc -o dyadic-frames
python3 -B dyadic-frames.py ./dyadic-frames
```

The maximum cutoff $`bL`$ is $`16384`$. With $`b=32`$, degrees $`8`$ through $`14`$ and cap $`240`$, the respective counts are $`33,10,13,19,8,10,12`$. With $`b=64`$, the choices $`(d,h)=(6,130),(7,148),(7,170),(7,220),(8,240)`$ give $`19,33,3,6,5`$. All ranks pass, establishing (1) together with [`dyadic-osculation.md`](dyadic-osculation.md).

The companion calculation is in [`dyadic-frames.cc`](../checks/dyadic-frames.cc).

The companion calculation is in [`dyadic-frames.py`](../checks/dyadic-frames.py).
