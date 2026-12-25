# An exact relative leading term with both orders two and four

Proof and computation pending review. For
```math
E:\ y^2=x(x-10)(x-17),\qquad
  D=86367369=3\cdot11\cdot19\cdot23\cdot53\cdot113,\qquad
  K=\mathbb Q(\sqrt D),
```
I get
```math
\begin{gathered}
  \operatorname{rank} E(K)=\operatorname{ord}_{s=1}L(E/K,s)=2,\qquad
  \mathrm{Ш}(E/K)[2^\infty]\simeq(\mathbb Z/2)^4\oplus(\mathbb Z/4)^2,\\
     \frac{\sqrt D L(E_D,1)}{\Omega_E}=16384,\qquad
                   B_K=256 B_{\mathbb Q}.                         \tag{1}
 \end{gathered}
```
Use $`B_F`$ of [`cassels-full-analytic.md`](cassels-full-analytic.md), with the full period, field discriminant, and summed logarithmic $`x`$-height. In particular the analytic and arithmetic factors of 256 are obtained separately. The inputs are the arithmetic and period arguments in [`cassels-full-pair.md`](cassels-full-pair.md) and [`cassels-period-proof.md`](cassels-period-proof.md). Strong BSD in rank two is still open here.

## 1. Descent

The integer $`D`$ is locally square at $`2,5,7,17,\infty`$. At the new prime factors the local two-Selmer image on $`E_D`$ is spanned by $`(170,-10D),(10D,-70)`$ in $`(x,x-10D)`$ coordinates. Use the same binary computation as §5 of [`cassels-full-two.md`](cassels-full-two.md). The Selmer spaces on $`E,E_D`$ have dimension four and trivial intersection. On $`E_D`$ the following triples together with rational torsion span the space:
```math
\alpha=(1122,826482,25758689),\qquad
 \beta=(110770,12190,4807).
```
The third entry is the squarefree part of the product of the first two. All entries are positive, so the archimedean Hilbert bits vanish.

For a triple $`b`$ use the conics
```math
(e_j-e_k)t^2+b_j z_j^2-b_k z_k^2=0,\qquad
                   (e_1,e_2,e_3)=(0,10D,17D)
```
with cyclic $`i,j,k`$. The following are tangent points listed in the order $`(t,z_j,z_k)`$ for each row.

| First class | $`i=1`$ | $`i=2`$ | $`i=3`$ |
|---|---|---|---|
| $`\alpha`$ | $`(-19,572,-45)`$ | $`(-107,417,-137747)`$ | $`(1843,-4270157,145618)`$ |
| $`\beta`$ | $`(-177,-85481,120787)`$ | $`(-31,9169,4048)`$ | $`(61,-7682,-16511)`$ |

Use primitive polar forms with signs as in the conic equations. The sum of the three local Hilbert bits is odd at 53 alone for the pairing in the order $`\alpha,\beta`$. In the reverse order the odd places are 2, 5 and 11. Both give global bit one. This uses Cassels's explicit two-descent formula.

The program [`cassels-period-field.py`](../checks/cassels-period-field.py) finds the tangent points by diagonal scaling and short-vector search in three variables. Each point is verified by exact substitution, so the search needs no completeness claim. For each relevant finite place it tries points over the original rational generators and their sums at the fixed places, and over the torsion at the new primes. When the original abscissa is $`x`$ the common twisted abscissa is $`Dx`$. At infinity on the curve take projective $`t=0`$ with common value one. The script removes even valuations before lifting local unit roots; scaling the full vector clears any denominators. It checks all three conic equations and the consistency of the local bit over all choices used, discarding tangent evaluations too close to zero to determine the symbol. The good-prime vanishing is as in the full-pair note.

The nonzero bit proves rank zero and two-primary Sha of order four killed by two on $`E_D`$. The quadratic count with zero intersection has norm exponent $`12`$ and torsion correction $`-4`$. In particular the normalized log count at $`2^{a+1}`$ over $`K`$ is
```math
8+2a+2\min(a,1)\qquad (a\ge0).
```
Here $`2a`$ comes from the original rank two and the last term from twist Sha. Subtracting $`2(a+1)`$ leaves the log counts of Sha at each level. They are 6 at two and 8 at all higher levels, giving the first line of (1).

## 2. An integer evaluation

The certified rounding table from [`cassels-full-analytic.cc`](../checks/cassels-full-analytic.cc) is [`cassels-period-table.txt`](../checks/cassels-period-table.txt). Its columns are the normalized bottom-row classes $`c,d`$ and the rounded oriented value $`b`$ of §1 of [`cassels-period-proof.md`](cassels-period-proof.md), **after** division by 256. The table bound alone does not make the entries exact. Sections 2–4 of that note prove that sums of the rounded values along paths from 0 to an equivalent cusp give the real integrals in units of $`\Omega_E/2`$ exactly.

In [`cassels-period-path.cc`](../checks/cassels-period-path.cc) the table is indexed by $`Q=N/(c,N)`$ and $`d/c\bmod Q`$ on the given bottom row. The canonical $`c`$ in the file is 1 modulo $`Q`$ and 0 at the remaining prime factors, while $`d`$ is 1 at those remaining primes. This accounts for all rows. The program checks completeness and reflection for each width. It uses the odd-denominator paths and the character pairing from (2)–(3) of the full-analytic note. Doubling for the opposite numerator cancels division by two for the full period. The following are integer outputs.

| Twist | Units | Edges on the half list | $`\sqrt D L(E_D,1)/\Omega_E`$ |
|---:|---:|---:|---:|
| 29 | 28 | 59 | 0 |
| 41 | 40 | 98 | 0 |
| 53 | 52 | 141 | 0 |
| 101 | 100 | 347 | 16 |
| 4822161 | 3124224 | 90119762 | 1024 |
| 86367369 | 46126080 | 1838722418 | 16384 |

The first five agree with independent ball computations. The last uses the integer table. All partial denominator magnitudes are at most $`D`$ and the signed recurrence product at most $`2D`$, in range for the indicated controls. The accumulator uses 64-bit signed integers. Even the bound of six per edge and $`D`$ edges per path suffices on the whole allowed range $`D\le10^8`$.

The same scalar comparison as in §5 of the full-analytic note applies to the last twist. The rational point quotient is trivial by the zero intersection, and the twist has rank zero. All original bad primes split. Thus the normalized term is multiplied by $`16384/64=256`$. The resulting exact relation in (1) and the rational interval imply $`|B_K-256|<2.56\cdot10^{-47}`$. No exact value of $`B_{\mathbb Q}`$ follows.

For comparison, on the rational twist itself $`P_{E_D}=16\cdot4^6`$ by the ramified good-prime calculation, and its rational torsion has order four. Thus the exact normalized rank-zero coefficient is four. If the full rational rank-zero leading term formula is added, this gives trivial odd Sha on that twist. The group calculation in §1 only concerns two-primary Sha.

## 3. Reproduction

The Python search tries squarefree products of six good primes in increasing order below $`10^8`$, requiring the indicated splitting conditions, dimension four on the twist and zero intersection. It stops at the first computed bit one. The code checks each pairing in both orders. An exact central zero was found for each of the first six eligible parameters $`18184881,19548321,23126961,24396801,26376009,26401089`$. Their pairing bits were all zero. This small observation is no criterion for vanishing.

Use Python 3, GCC 16.2.1 and FLINT 3.6.0. To reproduce the table in a fresh directory, compare it to the retained file and run the integer calculation, use Bash.

```bash
python3 -B cassels-period-field.py
build=$(mktemp -d "${TMPDIR:-/tmp}/full-period.XXXXXXXX")
g++ -O3 -Wall -Wextra -std=c++20 cassels-full-analytic.cc -o "$build/balls" -lflint -lgmp -lmpfr
"$build/balls" --table "$build/edges.txt"
cmp "$build/edges.txt" cassels-period-table.txt
g++ -O3 -Wall -Wextra -std=c++20 cassels-period-path.cc -o "$build/paths"
"$build/paths" 4822161 86367369
rm -- "$build/paths" "$build/balls" "$build/edges.txt"
rmdir -- "$build"
```
