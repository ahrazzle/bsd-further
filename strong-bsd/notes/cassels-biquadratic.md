# Recovering the normalized count from one curve over four fields

Proof attempt. For any elliptic curve $`A/\mathbb Q`$ the expression below uses the three quadratic subfields of a biquadratic extension and the extension itself. At any level it is at most the square of the ground-field count. For a suitable fixed field equality holds simultaneously at all levels of sufficiently high two-adic valuation. Taking a finite maximum avoids identifying that field in advance. The application in §5 uses the unverified analytic inputs of [`cassels-field-test.md`](cassels-field-test.md).

## 1. The fields and the quotient

Use $`S_h(A/F)=\#\operatorname{Sel}_h(A/F)/\#A(F)[h]`$ and $`K_i=\mathbb Q(\sqrt i)`$. Put $`H=24N_A`$, $`\sigma`$ the root number of $`A`$, $`M=A[2]`$, and $`t=\dim M(\mathbb Q)`$. Fix a good prime $`c\equiv1\bmod H`$. Fix a positive squarefree $`D>1`$ prime to $`c`$ passing (1) of [`cassels-rank-test.md`](cassels-rank-test.md) for $`A`$. Require $`D`$ to have at least two prime factors. These choices are possible as in that note by avoiding $`c`$ in the construction.

Take squarefree $`n>0,\ n\equiv\sigma\bmod H,\ cD\mid n`$. Write
```math
b=\sigma n,\qquad a=b/c,\qquad L=K_c K_b=K_c K_a .
```
In particular $`a,b,c`$ all represent nontrivial square classes, $`a`$ and $`c`$ have disjoint prime support, and $`a,b,c\equiv1\bmod H`$. Both pairs $`A,A_b`$ and $`A,A_a`$ have zero intersection of two-Selmer groups in their common mod-two cohomology by the test on $`D`$. The signs at infinity do not affect this assertion. Write
```math
R_h(n)=\frac{S_{2h}(A/K_a)S_{2h}(A/K_b)S_{2h}(A/K_c)}
                         {S_{4h}(A/L)} .
```
For a curve $`E/F`$ and quadratic $`K/F`$ use
$`E_i(E,K/F)=|U_i|\,|C_i|`$ for the factor in (1) of [`cassels-tower.md`](cassels-tower.md), using the twist relative to this extension. Its value is at least one, with equality just when $`U_i=0`$. To avoid confusion with a twist index, abbreviate
```math
E_i^{\rm bot}=E_i(A_b,K_c/\mathbb Q),\qquad
          E_i^{\rm top}=E_i(A,L/K_c).
```
The claim for $`j=1+v_2(h)`$ is
```math
\boxed{\displaystyle
          R_h(n)=\frac{S_h(A/\mathbb Q)^2}
                          {E_j^{\rm bot}E_{j+1}^{\rm top}}
                \ \le\ S_h(A/\mathbb Q)^2.}                       \tag{1}
```
In particular the quotient is allowed to be fractional. Its square root is rational since an alternating form has even rank.

## 2. The cancellation of the local factors

Write $`\Delta(E,K/F)`$ for the sum of local binary norm dimensions. The equality needed is
```math
\Delta(A,K_a/\mathbb Q)+\Delta(A,K_b/\mathbb Q)
    =\Delta(A_b,K_c/\mathbb Q)+\Delta(A,L/K_c).                     \tag{2}
```
At infinity $`K_c`$ splits, so the two equal contributions from $`a,b`$ occur over the two real places of $`K_c`$. All places dividing $`H`$ split in the entire extension. Elsewhere away from $`b`$ the curves have good reduction and all extensions are unramified, hence the contributions vanish.

Put $`m_p=\dim M(\mathbb F_p)`$ at good primes being considered. At $`c`$ only $`b`$ contributes on the left, giving $`m_c`$. On the right $`L/K_c`$ is locally unramified or split since adjoining $`\sqrt a`$ suffices. For the bottom term the relative twist of $`A_b`$ is $`A_a`$, a good curve at $`c`$. The local Kummer groups are transverse and of equal dimension $`m_c`$ by the ramified good-prime calculation, giving $`m_c`$ even with the ramified twist listed first.

At $`p\mid a`$ the left side contributes $`2m_p`$. For $`p`$ split in $`K_c`$ this occurs at the two places in the top term. Suppose $`p`$ is inert in $`K_c`$, and put $`m'_p=\dim M(\mathbb F_{p^2})`$. The top contributes $`m'_p`$ by the ramified good-prime calculation over the unramified extension. The bottom contributes the dimension of
```math
M(\mathbb F_p)/(1+\mathrm{Frob}_p)M(\mathbb F_{p^2}),
```
which is $`2m_p-m'_p`$. Indeed identify points of $`A_b`$ with anti-invariant points of $`A`$ over the ramified quadratic extension, before and after unramified base change. Reduction takes values in the indicated residue two-torsion group since inertia acts as minus on these points. It is onto by the unique unramified lifts of points of order two. The kernel is uniquely two-divisible by the formal group and odd residue characteristic, and is consequently covered by norms. The identification on the reduction groups respects trace, since the possible choice of sign is invisible there. The kernel of $`1+\mathrm{Frob}_p`$ on the quadratic residue group has dimension $`m_p`$, as required. This proves (2).

Also $`M(K_c)=M(\mathbb Q)`$, since the division field is unramified at $`c`$ and $`K_c`$ ramifies there. Apply the tower count to $`A/L`$ over $`K_c`$ at $`4h`$. The twist there is $`A_b`$ over $`K_c`$, and one factor is $`S_{2h}(A/K_c)`$, canceled verbatim from the numerator. Apply the count to $`A_b/K_c`$ at $`2h`$, giving $`S_h(A_b)S_h(A_a)`$ times the bottom correction. Apply it to $`A/K_a,A/K_b`$ at $`2h`$ using the two zero intersections. Now the twist counts cancel, the norm exponents cancel by (2), and the two contributions $`-2t`$ on each side agree by the invariants calculation. This proves (1).

## 3. A fixed extension attaining the upper bound

Assume the order-zero nonvanishing consequence of the progression estimate in [`progression.md`](progression.md) and the low analytic rank implication that a nonzero central value gives rank zero and finite Sha. There exist a fixed admissible $`n_*`$ and integer $`j_*`$ for which
```math
R_h(n_*)=S_h(A/\mathbb Q)^2\qquad (1+v_2(h)\ge j_*).
                                                                    \tag{3}
```

For the top factor, take a list of rational primes away from $`HcD`$, each split in $`K_c`$, such that every nonzero two-Selmer class of $`A/K_c`$ is locally nonzero at a place over some listed prime. To see this, restriction of a nonzero class to the two-division field over $`K_c`$ is nonzero by the same $`H^1(G,M)=0`$ for subgroups of $`S_3`$ as over $`\mathbb Q`$. A nonzero translation gives a positive density of detecting prime ideals by Chebotarev over $`K_c`$. Those of residue degree bigger than one have density zero, so degree-one places outside any fixed list suffice. There are only finitely many classes. If the list is empty take its product to be one.

Impose divisibility of $`n`$ by that product in addition to $`cD`$. At each selected place the extension $`L/K_c`$ is ramified and the original curve is good. This gives $`U_1^{\rm top}=0`$ by transversality. The divisibility and congruence conditions are compatible and fixed. The progression estimate at order zero has a nonzero main term there by the positive local factors and symmetric-square value. Choose a single such $`n_*`$ with $`L(A_b,1)\ne0`$, using $`b=\sigma n_*`$.

For this fixed $`b`$, at all sufficiently high layers $`V_j(A_b)`$ is exactly the rational Kummer image, since the rank is zero and Sha is finite. The rational torsion is $`M(\mathbb Q)`$ by the two-prime inertia argument of (4) of the field-test note. At $`c`$, a nonzero rational two-torsion point $`T`$ has Kummer cocycle of value $`T`$ on an inertia element changing the sign of $`\sqrt b`$. In fact its geometric half in the original $`A[4]`$ is unramified and the twist changes that half to its negative. The other curve $`A_a`$ has good reduction there and its local Selmer condition is unramified. Thus **no** nonzero member of this eventual Kummer image survives in $`V_1(A_a)`$. This proves $`U_j^{\rm bot}=0`$ eventually and gives (3). The common prime $`c`$ in $`b,c`$ is used precisely to separate these torsion classes.

## 4. A finite maximum and the odd levels

Take $`\mathcal N(Y)`$ to consist of the admissible positive $`n\le 2Y`$ from §1, without any extra detecting conditions. This set is nonempty for large $`Y`$. For a prime power $`q`$ define
```math
\begin{split}
 M_h(Y)&=\max_{n\in\mathcal N(Y)}\sqrt{R_h(n)},\\
 O_q(n)&=\sqrt{R_q(n)/R_1(n)}\qquad(q\ {\rm odd}).
 \end{split}
```
By (1) and (3),
```math
\boxed{\displaystyle
 M_{h(Y)}(Y)=S_{h(Y)}(A/\mathbb Q)
         \ \text{eventually if }v_2(h(Y))\to\infty,\qquad
 O_q(n)=S_q(A/\mathbb Q)\ \text{for every odd }q.}                \tag{4}
```
For the second equality the two defects agree identically at the two levels. The first equality is simultaneous for all $`Y\ge n_*/2`$ and all $`h`$ with $`1+v_2(h)\ge j_*`$. In particular the same fixed witness suffices no matter how slowly the two-adic valuation grows. There is no claim of an effective starting point from the maximum itself.

One can also avoid a growing list of auxiliary fields by fixing any witness from §3 in advance, in which case (3) replaces the maximum. Locating a witness can use the nonvanishing of one modular-symbol value and detection over $`K_c`$. The maximum in (4) needs neither test.

## 5. The one-curve version of the real test

Use [`cassels-field-test.md`](cassels-field-test.md) §§2–6 with the divisor $`cD`$ in place of its $`D`$, including in $`H'`$, $`W`$ and the local polynomial omissions. Sum over $`n\in\mathcal N(Y)`$ in the shell $`Y<n<2Y`$. Thus $`d`$ of that note is $`b`$ here. The only purpose of the two fixed curves in §1 of that note was to compute $`X_h(n)=S_h(A_b/\mathbb Q)`$ and $`b_N(n)=1/S_N(A/\mathbb Q)`$. Make the following substitutions entirely with $`A`$:
```math
\begin{split}
       b_N(n)&=1/M_N(Y),\\
       X_q(n)&=\frac{S_{2q}(A/K_b)}{S_2(A/K_b)}
                   \begin{cases}
                    1/M_q(Y) & q=q_2,\ 2q_2,\\
                    1/O_q(n)& q=q_p,\quad p\ \mathrm{odd}.
                   \end{cases}
 \end{split}                                                       \tag{5}
```
Here $`q_p`$ is the largest power of $`p`$ at most $`Z=Y^\beta`$. Use $`N`$ with $`v_2(N)\to\infty`$, including the factorial choice for the BSD criterion. The equalities in (5) hold for every $`n`$ in the shell for all sufficiently large $`Y`$, by (4) and
```math
S_{2q}(A/K_b)/S_2(A/K_b)
                           = S_q(A/\mathbb Q) S_q(A_b/\mathbb Q),
```
which uses the fixed detector $`D`$. Before that point one can simply use the right sides to define the tests, with the comparison in the indicator performed on exact positive rationals. For the ratio test comparing $`Y^2`$ with $`Y`$, use the same $`N=N(Y)`$ in both, and each family's own maximum and truncation.

It follows that (8) of the field-test note holds along these levels, with the same consequences for rank discrepancy, finiteness and the exact leading term. Every Selmer count is now on the **single** curve $`A`$ over quadratic or biquadratic fields. The individual levels are at most $`\max(8Y^\beta,4N)`$ for sufficiently large $`Y`$, the factor eight allowing the biquadratic level at the doubled selector. For the factorial choice this is $`O_\epsilon(Y^{1/4+\epsilon})`$ with the choices of $`\beta,\gamma`$ in that note.

This replaces twist orders and analytic selection by field counts. It does not yet calculate the limit arithmetically. In particular (4) shows that the extremum carries the original count exactly, despite requiring no prior knowledge of it.

## 6. An alternative at every level with larger fields

There is a short independent reconstruction if degrees above four are allowed. Fix a $`C_p^2`$-extension $`F/\mathbb Q`$, with its $`p+1`$ degree-$`p`$ subfields $`F_i`$. For every $`q`$ prime to $`p`$,
```math
S_q(A/\mathbb Q)^p
                       =\frac{\prod_i S_q(A/F_i)}{S_q(A/F)} .     \tag{6}
```
Indeed each $`S_q`$ is the quotient of orders of two modules, the Selmer group and rational $`q`$-torsion. For each module over $`F`$ the corresponding module over an intermediate field is its subgroup of invariants. For Selmer this follows by restriction and corestriction, preserving Kummer conditions, because the group order acts invertibly. For each index-$`p`$ subgroup $`G_i`$ of $`G=\operatorname{Gal}(F/\mathbb Q)`$ let $`e_i`$ average over it and $`e`$ over $`G`$. Then $`e_i e_j=e`$ for $`i\ne j`$ and $`\sum e_i=1+p e`$ since each nonidentity group element occurs in one $`G_i`$. The mutually orthogonal idempotents $`e`$ and $`e_i-e`$ consequently sum to 1. The invariants at $`G_i`$ comprise the common summand plus just the $`i`$-th complement. Counting proves (6) separately for the two modules and hence for their quotient.

For odd levels use any fixed biquadratic field. For powers of two take the compositum of the cubic subfields of the cyclotomic fields of conductors 7 and 13. These cyclic cubic fields are disjoint by ramification, so the degree is nine. Combine the two by coprime multiplicativity to replace $`M_N(Y)`$ and $`O_q(n)`$ by exact counts **at every level**, including low powers of two. In the field-test note one may then even drop divisibility by $`c`$, keeping $`D`$ as the detector and using $`S_{2q}(A/K_b)/S_2(A/K_b)`$ as in (5). This version needs no maximum, no chosen twist of analytic rank zero, and no detection over a quadratic base. The moving fields are quadratic. All further fields are fixed, with degree at most nine. In contrast the bound of degree four in §§1–5 uses the ramified two-primary analysis.

## 7. Finite checks

Run [`python3 -B cassels-biquadratic-check.py`](../checks/cassels-biquadratic-check.py). For (1), the test starts from finite symplectic planes of orders $`2^a`$ per coordinate, represented by integral alternating lattices with paired elementary divisors $`2^a`$. In each quadratic step it doubles the form and enlarges the lattice by the halves of lifts of a chosen diagonal binary space. This gives the two isogeny maps on discriminant groups by inclusion and multiplication by two. Skew elimination over the rationals with odd denominators computes the new elementary divisors. A second such step on the output models the top field. The dimensions are chosen so that the local index totals agree as in (2). The two binary defects are computed separately by enumerating the surviving subspaces of the original planes at each step.

The checks passed on 2,250 tower levels including 682 strict inequalities and 318 fractional quotients, with 225 checks at eventual maxima. All six possible invertible binary Frobenius matrices passed the inert norm calculation, and 4,500 primary group models passed the doubling criterion. For (6) the test enumerated the fixed sets on 110 kernels of convolutions in regular modules over the rings of orders 2, 4, 3 and 9, using the respective coprime group orders. These are algebra tests. They impose no realization by elliptic curves, no compatibility of the chosen tower models under changing the order of the subfields, and no analytic hypotheses.
