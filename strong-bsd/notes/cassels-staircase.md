# Many cyclic factors of exact order in quadratic towers

Proof attempt. The first result concerns any fixed number field and elliptic curve. It is a statement about the finite quotient of Sha by divisibles, without a rank conjecture, finiteness hypothesis or twist distribution theorem for Selmer ranks. The second result uses it successively. Only the final application to rank and the full BSD formula uses the preprint hypotheses. The arguments need independent review, especially the local change in §3 and the uniform counting in §4.

## 1. A lower bound at the first layer

Let $`F`$ be a number field of degree $`d`$, let $`E/F`$ be an elliptic curve, and let $`M=E[2]`$. Write $`\mathcal L`$ for the Galois closure over $`\mathbb Q`$ of $`F(M)`$, and put
```math
\delta=1/[\mathcal L:\mathbb Q],\qquad L_X=\log\log X.
```
For an extension $`K/F`$ write $`m_i(E/K)`$ for the number of individual cyclic factors of order **exactly** $`2^i`$ in the finite quotient of $`\mathrm{Ш}(E/K)[2^\infty]`$ by its divisible subgroup. The count is even by Cassels–Tate duality. With $`K=F(\sqrt n)`$ for positive squarefree $`n\le X`$, I obtain, for every fixed $`\epsilon>0`$, outside $`o(X)`$ exceptions,
```math
\boxed{\displaystyle
    m_1(E/K)\ \ge\ (d\delta-\epsilon)L_X,\qquad
    m_{i+1}(E/K)=m_i(E/F)+m_i(E^{(n)}/F)
                             \quad\text{for every }i\ge1 .}         \tag{1}
```
The exceptional set for the identities is common to all layers. The same assertion holds among negative squarefree parameters ordered by absolute value, and on any fixed positive-density subfamily. The finitely many rational square classes trivial over $`F`$ may be discarded. In particular for a rational curve with full mod-two image the lower bound over almost all quadratic fields has coefficient $`1/6`$. No optimality is asserted.

## 2. Passing to a local rank calculation

Use the notation $`D_i,U_i,C_i,d_i,u_i,c_i,\Delta,\ell,W_i`$ of [`cassels-tower.md`](cassels-tower.md) for $`E,E^{(n)}`$. The number $`m_i(E/K)`$ is $`\dim W_i-\dim W_{i+1}`$ by the elementary divisor description of [`cassels-higher.md`](cassels-higher.md) §1. This applies also with rational torsion because the rational Kummer subspace survives at all layers. Equation (2) of the tower note gives
```math
m_1(E/K)=\Delta+2u_1-d_1+2c_1-u_2-c_2
                    \ \ge\ \Delta+2u_1-d_1 .                       \tag{2}
```
Indeed $`U_2\subset C_1`$, and $`C_2\subset U_2`$. When $`U_1=0`$, subtracting the dimensions of $`W_{i+1},W_{i+2}`$ proves the second assertion of (1).

For each fixed nonzero class of $`\operatorname{Sel}_2(E/F)`$, there is a positive density of degree-one prime ideals at which it localizes nontrivially. As in [`cassels-biquadratic.md`](cassels-biquadratic.md) §3, restriction over the division field is a nonzero translation homomorphism since $`H^1(G,M)=0`$ for every subgroup of $`S_3`$. The latter vanishing follows from the fixed-free normal order-three subgroup if present, and equality of the norm kernel and difference image for a transposition otherwise. Chebotarev gives the assertion, omitting the degree greater than one ideals which have density zero. The rational primes below the detecting ideals have divergent reciprocal sum since the fiber size is bounded by $`d`$. Omit primes over two, of bad reduction or ramified in $`F`$. If any of these remaining rational primes divides squarefree $`n`$, then at a detecting place the two local conditions are transverse and the class cannot be in $`U_1`$. Avoidance has density zero, already by imposing the exclusions on arbitrary finite subsets and taking the product of $`1-1/p`$. Taking a finite union proves $`U_1=0`$ outside $`o(X)`$ parameters.

To bound the right side of (2), let $`\mathcal S`$ have the sum of the two local Kummer conditions at every place. Denote the local images by $`\mathcal L_v^\pm`$, their intersection by $`\mathcal I_v`$, their sum by $`\mathcal J_v`$. For $`z,z'\in\mathcal S`$ use $`z_v=z_v^++z_v^-`$ and form the binary pairing
```math
b_n(z,z')=\sum_v\operatorname{inv}_v(z_v^-\cup_{e_2} z'_v).
                                                                    \tag{3}
```
The definition is independent of the decomposition by local self-duality. Its rank is exactly $`\Delta+2u_1-d_1`$, as follows from the last paragraph of §5 of the tower note. Briefly, the localization image $`Z`$ in $`\bigoplus_v\mathcal J_v/\mathcal I_v`$ is self-annihilating by Poitou–Tate. The left radical is obtained when the minus projection belongs to $`Z`$, equivalently when both projections do. It is the sum of the two Selmer spaces, of dimension $`d_1-u_1`$, whereas $`\dim\mathcal S=\Delta+u_1`$. This argument only uses the rank of (3). It does not require identifying the form with the first-layer Cassels–Tate pairing on the restriction image.

## 3. Changing unit classes at a specified set of primes

Let $`P`$ be any finite set of good odd rational primes splitting completely in $`\mathcal L`$, all dividing $`n`$. Let $`S`$ be the $`s=d|P|`$ places over them. Write $`r_0=\dim\operatorname{Sel}_2(E/F)`$, fixed throughout. Relax the original two-Selmer group to a group $`\mathcal R_P`$ with full local conditions on $`S`$, unchanged elsewhere. Then $`\mathcal R_P\subset\mathcal S`$ by transversality at $`S`$. Its image $`B`$ under the ramified projection to
```math
V=\bigoplus_{v\in S} M
```
has codimension at most $`r_0`$. Indeed the unramified condition at each selected place is the original one, with quotient identified with $`M`$ by evaluation on a generator of the binary tame inertia quotient. Poitou–Tate for the original and relaxed conditions bounds the cokernel by the dual of the original Selmer group.

At $`v\mid p\in P`$, $`F_v=\mathbb Q_p`$ and the module $`M`$ is constant. For $`T\in M`$ the twisted Kummer class of $`T`$ has inertia value $`T`$. Choose a half in $`E[4]`$, unramified at this good prime. The ramified twist changes it to its negative on a suitable inertia element. Thus these classes already fill the entire twisted Kummer group of dimension two, as a graph over the ramified projection. Changing the bit $`(\frac{n/p}{p})`$ exchanges the two ramified quadratic characters. Their difference is the nonzero unramified character. The same half calculation shows that the two local sections at $`T`$ then differ by the unramified class with Frobenius value $`T`$.

At a place off $`S`$, the first argument of (3) in $`\mathcal R_P`$ is already in the original condition. Choose its minus projection zero there. At a selected place the change in (3) is the Weil form on the two ramified projections, because the unramified quadratic character pairs to one with a ramified character in the local Hilbert symbol. In particular the restricted pairing depends only on the $`|P|`$ bits, with the same bit for all $`d`$ places over $`p`$. Switching one bit changes it by the pullback of a rank $`2d`$ form, and switching **all** bits changes it by the pullback of a nondegenerate form on $`V`$. Restriction to $`B`$ can lower that last rank by at most $`2r_0`$.

For independent fair bits $`\xi`$, let $`R(\xi)`$ be the rank of (3) restricted to $`\mathcal R_P`$. Rank subadditivity gives
```math
R(\xi)+R(1-\xi)\ \ge\ 2s-2r_0 .
```
Thus $`\mathbb E R\ge d|P|-r_0`$. Changing one coordinate changes the rank by at most $`2d`$. Revealing the bits successively gives variance at most $`4d^2|P|`$ by orthogonality of the martingale differences. In particular for $`|P|\to\infty`$ the probability of falling below $`d|P|-r_0-\epsilon |P|`$ tends to zero, uniformly in the set of primes and the relaxed space. All this uses **one** comparison of complementary sign lists. It requires no independence of the global localization spaces across choices of $`P`$.

## 4. A small-prime model including the ramified unit bit

Take $`X`$ integral, $`r=\lceil 20L_X\rceil`$ and $`z=X^{1/(20r)}`$. Use the set $`\mathcal P`$ of good odd split primes as in §3 up to $`z`$. For an integer $`n\in[1,X]`$ record at each such prime a zero unless $`p\parallel n`$, and in that case the sign $`(\frac{n/p}{p})`$. The joint law is within $`o(1)`$ in total variation of independent coordinates with
```math
\Pr(\pm)=\frac{\lambda_p}{2}\ \text{each},\qquad
     \lambda_p=\frac{p-1}{p^2},\qquad \Pr(0)=1-\lambda_p.           \tag{4}
```
Here one first samples **all integers**. This avoids any large square-divisor estimate when tracking many unit bits.

Indeed a prescription of nonzero values on $`j`$ primes, leaving all other primes unrestricted, differs in probability from the product rule by at most $`z^{2j}/X`$, by counting classes modulo the product of the prime squares. The total error over all these prescriptions for $`j\le 2r`$ is $`O((2r+1)2^{2r}z^{6r}/X)=o(1)`$. In the independent law the expected number of nonzero coordinates is
```math
\mu=\sum_{p\in\mathcal P}\lambda_p
                  =(\delta+o(1))L_X
```
by Chebotarev and partial summation, since $`\log\log z=L_X-O(\log L_X)`$. The expected number of $`r`$-subsets of nonzero coordinates is at most $`\mu^r/r!`$, and the same estimate holds for the integer law up to the summed error. Hence either law has $`o(1)`$ probability of $`r`$ or more nonzeros.

For each exact configuration with $`j<r`$ nonzeros, apply inclusion-exclusion for absence of other nonzeros up to $`r-1`$ further primes. The absolute truncation error is bounded by the contribution with $`r`$ further primes, by Bonferroni. In comparing the truncated expressions summed over all exact configurations, each prescription on at most $`2r`$ primes is used at most $`2^{2r}`$ times by choosing the original subset. This extra factor still gives $`o(1)`$ in the CRT error above, including the comparison of the absolute truncation bounds. For the independent model the sum of those bounds is at most
```math
\sum_{j<r}\frac{\mu^{j+r}}{j!\,r!}
                \le e^\mu\left(\frac{e\mu}{r}\right)^r=o(1)
```
since $`\mu\le 2L_X`$ eventually. This proves (4).

Under (4), $`P`$, the set of nonzero coordinates, has size $`(\delta+o(1))L_X`$ in probability by its variance bound $`\mu`$. Conditional on $`P`$ the signs are independent and fair. Apply §3. The event that the rank computed from these local data is below $`(d\delta-\epsilon)L_X`$ has probability tending to zero. This event depends only on the recorded coordinates, so the same is true among all integers by total variation. Restrict to squarefree parameters, which have positive density. For them the local ranks are lower bounds in (2). This proves (1). For negative parameters multiply the recorded signs by the fixed local signs of $`-1`$, leaving the probability argument unchanged.

## 5. Successive extensions

Start with $`F_0=F`$ and $`E/F`$. Fix $`h\ge1`$ and nonnegative integers $`b_1,\ldots,b_h`$. One can choose positive squarefree $`n_1,\ldots,n_h`$ with any prescribed fixed positive-density congruence conditions at each step, avoiding any fixed finite set of primes compatible with those conditions, so that
```math
F_j=F_{j-1}(\sqrt{n_j}),\qquad [F_h:F]=2^h,\qquad
   m_i(E/F_h)\ge b_i\quad (1\le i\le h).
```
Indeed at step $`j`$ use (1) for the now fixed $`F_{j-1}`$, taking $`X`$ so large that the first-layer bound is at least $`b_{h-j+1}`$. The same choice gives all the shift identities, so the first-layer contribution at step $`j`$ persists as a lower bound at layer $`h-j+1`$ of the final extension. Also for every $`i>h`$,
```math
m_i(E/F_h)\ge m_{i-h}(E/F).
```
These choices can be continued along an infinite tower, prescribing any finite target for the newly created first layer at each step. For a finite initial segment the conclusions hold in successive density one, each parameter tending to infinity with its predecessors fixed. No uniform estimate in the discriminant of the previous field has been used. In particular this is not an assertion about a simultaneous box with all sides equal.

## 6. A conditional application with high rank and full BSD

Take $`F_0=\mathbb Q`$ and $`A/\mathbb Q`$ of analytic rank $`e=0`$ or $`1`$. Assume the local October 7 preprint's density assertion for each fixed rational elliptic curve, namely that the signed squarefree twists of analytic rank larger than one have density zero. The statement used is in [Goldfelds / build/sections/00-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex), lines 35–46. Also assume rank equality, finiteness and the exact low-rank leading term for rational elliptic curves of analytic rank zero or one. For passage to the field use the usual compatibility of BSD under products, Weil restriction and isogeny over number fields, including the regulator and period conventions. These are additional inputs for this section only.

At step $`j`$ require $`n_j\equiv1\bmod 24N_A`$ and coprimality with previous parameters. For each of the finitely many products $`d'`$ of previous parameters, $`A_{d'}`$ is a fixed rational curve. The twist $`A_{d'n_j}`$ has sign $`(-1)^e`$, and its analytic rank is at most one off a density-zero set of $`n_j`$ by the stated input. Thus all new rational constituents have analytic rank $`e`$ simultaneously. Intersect this with the choices of §5. The resulting field $`F_h`$ is multiquadratic of degree $`2^h`$, and the usual rational isogeny
```math
\operatorname{Res}_{F_h/\mathbb Q} A_{F_h}
                       \ \sim_{\mathbb Q}\ \prod_{d'} A_{d'}
```
over all $`2^h`$ products gives full BSD there, with rank $`2^h e`$ and finite Sha. The same is true in every intermediate field, using its subgroup of characters. The assigned lower bounds on the numbers of cyclic factors of **each exact order** $`2,4,\ldots,2^h`$ hold at the top, and those created in §5 hold along the chosen flag.

For $`e=1`$ this constructs high rank over number fields while simultaneously forcing many factors in each specified layer of Sha. The argument decomposes the analytic function into rational constituents of low rank. It leaves the real leading term of a rational curve of rank at least two open.
