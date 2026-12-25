# Fixed-precision distribution on twists supported on three-cycle primes

Proof attempt. This combines [`cassels-matrix.md`](cassels-matrix.md) and [`cassels-uniform.md`](cassels-uniform.md) with a counting argument. All three arguments need review. The conclusion concerns a subfamily of density zero among all squarefree integers. No assertion of novelty or deduction of a high-rank leading coefficient formula is intended.

## 1. Proposed law

Retain the hypotheses of the uniform note, fix $`b\ge1`$, and let $`\mathcal P`$ be the primes off $`H`$ acting by three-cycles on $`A[2]`$. Fix a unit class $`c\bmod H`$ that is locally square at $`S\cup L`$ and has trivial sign on the division discriminant. In particular take $`c=1`$. Use the natural ordering on
```math
\mathcal F_c(X)=\{1\le d\le X:d\text{ squarefree},\
                     p\mid d\Rightarrow p\in\mathcal P,\ d\equiv c\bmod H\}.
```
Write $`G=(\mathbb Z/2^b)^{\binom m2}`$ and $`f(d)`$ for the upper triangle of the auxiliary matrix divided by two, modulo $`2^b`$.

**Proposed conclusion.** The values $`f(d)`$ tend to the uniform distribution on $`G`$ as $`X\to\infty`$. The law also holds after prescribing inclusion or exclusion of finitely many admissible primes. In particular the joint distributions of $`\operatorname{Sel}_{2^i}(A_d)`$ with their reduction maps for $`i\le b+1`$ are given by the kernels at these precisions of twice a uniform alternating matrix modulo $`2^b`$. This follows from (1) in the matrix note, since its extra precision kills the diagonal. The assertion concerns each fixed finite precision, without any uniformity in $`b`$.

## 2. Counting and finite prime conditions

Here are details to justify all uses of natural ordering below. The analytic inputs are Chebotarev's prime number theorem for fixed fields, the simple poles with positive residues of Dedekind zeta functions, and the Laplace Tauberian theorem for a nonnegative measure. We give the argument for the last step as well. Write $`\alpha=1/3`$, $`C\subset(\mathbb Z/H)^\times`$ for the kernel of the discriminant character. Each $`a\in C`$ has the same three-cycle prime density $`\alpha/|C|`$ by Chebotarev. Indeed the intersection of the division field with the cyclotomic field is precisely the sign field, since the division group is $`S_3`$ and $`H`$ contains the sign conductor.

Allow a finite exclusion $`T\subset\mathcal P`$, and let $`h_T(d)`$ indicate squarefree support on $`\mathcal P\setminus T`$, without a residue restriction. As $`s\downarrow1`$,
```math
F_T(s)=\prod_{p\in\mathcal P\setminus T}(1+p^{-s})
                    \sim C_T(s-1)^{-\alpha},\qquad
    C_T=C_\emptyset\prod_{p\in T}(1+1/p)^{-1}>0 .                  \tag{1}
```
For instance on $`S_3`$ the indicator of three-cycles is one third of the trivial character plus the sign character minus the standard character, with the factor one third applied to the entire sum. Thus $`F_\emptyset(s)^3`$ divided by $`\zeta_{K_2}(s)\zeta_{\mathbb Q}(s)/\zeta_{K_3}(s)`$ has a positive finite limit. Here $`K_2,K_3`$ are the quadratic and a cubic subfield of the division field. The linear prime terms cancel by the permutation characters on two and three letters, and terms of order at least two in the logarithms are absolutely summable. Finite omitted factors are harmless. This gives (1).

Consequently
```math
\sum_{d\le X}\frac{h_T(d)}d
             \sim \frac{C_T}{\Gamma(1+\alpha)}(\log X)^\alpha.     \tag{2}
```
For a direct verification put $`Y=\log X`$. Give $`t=\log d/Y`$ the mass $`Y^{-\alpha}h_T(d)d^{-1}e^{-t}`$ on $`[0,\infty)`$. Pushing forward by $`v=e^{-t}`$ to $`[0,1]`$, the moments of degree $`j\ge0`$ tend by (1) to $`C_T(1+j)^{-\alpha}`$. These are the moments of the pushforward of $`C_T e^{-t}t^{\alpha-1}dt/\Gamma(\alpha)`$. Polynomial approximation on the compact interval gives weak convergence, including the mass. Test by $`v^{-1}\mathbf1_{v\ge e^{-1}}`$, whose sole discontinuity has zero limiting mass, to obtain (2).

For $`c\in C`$ put $`N_{T,c}(X)=\sum_{d\le X,\ d\equiv c\bmod H}h_T(d)`$. We get
```math
N_{T,c}(X)\sim
                 \frac{C_T}{|C|\Gamma(\alpha)}
                            X(\log X)^{\alpha-1}.                 \tag{3}
```
Indeed insert $`\log d=\sum_{p\mid d}\log p`$ first. After writing $`d=rp`$ the restriction $`p\nmid r`$ may be dropped at total cost $`O(X\sum_p(\log p)/p^2)=O(X)`$. For a given $`r`$ with $`h_T(r)=1`$ one wants primes $`p\le X/r`$ in the class $`cr^{-1}\in C`$. The log-weighted prime count there is $`(\alpha/|C|+o(1))X/r`$, uniformly in the finite set of classes as $`X/r\to\infty`$. For fixed large $`Y_0`$, the range $`r>X/Y_0`$ contributes $`O_{Y_0}(X)`$ by the prime upper bound and the harmonic sum on this interval. On the remaining range use (2), then let $`Y_0`$ grow. The result for the log-weighted count is the right hand side of (3) times $`\log X`$. Replacing $`\log d`$ by $`\log X`$ costs $`O(X)`$ by summing $`\log(X/d)`$ over all positive integers up to $`X`$. This proves (3).

For any fixed finite set of primes in $`\mathcal P`$, their divisibility indicators under uniform sampling in $`\mathcal F_c(X)`$ therefore tend jointly to independent bits with
```math
\Pr[p\mid d]=1/(p+1).                 \tag{4}
```
Indeed take $`T`$ to be this set, remove the product of the desired included primes from $`d`$, change $`X`$ and $`c`$ accordingly in (3), and use the ratio of constants in (1). Every fixed pattern has positive probability. The same proof gives (3) up to the corresponding positive factor when such a pattern has already been imposed.

## 3. Choosing candidate pairs before inspecting their orientations

Here is the order of choices. Fix a character error $`\rho>0`$ in (2) of the uniform note, and choose the number of blocks there large enough for this bound. There is then a fixed finite upper bound $`R`$ on the number of pair calls in the construction. Assume $`R\ge1`$, since for $`m\le1`$ the conclusion is immediate. Fix $`\eta>0`$ and a failure tolerance $`\tau>0`$.

At each call use §4 of that note to obtain a sequence of disjoint candidate pairs, with prime ratio at most $`1+\eta`$ and divergent sum of reciprocal larger primes. Exclude all primes seen in earlier calls of the branch and any primes with fixed requirements in §2. For a squarefree $`d`$, a **hit** is a pair with exactly one member dividing $`d`$. Under the limiting product law (4) its probability for a pair $`p,q`$ is $`(p+q)/((p+1)(q+1))`$. These probabilities have divergent sum and the hits are independent across this list. Truncate to a finite list such that the probability of no hit is at most $`\tau/R`$. On success use the first hit as the requested pair, retaining its ordering by prescribed prime conditions, independently of **which** member divided $`d`$.

Continue the construction for each possible first hit, forming a finite branching tree of depth at most $`R`$. The test data for each subsequent call are made deterministic from the ordered pairs themselves and the old data. No later choice uses the divisibility orientation in a hit. At a new node all its candidate primes are fresh on the branch, so under (4) its failure probability conditional on reaching the node is at most $`\tau/R`$. The union bound gives total failure probability at most $`\tau`$. The tree depends on the parameters but is finite **before** letting $`X\to\infty`$. Thus (4) gives a limiting failure proportion at most $`\tau`$ in the original count, also with the fixed prime conditions.

## 4. Orbits and the cutoff

Apply this procedure to all admissible integers without a size bound, still imposing any fixed prime conditions. For a successful integer flip the choice of prime factor in any of its selected pairs. This preserves the residue class since all paired primes are $`1\bmod H`$, preserves the first-hit positions at each node and preserves the whole branch and all subsequent selections. Indeed earlier rejected pairs are disjoint from all later candidates on the branch. The resulting sets of integers are therefore disjoint orbits, one fair Boolean cube per orbit, of size $`2^r`$ for the number $`r\le R`$ of successful calls used on that branch. The ratio of the largest to the smallest integer on an orbit is at most $`\Lambda=(1+\eta)^R`$.

On each **complete** orbit, every nontrivial character of $`f`$ satisfies
```math
\left|\mathbb E_{\rm orbit}\psi(f(d))\right|
                                      \le \rho .
```
This is the uniform note (2), applied with any one member as the extra twist $`u`$. It is important that overlap is allowed. An incomplete orbit at cutoff $`X`$ contains only counted integers in $`(X/\Lambda,X]`$. By (3) these account for a limiting upper proportion at most $`1-\Lambda^{-1}`$, including when fixed prime requirements are imposed. No independence of the matrix from the size of an integer was used.

It follows that the limsup of the absolute average of each nontrivial character is at most $`\rho+\tau+1-(1+\eta)^{-R}`$. First choose $`\rho,\tau`$ arbitrarily small, then $`\eta`$ small for that fixed $`R`$. Fourier inversion proves the proposed law. The count uses no rate uniform in the number fields chosen by the finite tree.

## 5. Removing the extra splitting conditions for intrinsic statements

The matrix uses $`L`$ in an essential way, but the layer spaces and pairings are intrinsic. For their laws one can remove splitting at the auxiliary primes. Fix $`H_0`$ divisible by 8, the odd primes in $`S`$ and the sign conductor. Fix any unit class modulo $`H_0`$ split at $`S`$, allowing all three-cycle primes off $`H_0`$. Keep the same ordered basis of $`V`$.

Choose $`R'`$ disjoint alternatives for $`L`$ from §2 of the matrix note, at the same precision, all prime to $`H_0`$. No auxiliary prime is a three-cycle. Include all these primes in a larger modulus. The proof of (3) makes the unit residues there independent and uniform conditional on the fixed original class, since the discriminant character already factors through $`H_0`$. Thus the proportion splitting completely at none of the $`R'`$ sets tends to $`(1-2^{-m})^{R'}`$. On every other unit residue class use the first successful auxiliary set and §§1–4, with the whole larger modulus for the prime choices. In this application the required local square conditions are only those at $`S`$ and the selected set. The other auxiliary primes merely enlarge the congruence modulus. The limiting intrinsic laws from (1),(4) of the matrix note are the same for every successful choice, since the coordinates of the mod-two basis were fixed. Let $`R'`$ tend to infinity. This proves the same finite intrinsic laws under the original congruence alone.

## 6. The successive spaces and pairings

For each fixed number of steps, given the preceding spaces and pairings, $`B_i`$ on $`V_i`$ has the uniform alternating law and $`V_{i+1}`$ is its radical. Here the assertion is about the limiting joint distribution. To see it, sample the uniform matrix $`D=2D_1`$ by independent digits above the diagonal and skew completion below it. The first $`i-1`$ digits determine $`D\bmod 2^i`$, the preceding pairings and $`V_i`$. By (4) in the matrix note the next digit adds to $`B_i`$ its restriction to $`V_i`$, since a lift of the first argument can be fixed before this digit is chosen. Restriction of alternating forms to a subspace is onto, so this new contribution is uniform. This also gives an intrinsic formulation without choosing lifts in a random matrix model.

Write $`t_i=\dim V_i`$ and $`{n\brack j}_2`$ for the number of $`j`$-dimensional subspaces of an $`n`$-dimensional binary space. The resulting transitions from $`t_1=m`$ are
```math
\Pr(t_{i+1}=j\mid t_i=n)
   ={n\brack j}_2\,2^{\binom{n-j}2-\binom n2}
        \prod_{l=1}^{(n-j)/2}(1-2^{1-2l})                         \tag{5}
```
for $`0\le j\le n`$ with $`n-j`$ even, and zero otherwise. Indeed choose the radical and then a nonsingular form on the quotient. The product is the fraction of nonsingular alternating forms on an even-dimensional binary space by counting symplectic bases. Conditional on its dimension the next space is uniform among subspaces of the present one.

The absorbing dimension is $`e=m\bmod2`$ in $`\{0,1\}`$. From every larger state $`n`$ the probability to stay is $`2^{-\binom n2}<1`$. Thus the probability of avoiding absorption for $`k`$ steps tends to zero. Since every fixed number of steps has the limit above, the upper natural relative density of twists never reaching $`e`$ is zero. This argument takes the size cutoff to infinity first. No interchange of an unbounded Selmer computation with a uniform error is needed.

If $`e=0`$, reaching zero gives rank zero and a finite two-primary Sha. If $`e=1`$, reaching one gives Selmer corank at most one. Subject to the low-corank rank and finiteness input of [`cassels-signs.md`](cassels-signs.md) §5 this forces rank one and finite Sha by parity. With the same input, in either case analytic rank is $`e`$ on a subfamily of relative density one. In odd dimension the eventual line is uniform among the $`2^m-1`$ nonzero Kummer vectors, also conditional on any specified terminating dimension sequence, by linear invariance.

The limiting probability of any full elementary divisor pattern is the product of the transition probabilities (5) along its terminating path. In detail $`t_i-t_{i+1}`$ counts the individual factors of order exactly $`2^i`$, and all $`t_i`$ from the first value $`e`$ onward are $`e`$. The path with this prescribed first hitting time is a finite event. The probabilities of the paths sum to one. For instance if $`m=2`$ the group $`(\mathbb Z/2^a)^2`$ occurs with limiting relative frequency $`2^{-a}`$ for $`a\ge1`$. For $`m=3`$ the corresponding frequency, under the odd-dimensional input, is $`7\cdot8^{-a}`$.

## 7. A limitation for real averages

Let $`W=2^{\sum_{i\ge1}(t_i-e)}`$ in the limiting law. This is the order of the two-primary group on a terminating path. For $`m>e`$, the positive moments $`\mathbb E W^\lambda`$ are finite exactly for
```math
\lambda<\min_{\substack{e<n\le m\\ n\equiv e\bmod2}}
                          \frac{\binom n2}{n-e}
                        =\begin{cases}1/2&e=0,\\3/2&e=1.\end{cases}
```
Indeed at each state the geometric holding sum has ratio $`2^{\lambda(n-e)-\binom n2}`$, and every possible transient state is reached with positive probability. There are finitely many strictly decreasing state sequences. This computes moments of the **limiting distribution**. It does not by itself give convergence of sample moments even when the limiting moment is finite.

In contrast, when the limiting moment is infinite the finite terminating events already force divergence of the empirical moment, with the statistic set to zero on nonterminating paths. This follows by retaining any finite set of paths before taking a lower limit. In particular for even $`m\ge2`$ the empirical mean of the two-primary order tends to infinity in this subfamily, even restricted to twists known from a finite terminating path to have rank zero. This makes passage from the distribution on fixed layers to an untruncated real arithmetic mass a separate issue.

## 8. Small finite checks

The program [`cassels-uniform-check.cc`](../checks/cassels-uniform-check.cc) passed with GCC 16.2.1, C++20, optimization level two, the extra and pedantic warnings, and the undefined behavior sanitizer. It checked 20,000 repeated additive differences with random admissible lower terms against the block determinant rule. For $`(m,b)=(2,4),(3,3),(4,2)`$ it enumerated respectively 16, 512 and 4,096 alternating matrices modulo $`2^b`$, computing successive kernel images directly. The counts of all 5, 4 and 6 dimension paths respectively agreed with (5). The checks are confined to the algebra after the proposed construction.
