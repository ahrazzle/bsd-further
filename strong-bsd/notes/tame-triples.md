# Small simultaneous rank-zero quadratic twists in triples

For
```math
E:y^2=x(x-10)(x-17),\qquad N=19040,
```
we construct $`n`$ positive coprime fundamental discriminants $`D_i>1`$ with
```math
\log\prod_i D_i=O(n^2),\qquad
       \dim_{\mathbb F_2}\operatorname{Sel}_2(E^{D_S}/\mathbb Q)=2
       \quad\text{for every }\varnothing\ne S\subseteq\{1,\ldots,n\},
       \qquad D_S=\prod_{i\in S}D_i.                                  \tag{1}
```
All indicated twists have rank zero and trivial two-primary Sha. Each $`D_i`$ has three prime factors and is a square in the completions at $`\infty,2,5,7,17`$. One can impose the extra Euler conditions of §4 for a fixed order-$`p`$ character.

The descent is elementary given the standard Kummer description for full rational two-torsion. The prime choices use Chebotarev and the quadratic large sieve. With the imported low-corank converse and exact low-corank formula in §5, all nonempty rational twists have nonzero analytic central value and satisfy the exact leading-term formula.

## 1. Prime pattern

Write $`[u/q]`$ for the Legendre bit, with zero denoting a square. Use ordered triples of distinct good odd primes $`q_{i1},q_{i2},q_{i3}`$, with all primes different across the triples. The five bits $`[b/q_{ia}]`$ for $`b`$ in
```math
\mathcal B=(-1,2,5,7,17)
```
encode the integer with these bits from least to most significant. Require the codes $`11,12,7`$, respectively, in each triple. Put
```math
B=\begin{pmatrix}0&1&0\\1&0&1\\1&1&0\end{pmatrix},
        \qquad A=\begin{pmatrix}0&0&0\\0&1&0\\0&0&1\end{pmatrix}.
```
Require $`[q_{ib}/q_{ia}]=B_{ab}`$ for $`a\ne b`$, and $`[q_{jb}/q_{ia}]=A_{ab}`$ for $`i<j`$. The signs $`[-1/q_{ia}]`$ are $`\epsilon=(1,0,1)^{\mathsf T}`$, so $`B`$ satisfies quadratic reciprocity. The matrix for a later row triple against an earlier column triple is $`A+\epsilon\epsilon^{\mathsf T}`$.

Put $`D_i=\prod_a q_{ia}`$. The codes add to zero by bitwise addition. Thus $`D_i\equiv1\bmod8`$, and by reciprocity $`D_i`$ is a square in all the old completions. Deleting any triples and preserving order gives the same rules. It suffices to check the full product $`d`$ for each length $`k\ge1`$.

## 2. Local Kummer equations

Use the model $`y^2=x(x-10d)(x-17d)`$. In the two squareclass coordinates $`(x,x-10d)`$ the rational two-torsion points at $`0,10d`$ give
```math
(170,-10d),\qquad(10d,-70).
```
Away from $`d`$ and the old support the Selmer condition is unramified. Use ten binary variables $`x`$ for the two old squareclasses on $`\mathcal B`$, and six variables $`v_i`$ for the two valuation coordinates at the three primes of triple $`i`$. Pack variables in the order of their generators, first coordinate then second coordinate at each generator, starting at bit zero. Write $`s=\sum_i v_i`$.

At the old support the Kummer images are unchanged from those of $`E`$. The four classes
```math
(170,-10),\quad(10,-70),\quad(1,-1),\quad(2,-2)
```
come from rational points of $`E`$, using $`(1,12),(8,12)`$ for the last two. They span dimensions $`1,3,2,2,2`$ at $`\infty,2,5,7,17`$ respectively, the full local dimensions by the point group structure. This local check also appears in [`cassels-full-two.md`](cassels-full-two.md) §5. Each new prime has the same local squareclasses as the prime in the corresponding position of the first triple, by the five bits and reciprocity. Thus the old tests involve just $`x,s`$.

For clarity we give a complete finite certificate. A row written as a nonnegative integer acts by the binary dot product of its bits with the packed input bits. The old conditions are the vanishing on the sixteen bits $`x,s`$ of the rows
```math
1,\ 17473,\ 12,\ 52272,\ 62428,\ 48,\ 64,\ 20881,\ 416,\ 512.
                                                                       \tag{2}
```
Their common kernel has 64 elements. The script derives the rows by taking local annihilators of the four displayed point images.

At each $`q\mid d`$ the two torsion classes have valuation pairs $`(0,1),(1,0)`$, so span the full local Kummer group of dimension two. For a given valuation $`(a,b)`$, subtract the local classes of the second and first torsion points with coefficients $`a,b`$, respectively, and test the two remaining unit bits for vanishing. The contribution from the constant factors in the torsion coordinates has matrix
```math
\begin{pmatrix}
  [10/q] &[170/q]\\
  [-70/q]&[-10/q]
 \end{pmatrix}.
```
For each other new prime $`q'`$, its contribution is $`[q'/q]`$ times the sum of the valuation vectors at $`q'`$ and at $`q`$, since the torsion classes also involve $`d`$.

For a single triple these equations have the matrix $`L`$ on $`x`$ and $`M`$ on $`v_i`$, whose ordered rows in the same bit convention are
```math
L=(69,138,80,160,21,42),\qquad M=(6,11,29,42,5,58).
```
For the cross terms abbreviate $`A\otimes I_2`$ by $`J`$, and $`\epsilon\epsilon^{\mathsf T}\otimes I_2`$ by $`P`$. The two ordered cross matrices have the same row sums since $`\epsilon`$ has even weight. Triple $`i`$ therefore has equation
```math
0=Lx+(M+(k-1)J)v_i
              +J\sum_{j>i}v_j+(J+P)\sum_{j<i}v_j.
```
Equivalently, with $`t_i=\sum_{j\le i}v_j`$,
```math
(M+kJ)v_i=Lx+Js+P t_{i-1},\qquad t_0=0,\quad t_k=s.      \tag{3}
```

## 3. Two short periods

Fix $`e\in\{0,1\}`$ for the parity of $`k`$. For each of the 64 allowed pairs $`(x,s)`$ retain a row of integer counts indexed by $`t\in\mathbb F_2^6`$. Start with one at $`t=0`$, zero elsewhere. At each step move the count at $`t`$ to each $`t+v`$ satisfying
```math
(M+eJ)v=Lx+Js+Pt,
```
adding counts on collision. Let $`T_j`$ be the sum over $`(x,s)`$ of the counts at $`t=s`$ after $`j`$ steps. By (3) the number of Selmer elements is $`T_k`$. The entire count array has the following repetitions.
```math
\begin{array}{c|c|c}
    e&\text{equal arrays after steps}& (T_1,\ldots,T_{\rm last})\\ \hline
    0&1,\ 3&(4,4,4)\\
    1&1,\ 5&(4,16,4,16,4)
 \end{array}
```
The repetitions apply to the full arrays, as checked by the companion code, so iteration gives exactly four elements at every required length. The standard rational Kummer sequence now proves (1) and the assertions about rank and two-primary Sha.

Run the test from the checks directory.

```sh
python3 -B tame-triples.py
```

The script also checks the direct local equations, without (3), for all seven nonempty subproducts of the triples
```math
(179,257,83),\qquad(1019,2393,7523),\qquad(36299,29137,79987).
```

## 4. Choosing the primes with bounded size

The three prescribed codes are positive-density prime conditions by the independence of the five rational squareclasses. We may exclude any fixed finite set. For the application fix an odd prime $`p`$ with full image on $`E[p]`$ and a nontrivial character $`\chi`$ of order $`p`$, of conductor $`m_0`$ prime to $`2Np`$. We can additionally impose at every prime $`q`$
```math
\chi(q)\ne1,\qquad a_q\equiv0\bmod p .
```
Indeed the intersection of the multiquadratic code field with $`\mathbb Q(E[p])`$ lies in $`\mathbb Q(\mu_p)`$, since the commutator of $`\mathrm{GL}_2(\mathbb F_p)`$ is $`\mathrm{SL}_2(\mathbb F_p)`$. The elementary transvections are commutators for odd $`p`$, by conjugating by a diagonal sign matrix. For any determinant compatible with the specified code choose a trace-zero matrix of that determinant. The degree-$`p`$ field of $`\chi`$ is disjoint from the resulting compositum since it ramifies at a prime of $`m_0`$ where the compositum is unramified. Chebotarev gives positive density with the extra conditions.

Here is the size argument. Use Heath-Brown's quadratic large sieve in the form
```math
\sum_{t\le X}^{*}\left|\sum_{u\le X}^{*} b_u
                     \left(\frac tu\right)\right|^2
               \ll_{\delta} X^{1+\delta}\sum_u |b_u|^2
```
for each $`\delta>0`$, with stars denoting odd squarefree integers. This is Theorem 1 of *A mean value estimate for real character sums* (1995), in the form used in [Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex#L114-L122). Reciprocity gives either orientation for the fixed residue classes.

For each of the $`3n`$ ordered positions start with its admissible primes up to $`X`$, a set of size at least $`cX/\log X`$ for large $`X`$ with $`c>0`$ independent of the position. On choosing a prime for the next position, keep in every subsequent candidate set only primes with the required Legendre bit and different from those already chosen. For a later set $`U`$, at most $`O_\delta(X^{1+\delta}/|U|)`$ primes $`t`$ give an absolute character sum over $`U`$ greater than $`|U|/3`$, by the large sieve with indicator coefficients. For each remaining $`t`$ at least $`|U|/4`$ members satisfy the desired bit once $`|U|\ge 6`$, allowing for a possible zero symbol. Prescribe the orientation by reciprocity if necessary.

Take $`X=\exp(Cn)`$ with a sufficiently large constant $`C`$, so $`4^{-3n} cX/\log X\ge X^{3/4}`$ for large $`n`$. As long as the quarter-size bound is kept, all sets have size at least $`X^{3/4}`$. With $`\delta=1/8`$, the union of the exceptional sets across all later positions has size $`O(nX^{3/8})`$, less than the size of the current set. Thus the next prime can always be chosen. Increasing the constant for small $`n`$ proves (1). The prime lists can be chosen afresh for each $`n`$.

## 5. Relation to the binary comparison

The low-corank converse in [exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex#L28-L38), applies with coefficient prime 2 and corank zero. With that input, all the nonempty twists have analytic rank zero and finite Sha. The exact formula for them uses the main theorem of the same October 7 preprint separately.

Use the quadratic characters of the $`D_i`$ in [`tame-binary.md`](tame-binary.md) §5, one per triple. These are even, independent, and all nonempty products give the rational rank-zero twists above. Individual primes within a triple can be $`3\bmod4`$. Only the product character needs to be even. Using all three Euler factors per triple preserves the height and dyadic augmentation bounds there, and each factor at the untwisted quadratic character is also a unit at $`\pi=\zeta_p-1`$. Hence the analytic families in that comparison can have all nontrivial rational quadratic twists of known rank zero, with polynomial logarithmic size.

There is still no simultaneous integral arithmetic family for the mixed order-$`p`$ evaluations in this argument. The rational leading-term formula also does not by itself guarantee a $`p`$-unit at each quadratic twist. The residue comparison at such twists needs the extra hypotheses in [`tame-binary.md`](tame-binary.md).

## 6. Rank zero and the two-primary formula over six cyclic fields

There is a simultaneous consequence for actual mixed evaluations. Use the six pairs $`(q_0,p)`$
```math
(37,3),\ (103,3),\ (11,5),\ (41,5),\ (71,5),\ (23,11).
```
For each pair let $`F`$ be the degree-$`p`$ subfield of $`\mathbb Q(\mu_{q_0})`$ and $`\chi`$ a generator of its character group. Use the following inputs from the table and §§1–2 of [`prime-selmer-exact.md`](prime-selmer-exact.md).

* The old bad primes $`2,5,7,17`$ are inert in $`F`$, and the nontrivial summand of $`\operatorname{Sel}_2(E/F)`$ is zero.
* The half-symbol $`C_\chi=\tau(\bar\chi)L(E,\chi,1)/\Omega_E`$ is integral and has norm $`p^2`$ in $`\mathbb Q(\zeta_p)`$, with $`\Omega_E`$ the full real period.

Choose the new primes in §4 inert in **all six fields**. These extra conditions still have positive density in each code class. The six prime conductors are distinct and disjoint from the old support. Each inertia group at a conductor projects onto the full group of that field and trivially onto the other five and the code field. This proves the needed disjointness. One may also impose the trace condition of §4 for coefficient prime 5, since all six conductors are outside $`2N\cdot5`$. Use the same sieve argument. Fix any nonempty subproduct $`D=D_S`$ and let $`\eta`$ be its quadratic character.

**Algebraic part.** The two-torsion of $`E^D`$ identifies canonically with $`E[2]`$. In the common cohomology over $`F`$, the projection $`e`$ away from $`\operatorname{Gal}(F/\mathbb Q)`$-invariants is integral at 2. We have
```math
e\operatorname{Sel}_2(E^D/F)=e\operatorname{Sel}_2(E/F)=0.
```
At old places the local images coincide since $`D`$ is locally a square. Elsewhere away from $`D`$ both are unramified at good odd primes. At $`q\mid D`$ there is just one place over $`q`$, and its entire local $`H^1(F_v,E[2])`$ is invariant. Indeed $`E[2]`$ is rational and the two squareclasses of a uniformizer and a nonsquare unit from $`\mathbb Q_q`$ generate the local squareclasses by odd residue degree. Thus the $`e`$-component satisfies both local conditions there. All the tests commute with $`e`$, giving the equality. The invariant Selmer group is the rational one by restriction and corestriction of odd degree, also on local Kummer conditions. Hence
```math
\dim_{\mathbb F_2}\operatorname{Sel}_2(E^D/F)=2,\qquad
         \operatorname{rank} E^D(F)=0,\qquad
         \mathrm{Ш}(E^D/F)[2^\infty]=0 .                                    \tag{4}
```
The two-primary torsion remains rational because the two-division tower has two-power degree. Odd torsion is absent by the full odd images of $`E`$ and the commutator argument of [`prime-selmer-exact.md`](prime-selmer-exact.md), applied over the abelian extension $`F(\sqrt D)`$ where the twist becomes $`E`$.

**Nonvanishing.** Project the integral modular symbols of $`E`$ at conductor $`q_0\prod_i D_i`$ to $`\chi`$ and the $`n`$ independent quadratic quotients. Use the half sum, identifying $`a`$ with $`-a`$. This is integral since all characters are even and the symbols are integer valued by [`cassels-period-proof.md`](cassels-period-proof.md). Over the resulting elementary abelian two-group all evaluations are congruent to the augmentation modulo 2. The augmentation equals $`C_\chi`$ times the extra factors $`a_q-\chi(q)-\chi(q)^{-1}`$, up to replacing $`\chi`$ by its inverse according to the evaluation convention. Each is a dyadic unit since the traces are even and $`\chi(q)`$ has nontrivial odd order. The same argument works for the omitted Euler factors of the mixed evaluation, replacing $`\chi(q)`$ by $`\chi(q)\eta(q)`$. The Hecke projection formula therefore shows that every primitive mixed half-symbol
```math
C_{\chi^a\eta}=
               \frac{\tau(\overline{\chi^a\eta})L(E,\chi^a\eta,1)}
                         {\Omega_E},\qquad 1\le a<p
```
is a unit at every dyadic place. Integrality at all primes follows directly from the half sum at its primitive conductor. Combined with the rational rank-zero input of §5 this proves analytic rank zero over $`F`$.

**Leading term.** For these rank-zero curves write $`\mathcal B_K`$ for the central value over $`K`$, multiplied by the square of the torsion order and divided by the period and the finite component product, with the period including the inverse square root of the absolute discriminant. Then
```math
\frac{\mathcal B_F}{\mathcal B_{\mathbb Q}}
                 =\prod_{a=1}^{p-1} C_{\chi^a\eta}
                 =N_{\mathbb Q(\zeta_p)/\mathbb Q}(C_{\chi\eta})
                 \in\mathbb Z_{>0}\quad\text{is odd}.                  \tag{5}
```
Indeed every bad prime of $`E^D`$ is inert. At the old primes the order-two components are rational. At a new prime the ramified twist has type $`I_0^*`$ with all four geometric components rational by the three split roots of the auxiliary cubic. Equivalently the three nonzero rational two-torsion sections inject with the identity into the component group there since the connected reduction is additive at an odd prime. Thus the component and torsion ratios are one. The minimal differential stays minimal over $`F`$, and the period ratio is
```math
\frac{(\Omega_E/\sqrt D)^{p-1}}{q_0^{(p-1)/2}}
                   =\frac{\Omega_E^{p-1}}{(q_0 D)^{(p-1)/2}} .
```
Here the real twist scaling uses the positive $`D`$ locally square at the old places, with the twist equation minimal at the new odd primes. The conductor-discriminant formula gives the power of $`q_0`$. Pair the even inverse characters in Artin factorization, using that paired Gauss sums multiply to $`q_0D`$, to obtain (5). Positivity follows by complex conjugate pairing. By the rational two-primary input and (4) this gives the exact two-primary comparison
```math
v_2(\mathcal B_F)=0=v_2(\#\mathrm{Ш}(E^D/F)[2^\infty]).
```
No odd-primary equality over $`F`$ is used or asserted here.

## 7. Six quadratic forms on the primitive relative factors

For each of the six pairs write $`c_\eta=C_{\chi\eta}`$ at the primitive conductor, including $`c_0=C_\chi`$ for the trivial quadratic character. There are positive odd integers $`m_F(\eta)`$ with
```math
m_F(0)=p,\qquad
   m_F(\eta)^2=N_{\mathbb Q(\zeta_p)/\mathbb Q}(c_\eta)
                  =\mathcal B_F/\mathcal B_{\mathbb Q}\quad(\eta\ne0).
```
The bit
```math
f_F(\eta)=\frac{m_F(\eta)^2-1}{8}\bmod 2          \tag{6}
```
is a polynomial of degree at most two in the binary coordinates of the quadratic twist. Since $`p=3,5,11`$ are all $`\pm3\bmod8`$, each $`f_F(0)=1`$. The assertions about the symbols need no leading-term conjecture.

To prove this put $`K=\mathbb Q(\zeta_p)`$, $`K^+=\mathbb Q(\zeta_p+\zeta_p^{-1})`$. The Fricke symmetry of [`symbols.md`](symbols.md) for the positive root number of $`E`$ gives
```math
c_\eta=(\chi\eta)(N)\overline{c_\eta}.
```
Indeed substitute $`a\mapsto-(Na)^{-1}`$ in the even half sum at the primitive conductor. As $`\eta(N)=1`$, there is a **single** $`p`$-th root of unity $`z`$ with $`z^2\chi(N)=1`$ such that $`z c_\eta`$ is real for every $`\eta`$. Take $`m_F(\eta)=|N_{K^+/\mathbb Q}(z c_\eta)|`$.

Write $`X`$ for the imprimitive half-symbol of §6 in $`O_K[H_n]`$, $`H_n=\mathbb F_2^n`$, with evaluations $`x_\eta`$ at all quadratic characters. The omitted Euler factors are real, so every evaluation of $`zX`$ is real. Fourier inversion makes each coefficient real as well. Therefore
```math
R=\prod_{\sigma:K^+\hookrightarrow\mathbb R}
                                  \sigma(zX)\ \in\mathbb Z[H_n].
```
Here the product is in the group ring and the embeddings act on the coefficients. Its evaluations are odd integers. In binary coordinates $`t_i`$ we have
```math
R(t)\equiv R(0)+2L(t)+4Q(t)\pmod8
```
for an integer linear form $`L`$ and a quadratic $`Q`$, since each group element evaluates to a product of $`1-2t_i`$. The difference of the bits $`(R(t)^2-1)/8`$ and $`(R(0)^2-1)/8`$ is
```math
\frac{L(t)^2+R(0)L(t)}2+R(0)Q(t)\pmod2 .
```
After using $`t_i^2=t_i`$ the numerator in the first fraction has even coefficients, so this is a binary quadratic.

The bit $`(b^2-1)/8\bmod2`$ is additive on products of odd integers and insensitive to sign. To pass from $`R(t)`$ to $`m_F(\eta)`$ it remains to remove the norms of the omitted Euler factors. The factor at a new prime $`q`$ depends on just two binary linear functions. The first indicates whether the triple containing $`q`$ is present in $`D`$, in which case the correction is one. If it is absent the second gives the sign $`\eta(q)`$, by evaluating the product from all the other triples. The factor then equals $`a_q-\eta(q)(\chi(q)+\bar\chi(q))`$. Its real-field norm is odd by §6. Every bit function of two binary linear functions has degree at most two, so these corrections preserve the degree bound. This proves (6).

**Simultaneous consequences.** For $`n>12`$ there is a subspace of dimension at least $`\lceil(n-12)/7\rceil`$ on which every $`f_F`$ equals one. Indeed the six quadratics $`f_F+1`$ vanish at zero. Given a common zero subspace of dimension $`s`$, intersect its orthogonals for their six polar forms. This has codimension at most $`6s`$ and contains the subspace. The quadratics descend to the quotient by that subspace, of dimension at least $`n-7s`$. If this last number exceeds 12, Chevalley–Warning supplies a nonzero common zero and hence an extension of the subspace.

There is also a version with **pairwise coprime discriminants** and all six signs $`\eta(q_0)=1`$. For $`r`$ new generators take $`n=3r^2+16r`$ triples. After choosing $`s`$ generators, work in $`6s+19`$ fresh coordinates. Impose the $`6s`$ linear polar equations against the preceding generators, six linear equations for the signs at the conductors $`q_0`$, and the six quadratics $`f_F+1`$. The sum of degrees is at most $`6s+18`$, so a nonzero solution exists. The supports are disjoint and the indicated coordinate counts sum to $`n`$. Thus the new generators can be chosen with total logarithmic conductor $`O(r^4)`$. In every nonempty subproduct and every one of the six fields,
```math
m_F(\eta)\equiv\pm3\bmod8,\qquad
              \mathcal B_F/\mathcal B_{\mathbb Q}\equiv9\bmod16.       \tag{7}
```

**Arithmetic meaning in the three quintic fields.** An odd integer congruent to $`\pm3\bmod8`$ has a prime divisor $`\ell\equiv\pm3\bmod8`$ of odd valuation, by the multiplicativity of the bit in (6). For $`p=5`$ the real field is $`\mathbb Q(\sqrt5)`$, so such a prime in the norm $`m_F(\eta)`$ is either $`5`$ or split, $`\ell\equiv\pm1\bmod5`$. At a split prime the two valuations in the real field have different parity. The primitive mixed ideal $`(c_\eta)`$ in $`K`$ is then not invariant under $`\operatorname{Gal}(K/\mathbb Q)`$, since $`c_\eta`$ agrees with the real integer $`z c_\eta`$ up to a unit.

At $`5`$ put $`\pi=\zeta_5-1`$. Reducing the half sum modulo $`\pi`$ drops $`\chi`$ and gives
```math
c_\eta\equiv (a_{q_0}-2\eta(q_0))C_\eta\pmod\pi .
```
The extra factor is nonzero modulo 5 for all three conductors with $`\eta(q_0)=1`$, by the traces $`-4,-2,0`$ at $`11,41,71`$. The positive quadratic Gauss sum gives $`C_\eta=L(E^D,1)/\Omega_{E^D}`$, and the rational component and torsion factors are powers of two. With the rational rank-zero formula, divisibility of $`m_F(\eta)`$ by 5 is therefore equivalent to $`5\mid\#\mathrm{Ш}(E^D/\mathbb Q)`$.

In particular, for every nonempty subproduct of the coprime family, either $`5\mid\#\mathrm{Ш}(E^D/\mathbb Q)`$ or **each of the three quintic fields** gives a noninvariant mixed ideal and a relative analytic factor divisible by $`\ell^2`$ with $`\ell\equiv\pm1\bmod5,\ \ell\equiv\pm3\bmod8`$. The primes can differ between the fields. This gives no odd-primary lower bound on Sha over a quintic field.

## 8. Any fixed dyadic precision

For each fixed $`h\ge3`$ and $`r\ge1`$ there are $`r`$ pairwise coprime discriminants as above with every sign $`\eta(q_0)=1`$ and
```math
m_F(\eta)\equiv\pm p\bmod2^h                  \tag{8}
```
for every subproduct and all six fields. The total logarithmic conductor is $`O_h(r^{2^{h-1}})`$. The choice of sign in (8) may depend on both arguments.

Indeed put $`B_h=2^{h-2}`$. The desired conditions follow from the simultaneous vanishing at $`\eta`$ of a fixed number, depending on $`h`$, of binary polynomials of degree at most $`B_h`$ vanishing at zero. First impose $`R(\eta)\equiv R(0)\bmod2^h`$ for each field. The difference is twice an integer sum of linear bits. For an integer sum of bit functions of degree at most $`b`$, its $`j`$-th binary digit modulo $`2^{j+1}`$ has degree at most $`b2^j`$. In fact replace the weights by their nonnegative residues, and extract the coefficient of $`z^{2^j}`$ modulo 2 in
```math
\prod_i(1+u_i((1+z)^{w_i}-1))
```
for bit functions $`u_i`$ and integer weights $`w_i`$. On evaluation the product is $`(1+z)^{\sum_i w_i u_i}`$, so the formula follows by binary expansion. For $`R`$ one needs digits only through $`j=h-2`$.

For the omitted Euler norms use the cyclic group of odd residues modulo $`2^h`$ up to signs, generated by 5 of order $`2^{h-2}`$. Express each correction in powers of 5. Its exponent is a linear combination of indicators of the four possible pairs of bits in §7, each indicator of degree at most two. To keep the product unchanged up to sign, impose that the exponent sum minus its value at zero vanish modulo $`2^{h-2}`$. Digits through $`j=h-3`$ have degree at most $`2\cdot2^{h-3}=B_h`$. Include also the linear sign tests at the six conductors.

Suppose the resulting $`L`$ polynomials vanish on the span of $`s`$ chosen disjoint vectors $`v_i`$. For a vector $`v`$ on fresh coordinates impose that each polynomial vanish at $`v+\sum t_i v_i`$ for all binary $`t_i`$. Take the squarefree coefficients in the $`t_i`$ after reduction by $`t_i^2=t_i`$. The coefficients of degree $`B_h`$ are constant in $`v`$ and already zero. Thus the sum of the degrees of the remaining equations in $`v`$ is at most
```math
L B_h \sum_{i=0}^{B_h-1}\binom{s}{i}.
```
One more fresh coordinate than this bound suffices by Chevalley–Warning. Summing over $`s<r`$ costs $`O_h(r^{B_h})`$ triples, proving the asserted logarithmic bound by §4. Disjoint support again gives pairwise coprimality.

For example take $`2^h>22`$. At each $`p\in\{3,5,11\}`$ the trace at each corresponding conductor satisfies $`a_{q_0}-2\not\equiv0\bmod p`$. The same reduction as in §7 shows that if the rational Sha order is prime to $`p`$, then every field of that degree has
```math
\mathcal B_F/\mathcal B_{\mathbb Q}
                                  \ge (2^h-p)^2 .
```
Indeed $`m_F=p`$ is excluded and (8) gives the bound. Thus in every nonempty subproduct either the rational Sha order is divisible by $`165^2`$, using finiteness and the Cassels pairing, or some relative factor is at least $`(2^h-11)^2`$. This is a disjunction for families chosen at a given precision. Taking $`h`$ to infinity changes the family and gives no equality for a fixed base curve.

## 9. A conditional all-prime comparison and an equality case

Use the proposed integral Kato comparisons of [`prime-selmer.md`](prime-selmer.md), [`prime-selmer-local.md`](prime-selmer-local.md), [`prime-selmer-fields.md`](prime-selmer-fields.md) and [`prime-selmer-exact.md`](prime-selmer-exact.md), including the integral period and specialization arguments there. This section adds that input to the exact rational rank-zero formula. Choose the new primes outside $`2,3,5,7,11,17`$ and all six conductors. As in §§7–8 require $`\eta(q_0)=1`$ at all six conductors. Fix one field $`F`$, one nonempty subproduct $`D`$, and put $`A=E^D`$, $`m=m_F(\eta)`$.

**Proposed result.** The full group $`\mathrm{Ш}(A/F)`$ is finite, restriction on $`\mathrm{Ш}(A/\mathbb Q)`$ is injective, and
```math
\frac{\#\mathrm{Ш}(A/F)}{\#\mathrm{Ш}(A/\mathbb Q)}=j^2,\qquad
             j\in\mathbb Z_{>0},\qquad j\mid m,\qquad
       \dim_{\mathbb F_p}\mathrm{Ш}(A/\mathbb Q)[p]\le 2v_p(j).             \tag{9}
```
If $`m=p`$, then $`j=p`$ and the exact rank-zero leading-term formula holds over $`F`$. In (8) with $`2^h>22`$ each field therefore satisfies the following alternative. Either the exact formula holds with $`j=m=p`$, or the relative analytic factor is at least $`(2^h-p)^2`$. Large factors can also satisfy the exact formula.

### Character values and image

At every odd coefficient prime $`\ell`$, the image on $`T_\ell A`$ is full. Indeed the original image is full by the same input as for [`prime-selmer-exact.md`](prime-selmer-exact.md). Quadratic twisting preserves the commutators, which contain the elementary transvections by conjugation by a diagonal sign and invertibility of two. These generate $`\mathrm{SL}_2(\mathbb Z_\ell)`$, and the determinant is the cyclotomic character. In particular $`A(F)[\ell]=0`$. All geometric component numbers are powers of two.

For each nontrivial character $`\psi`$ of $`F`$ set
```math
\Theta_\psi=\frac{\tau(\bar\psi)L(A,\psi,1)}{\omega_A}
                    =2\psi(D)\eta(q_0) C_{\psi\eta}.
```
Here $`\omega_A=\Omega_E/(2\sqrt D)`$. The equality uses the primitive twist at coprime conductors, $`\tau(\eta)=\sqrt D`$, and
$`\tau(\bar\psi\eta)=\bar\psi(D)\eta(q_0)\tau(\bar\psi)\tau(\eta)`$.
Hence all values are nonzero and their product has valuation $`2v_\ell(m)`$ for every odd $`\ell`$. In particular $`v_\pi(\Theta_\chi)=2v_p(m)`$ with $`v_\pi(\zeta_p-1)=1`$ by total ramification and residue degree one.

### The coefficient prime $`p=[F:\mathbb Q]`$

At $`p`$ the twist has good or multiplicative reduction. At $`q_0`$ it has good reduction and the same point count as $`E`$, prime to $`p`$ since $`\eta(q_0)=1`$ and the table gives $`a_{q_0}-2\ne0\bmod p`$. Apply [`prime-selmer-fields.md`](prime-selmer-fields.md) §1 to $`A`$ at the first cyclic layer. The nonconstant character lattice is the kernel of the regular lattice mapping to the trivial lattice by augmentation. In particular the local comparison at $`p`$ uses the unramified extension cut out by the local character, of degree one or $`p`$, with the integral lifting argument of that note. No integral averaging by $`p`$ is made. The control of the local kernel at $`q_0`$ uses the absence of $`p`$-torsion, and at the new bad primes the extension is unramified and the lattice sequence splits on inertia. The bound there gives
```math
\#\ker\big(\operatorname{Cor}:\operatorname{Sel}_{p^\infty}(A/F)
               \longrightarrow\operatorname{Sel}_{p^\infty}(A/\mathbb Q)\big)
                          \le p^{2v_p(m)} .
```
Both ranks are zero by (4). Thus these groups are precisely the corresponding primary Sha groups. The right-hand group of the map is finite by the rational input, so the left-hand group is finite. Restriction is injective by $`A(F)[p]=0`$ and inflation–restriction. Since the image of corestriction has size at most the base order, the relative $`p`$-valuation is between zero and $`2v_p(m)`$.

### All other odd primes

Fix $`\ell\ne p`$ odd. Restriction identifies the base $`\ell`$-primary Sha with the invariants, since corestriction and restriction compose in either order as multiplication by $`p`$ on the base and the group norm over $`F`$. Work over the unramified coefficient ring $`\mathcal O=\mathbb Z_\ell[\zeta_p]`$ splitting the characters. The rank-zero discrete Selmer group over $`F`$ is its $`\ell`$-primary Sha. Each nonconstant eigensummand after scalar extension injects into the twisted group in the Kato bound, exactly as in [`prime-selmer-exact.md`](prime-selmer-exact.md) §4. Global descent and the local averages at $`\ell`$ are integral since the extension degrees divide $`p`$, a unit. At places away from $`\ell`$ the local classes on the divisible coefficients are zero and descend to zero. The bound for this summand is the local valuation of $`\Theta_\psi`$ for the corresponding character, allowing inversion as in the cited convention.

For $`\ell\nmid Dq_0`$ use the good or multiplicative case of [`prime-selmer-local.md`](prime-selmer-local.md). The other two cases need care.

* At $`\ell=q_0`$, the character cuts out a totally tamely ramified extension of degree $`p\le(q_0-1)/2`$, and $`A`$ has good reduction. The last local calculation of [`prime-selmer-exact.md`](prime-selmer-exact.md) §4 applies. In particular the formal logarithm is invertible on the maximal ideal because $`p<q_0-1`$ here. Residual twisted invariants vanish by injective reduction on $`q_0`$-torsion and the nontrivial character on inertia. A formal point with logarithm $`\tau(\bar\psi)`$ in the local character field cancels the denominator in the de Rham coordinate. The trace gives $`p`$ times $`\Theta_\psi`$ up to a unit. The same index argument gives the length bound by $`v_{q_0}(\Theta_\psi)`$, even when that value is not a unit.
* At $`\ell\mid D`$ the reduction is additive. We give the extension of the additive argument of [`prime-selmer-local.md`](prime-selmer-local.md), whose stated additive case assumes a character of coefficient-prime-power order. Here the character has order $`p\ne\ell`$ and is unramified. Write $`K_\ell`$ for its local field, unramified of degree one or $`p`$. In our case $`A(K_\ell)[\ell]=0`$. Indeed $`K_\ell(\sqrt D)/K_\ell`$ has ramification degree two, strictly smaller than $`\ell-1`$. The original curve has good reduction there and its formal logarithm is injective on the maximal ideal, so reduction is injective on $`\ell`$-torsion. A point from the twist would reduce to a point fixed and negated by the ramified quadratic involution, hence to zero. This proves the assertion. Consequently the residual twisted invariants are zero even after restriction to $`K_\ell`$. The pro-$`\ell`$ fixed-vector argument in §2 of that note now gives vanishing of the local Iwasawa term in the same way as for the trivial residual character. This is the step where the original additive restriction on character order was used.

  For clarity, the rest of that local computation uses the full additive point quotient. The geometric component number is four. Over $`K_\ell`$ the formal logarithm lattice is $`\ell\mathcal O_{K_\ell}`$, and the quotient in the completed point group is the additive residue field. Its character part after tensoring has length one over $`\mathcal O`$ by an unramified normal basis. There is no local torsion loss, and the order of the local Galois group is an $`\ell`$-unit, so the twisted norm is onto invariants. The finite logarithm lattice on the character line is therefore a unit times the integral unramified line, with the initial factor $`\ell`$ cancelled by the additive quotient. The additive Euler factor is one and the Gauss sum of conductor $`q_0`$ is an $`\ell`$-unit. Thus the evaluation of §4 of that note has valuation $`v_\ell(\Theta_\psi)`$ as required.

The lengths of all nonconstant eigensummands are finite and sum to at most $`2v_\ell(m)`$. Since the coefficient extension is unramified, the length of the scalar-extended finite group equals its original $`\mathbb Z_\ell`$-length. This proves the desired upper bound at every odd $`\ell\ne p`$. Together with (4), the rational finiteness and the finite set of prime divisors of $`m`$, this proves full finiteness and relative divisibility by $`m^2`$. Both orders are squares by the perfect alternating Cassels–Tate pairing, giving $`j\mid m`$.

### Lower bound and equality

Put $`X=\mathrm{Ш}(A/\mathbb Q)[p^\infty]`$ and $`Y=\mathrm{Ш}(A/F)[p^\infty]`$, identifying $`X`$ with its restriction. By adjunction for the Cassels–Tate pairings, the pairing on $`X`$ induced from $`Y`$ is $`p`$ times the original perfect pairing. Its radical is exactly $`X[p]`$, since a vector $`x`$ is in that radical precisely when $`px`$ is orthogonal to all of $`X`$ under the original pairing. Thus $`X[p]\subseteq X^\perp`$ in $`Y`$. Perfection on $`Y`$ gives $`\#X^\perp=\#Y/\#X`$, proving the last inequality of (9).

If $`p\mid m`$, the reduction argument of §7 works in every one of the six fields because $`\eta(q_0)=1`$ and $`a_{q_0}-2`$ is a unit at $`p`$. It gives $`X\ne0`$. A nonzero finite abelian $`p`$-group with a perfect alternating pairing has at least two independent elements of order $`p`$, so $`p\mid j`$. In particular $`m=p`$ forces $`j=p`$. Equation (5) and the rational exact formula then give the full leading-term identity over $`F`$. The conditional alternative at the start of this section follows from (8).

The companion calculation is in [`tame-triples.py`](../checks/tame-triples.py).
