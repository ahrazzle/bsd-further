# Odd prime divisors of the relative CM indices at 389

Use $`E,K,H_a,\sigma_a,c,Y_a`$ from [`dyadic-tower.md`](dyadic-tower.md) and the indices $`J_a,s_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md). Thus $`K=\mathbb Q(i)`$, $`N=389`$, $`D=2^{a-1}`$, $`\Gamma_a=\operatorname{Gal}(H_a/K)=\langle\sigma_a\rangle`$ has order $`D`$, and $`\epsilon_a=\sigma_a^{D/2}`$. Put
```math
I'_a=[\ker(1+\epsilon_a:E(H_a)\to E(H_a)):
                          \mathbb Z[\Gamma_a](1-\epsilon_a)Y_a].
```
The preceding notes give $`J_a^2=(I'_a)_{\rm odd}`$ and $`s_a\mid J_a`$. The proof here concerns the point index $`I'_a`$ and uses no leading-term formula.

**Claim.** For each fixed odd prime $`\ell`$, all primitive character components of $`Y_a`$ are nonzero modulo $`\ell`$ for all sufficiently large $`a`$. Thus $`\ell\nmid J_a`$ in this range. More uniformly, if $`\ell\mid J_a`$ and $`a`$ is large, put $`k=v_2(\ell^2-1)`$. Then
```math
a\ll \ell^4\log \ell,\qquad
                 \log a\ll k\,2^k.                               \tag{1}
```
The constants are independent of both variables. In particular every bounded set of values of $`v_2(\ell^2-1)`$ is excluded eventually, even for varying primes. The single-prime assertion needs less than the uniform statements.

We use supersingular uniformization by definite quaternions and strong approximation for the norm-one group away from the split place two. For the quantitative graph estimate we use Jacquet–Langlands and Deligne's temperedness theorem for holomorphic forms of weight two. We also use the two-component description of the special fiber of $`X_0(Nr)`$ at $`r`$ and Ihara's lemma for the two degeneracy maps to $`X_0(N)`$. For clarity we give the particular kernel argument via Serre's congruence subgroup theorem below. The varying-prime bound uses the unconditional least-prime Chebotarev theorem of Lagarias–Montgomery–Odlyzko.

## 1. A short relation from a failed character

Write $`\sigma=\sigma_a`$. The new part over the rationals of $`E(H_a)`$ is one copy of $`\mathbb Q[x]/(x^{D/2}+1)`$ by the rank calculation in the tower note. At an odd $`\ell`$ the order $`\mathbb Z_\ell[x]/(x^{D/2}+1)`$ is étale, so the completed new lattice has rank one over every factor. Projection to the new part is integral there. If $`\ell\mid I'_a`$, then for some primitive $`D`$-th root $`\zeta\in\overline{\mathbb F}_\ell`$,
```math
\sum_{j=0}^{D-1}\zeta^j\sigma^j Y_a=0
             \quad\text{in } E(H_a)\otimes\overline{\mathbb F}_\ell .       \tag{2}
```
This is exactly failure to generate one factor modulo its maximal ideal, since $`1-\epsilon_a`$ acts by two on the new part. The relation holds also with $`\zeta^{-1}`$, by $`cY_a=-\sigma Y_a`$ and $`c\sigma c=\sigma^{-1}`$.

Assume $`a-1>k`$, put $`n=a-k,\ M=2^k,\ L=D/M`$, and put $`\xi=\zeta^L`$. We have $`k\ge3`$, and
```math
[\mathbb F_\ell(\xi):\mathbb F_\ell]=2,\qquad
     [\mathbb F_\ell(\zeta):\mathbb F_\ell(\xi)]=L .
```
Indeed $`\ell\equiv\pm1+2^{k-1}\bmod 2^k`$ and $`v_2(\ell^{2^j}-1)=k+j-1`$ for $`j\ge1`$. Thus $`1,\zeta,\ldots,\zeta^{L-1}`$ are linearly independent over $`\mathbb F_\ell(\xi)`$. Group (2) in residue classes modulo $`L`$, and translate the resulting relations by rotations. For every $`g\in\Gamma_a`$ we obtain
```math
\sum_{j=0}^{M-1}\xi^{\pm j}\sigma^{jL}gY_a=0
                   \quad\text{in }E(H_a)\otimes\mathbb F_{\ell^2}.          \tag{3}
```
The size of this block depends only on the two-part of $`\ell^2-1`$.

## 2. Reduction and the labeled descendants

Let $`r\ge5`$ be a rational prime inert in $`K`$, distinct from $`\ell`$ and $`N`$. It splits completely over $`K`$ in $`H_a`$ since the prime ideal in $`K`$ is rational principal. The residue field is $`\mathbb F_{r^2}`$. Denote by $`\mathcal S_r`$ the supersingular pairs in characteristic $`r`$ with cyclic subgroup of order $`N`$, up to geometric isomorphism. They all have field of moduli contained in $`\mathbb F_{r^2}`$. Indeed multiplication by $`r`$ on a supersingular elliptic curve is purely inseparable of degree $`r^2`$, hence factors through the square of Frobenius by an isomorphism, and preserves the subgroup. There are $`O_N(r)`$ such pairs by the supersingular mass formula. The modular parametrization $`\phi:X_0(N)\to E`$ extends at $`r`$ by good reduction and the Néron mapping property. Use the functions on $`\mathcal S_r`$
```math
f_0(s)=\phi(s)\in E(\mathbb F_{r^2}),\qquad
         f(s)=f_0(s)\bmod\ell E(\mathbb F_{r^2}).
```
The Hecke correspondence gives $`T_2 f=-2 f`$ with all three subgroups counted, since $`a_2=-2`$ and the image of infinity is zero.

Choose a reduction of the CM pair at conductor one, using potential good reduction of its source and the comparison on prime-to-$`r`$ torsion. This gives a supersingular vertex and a frame of its $`2`$-adic Tate module from the lattice $`\overline{\mathfrak n}_0^{-1}`$ of the tower note, with local basis $`1,i`$. Put
```math
G=\mathrm{PGL}_2(\mathbb Q_2),\quad U=\mathrm{PGL}_2(\mathbb Z_2),
   \quad U_k=\ker(U\to\mathrm{PGL}_2(\mathbb Z/2^k)),\quad
   g_b=\begin{pmatrix}1&0\\0&2^b\end{pmatrix}.
```
Write $`\mathscr X=\Lambda\backslash G`$ for the framed supersingular quotient, with base frame $`x`$. Here $`\Lambda`$ consists of the projective quasi-endomorphisms of the reduced source invertible away from two and preserving the cyclic level there. Then $`\mathscr X/U=\mathcal S_r`$. In quaternionic terms this is the definite algebra ramified at $`r,\infty`$, maximal level away from $`2,N`$ and Eichler level at $`N`$. The usual adelic description reduces to a single quotient at two by strong approximation for the norm-one group and the norm map, since the level subgroups away from two have all unit norms and $`\mathbb Q`$ has class number one. Its vertex stabilizers have bounded order, being projective automorphism groups of pairs. Equivalently a lattice at two gives the quotient of the base curve by the corresponding subgroup of $`2`$-power torsion, with its induced level.

For $`s\in2\mathbb Z_2`$ write
```math
t(s)=\begin{pmatrix}1&-s\\s&1\end{pmatrix},\qquad
 u(j)=\begin{pmatrix}1&0\\j&1\end{pmatrix}.
```
The reductions of the CM orbit at depth $`a`$ are precisely the vertices $`x t(s)g_a U`$ with their class labels. In fact the analytic lattice $`\mathbb Z+2^a\tau\mathbb Z`$ has completion $`\mathbb Z_2+2^ai\mathbb Z_2`$ and equals the base lattice away from two. For a class represented at two by $`1+si`$, it is replaced locally by its product with $`1+si`$. If $`\mathcal L`$ is this new sublattice of the base lattice $`\mathcal L_0`$, then the quotient by $`2^{-a}\mathcal L/\mathcal L_0`$ is the required source, by multiplying by $`2^a`$. This transports the fixed subgroup at $`N`$ to the required one since $`2^a`$ is prime to $`N`$. Reduction preserves the subgroups. The parametrization by even $`s\bmod 2^a`$ and its group law are those of §1 of the tower note.

For $`n\ge k`$, the generator $`\sigma^L`$ has parameter $`2^n b`$ with $`b`$ odd, since $`v_2(s(\sigma))=1`$ and each doubling raises the valuation by one. Its $`j`$-th power has parameter $`2^nbj\bmod 2^{n+k}`$ by the group law. Conjugating its matrix by $`g_n^{-1}`$ on the left and $`g_n`$ on the right therefore gives $`u(bj)\bmod U_k`$. Since $`U_k`$ fixes all vertices at distance at most $`k`$ from the standard one, (3) gives
```math
\mathcal F_\pm(y)=
            \sum_{j\bmod M}\xi^{\pm j} f(y\,u(bj)g_k U)=0
              \qquad (y=x t(s)g_n,\ s\in 2\mathbb Z_2).              \tag{4}
```
Here $`f`$ takes values in the indicated finite vector space, extended to $`\mathbb F_{\ell^2}`$. The functions $`\mathcal F_\pm`$ are right $`U_k`$-invariant on $`\mathscr X`$.

## 3. Passing the relations to every frame of the required determinant

Write $`\delta:G\to\mathbb Q_2^\times/\mathbb Q_2^{\times2}`$ for the determinant and $`G^+=\ker\delta`$. The image of $`t(s)`$ for $`s`$ even consists of the two unit classes $`1,5`$, according as $`s=0,2\bmod4`$. For either class $`\nu`$, (4) holds on
```math
x\{t(s):\delta(t(s))=\nu\} U_k g_n .
```
To see this, factor a matrix of $`U_k`$ projectively as $`t(s')b'`$ with $`s'\in 2^k\mathbb Z_2`$ and $`b'`$ upper triangular in $`U_k`$, using the ratio of its lower left and upper left entries. The factor $`t(s')`$ preserves the chosen part of the torus. The factor $`g_n^{-1}b'g_n`$ is still in $`U_k`$.

We record a uniform estimate for these translates. There is a constant $`C`$ independent of $`a,r,\ell`$ such that if
```math
a\ge C+50k,\qquad r\le 2^{a/4},                 \tag{5}
```
then (4) holds at **every** $`y=x h`$ with $`\delta(h)=\nu\,2^n`$ modulo squares, for either $`\nu=1,5`$.

Give $`\mathscr X`$ invariant probability measure. Put $`I=[U:U_k]\le 2^{3k}`$. Every nonempty $`U_k`$-coset in $`\mathscr X`$ has measure $`\gg_N 1/(r I)`$ by the vertex count and bounded stabilizers. The $`G^+`$-invariant functions are functions on the determinant classes modulo $`\delta(\Lambda)`$. The representation on their orthogonal complement is tempered. Indeed the compact adelic realization above has trivial infinite type on the definite quaternion algebra modulo its center. Its non-character constituents transfer under Jacquet–Langlands to cuspidal forms of weight two, tempered at two by Deligne, including the local newform description at ramified level. The character constituents factor through reduced norm and hence determinant modulo squares on $`G`$.

For right $`U_k`$-invariant vectors on the tempered part, a matrix coefficient of $`g_n`$ is bounded by the product of their norms times
```math
I^2(n+1)2^{-n/2}.
```
Indeed with normalized subgroup averages $`e_V`$, the positive measure $`e_{U_k}*\delta_{g_n}*e_{U_k}`$ is bounded by $`I^2 e_U*\delta_{g_n}*e_U`$. On the regular representation the same norm inequality follows by applying both convolution operators to absolute values. The spherical average in the latter operator has norm at most $`(n+1)2^{-n/2}`$ on the three-regular tree, by the radial recurrence and the adjacency spectrum $`[-2\sqrt2,2\sqrt2]`$. On the tempered part the bound follows by weak containment in the regular representation.

Take a source $`U_k`$-coset in the chosen torus thickening and a target $`U_k`$-coset with the indicated determinant. If their measures are $`v,w`$, the determinant part of the intersection correlation under $`g_n`$ is at least $`vw`$. Indeed the two cosets project onto corresponding single determinant components. The relative error is at most
```math
I^2(n+1)2^{-n/2}/\sqrt{vw}
                \ll_N r I^3(n+1)2^{-n/2}<1
```
under (5), increasing $`C`$ if needed. Thus every such target is hit. This proves the estimate without requiring mixing between determinant components.

Now fix $`y=xh`$ of either indicated class. Replacing $`y`$ by $`y\operatorname{diag}(1,u)`$ with $`u\equiv1\bmod4`$ keeps it in the union and replaces $`bj`$ in (4) by $`ubj`$. Since both signs in (4) occur, all odd Fourier frequencies of $`j\mapsto f(y u(j)g_k U)`$ vanish. Fourier inversion is valid in $`\mathbb F_{\ell^2}`$, since $`M`$ is prime to $`\ell`$. Thus the values at $`j`$ and $`j+M/2`$ agree.

These vertices are the two children of a common parent, in the $`M`$ descendants labeled by the lines $`(1,j)\bmod 2^k`$ with a specified backward edge excluded. The conclusion holds for every sibling pair at every vertex of the corresponding parity of the tree. Indeed extend the path backwards to length $`k`$, and choose a frame taking the standard sibling pair to the desired one. A right diagonal unit matrix fixes the standard unordered pair labeled $`0,M/2`$, so one can arrange the determinant unit class as required. The determinant valuation parity is fixed by the initial vertex. Equality on each distance-two pair implies that $`f`$ is constant on the endpoint parity class. By $`T_2 f=-2 f`$ and $`\ell`$ odd, $`f`$ is constant on the other class as well.

The two constants agree. In fact $`\Lambda`$ contains an element of odd determinant valuation. Take a rational quaternion of norm two by the reduced norm theorem, and multiply it by a rational norm-one element so as to lie in the chosen level subgroups at all finite places away from two. This is possible by strong approximation, since those subgroups have all unit norms. This deals also with $`\ell=5`$, for which the adjacency eigenvalue alone would permit alternating constants.

## 4. A supersingular witness whenever there is local torsion

We claim
```math
E(\mathbb F_{r^2})[\ell]\ne0
                      \quad\Longrightarrow\quad f\text{ is nonconstant}.   \tag{6}
```
First recall the injectivity in characteristic zero of
```math
E[\ell]\oplus E[\ell]\ \longrightarrow\ J_0(Nr)[\ell],
      \qquad (P,Q)\longmapsto\alpha^*\phi^*P+\beta^*\phi^*Q ,
```
where $`\alpha,\beta`$ are the two degeneracy maps and we identify the elliptic curve with its dual. The map $`\phi^*`$ is injective since the quotient is optimal. The usual Ihara kernel is Eisenstein, while $`E[\ell]`$ is irreducible.

Here is the group argument for this application of Ihara's lemma. Over $`\mathbb C`$ identify $`\ell`$-torsion line bundles on a compact modular curve with characters to $`\mathbb F_\ell`$ of the corresponding modular group killing cusp and elliptic stabilizers. A kernel relation says that the first character and the negative second character agree on the common edge group $`\Gamma_0(Nr)`$ after conjugating the second vertex group by $`\operatorname{diag}(r,1)`$ in the change of variable $`z\mapsto rz`$. Thus they glue to a character of
```math
\{g\in\mathrm{SL}_2(\mathbb Z[1/r]):g_{21}\equiv0\bmod N\}.
```
Indeed this group has the single edge as quotient of the $`r`$-adic tree by density in $`\mathrm{SL}_2(\mathbb Q_r)`$, hence is the amalgam of the two vertex groups over their intersection. Serre's congruence subgroup theorem for $`\mathrm{SL}_2(\mathbb Z[1/r])`$ implies that the character factors through a congruence quotient. The closure away from $`r`$ has full $`\mathrm{SL}_2(\mathbb Z_q)`$ factors except at $`q=N`$, where it is upper triangular modulo $`N`$, by strong approximation. Powers of the upper and lower cusp unipotents with respective steps $`1,N`$ are dense in their corresponding products away from $`r`$. Thus all full factors are killed. At $`N`$ the two unipotent subgroups kill the kernel of the diagonal character modulo $`N`$, by elementary elimination, including diagonal units $`1\bmod N`$. Only a character of the cyclic group $`\mathbb F_N^\times`$ remains. Each projection of the geometric kernel on the elliptic factors therefore has dimension at most one. The projections are Galois stable, so both vanish by irreducibility.

Let $`F`$ denote $`r`$-power Frobenius on the good reductions. A nonzero fixed point of $`F^2`$ on $`E[\ell]`$ implies a nonzero fixed point of $`(F^2)^*`$ on $`\operatorname{Pic}^0(E)[\ell]`$, since the dual isogeny has the same characteristic polynomial. Choose such a line bundle $`\mathcal L`$, rigidified at the identity. The rigidified isomorphism $`(F^2)^*\mathcal L\simeq\mathcal L`$ induces a scalar on each fiber at $`z\in E(\mathbb F_{r^2})`$. These scalars form a multiplicative character of the additive point group, killed by $`\ell`$. Indeed a rigidified degree-zero bundle has the canonical multiplication law from the theorem of the square, and its rigidified pullback isomorphism respects this law by uniqueness. The $`\ell`$-th tensor power is rigidified trivial.

Consider on the special fiber the line bundle
```math
\alpha^*\phi^*F^*\mathcal L
                       \otimes(\beta^*\phi^*\mathcal L)^{-1}.
```
On the two components of the Deligne–Rapoport model the degeneracy maps are $`(1,F)`$ and $`(F,1)`$. The bundle is canonically trivial on the first and trivialized by the indicated isomorphism on the second. At a supersingular node labeled by $`s`$ on the first component and $`Fs`$ on the second, the gluing scalar is the character evaluated at $`\phi(Fs)`$, up to the uniform choice of inverse. Thus if $`f`$ is constant the gluing scalars are constant and the entire special-fiber bundle is trivial. One may use the coarse nodal model here, since inserting rational chains at thicker nodes leaves the pulled-back trivialization unchanged.

This contradicts the characteristic-zero injection. In detail, lift $`F^*\mathcal L,\mathcal L`$ to $`\ell`$-torsion bundles on the good elliptic model over a strict henselian base at $`r`$ using finite étaleness. The corresponding twisted product on the modular curve has a trivialized $`\ell`$-th power. Its Kummer class in $`H^1(\mu_\ell)`$ would vanish on the geometric special fiber, whose global units are constants and have $`\ell`$-th roots. Proper base change over the strict henselian base then makes it zero on the model and hence on the generic fiber. This proves (6).

It follows from (4)–(6) that if $`\ell\mid J_a`$ and $`a\ge C+50k`$, then
```math
E(\mathbb F_{r^2})[\ell]=0
     \quad(5\le r\le2^{a/4},\ r\equiv3\bmod4,\ r\ne\ell,N).             \tag{7}
```
For fixed $`\ell`$ choose $`r`$ by Chebotarev in $`\mathbb Q(i,E[\ell])`$ with Frobenius in the conjugacy class of complex conjugation. The prime is inert in $`K`$ and the square of its Frobenius fixes all of $`E[\ell]`$. This contradicts (7) for all sufficiently large $`a`$, proving the fixed-prime assertion.

For $`\ell>389`$ the field has degree at most $`2\ell^4`$, ramifies only at $`2,N,\ell`$ and has logarithmic discriminant $`O_N(\ell^4\log\ell)`$ by the local different bound. All three places ramify, using multiplicative inertia of discriminant valuation one at $`N`$ and the Weil pairing at $`\ell`$. The unconditional least unramified prime bound in a prescribed conjugacy class gives $`\log r\ll_N\ell^4\log\ell`$. This prime cannot be three since $`\#E(\mathbb F_9)=12`$. This proves the first bound of (1), including the alternative $`a<C+50k`$.

## 5. A short division and the height forced by many inert primes

Assume (2) and $`a\ge C+50k`$. Let $`m=M/2`$. Pair opposite terms of (3) at $`g=1`$ to obtain relations on
```math
W_j=(1-\epsilon_a)\sigma^{jL}Y_a,\qquad 0\le j<m .
```
The relations over $`\mathbb F_\ell`$ contain a four-dimensional space $`V`$. Indeed the four roots $`\xi,\xi^{-1},\xi^\ell,\xi^{-\ell}`$ are distinct, so their power rows through degree $`m-1`$ are independent by Vandermonde. This subspace descends since the rows are permuted by Frobenius, and all are relations by (3). The lattice in $`\mathbb Z^m`$ reducing into $`V`$ has covolume $`\ell^{m-4}`$. Applying Minkowski to the box and passing to its boundary gives integers $`b_j`$, not all zero, with
```math
\max|b_j|\le\ell^{1-4/m},\qquad
                 Z=\frac1\ell\sum_{j=0}^{m-1} b_j W_j\in E(H_a).
```
This division is unique. The $`W_j`$ are rationally independent, since the primitive projection of $`Y_a`$ is nonzero and a primitive $`M`$-th root has degree $`m`$. Thus $`Z\ne0`$ and its $`D`$ rotation conjugates are distinct.

Write $`H(P)=B_{\rm abs}(P,P)`$. We use $`H(Y_a)\ll_N a`$, for which the following elementary bound suffices. At level $`Q=2^a`$ the $`D`$ ideal classes of the order correspond to the sublattices
```math
\{u+vi\in\mathbb Z[i]:v\equiv su\bmod Q\},\qquad s\bmod Q
                    \text{ even}.
```
These are obtained by local multiplication by the indicated units from the principal class. The starting lattice class of the tower just permutes the indexing. A lattice with shortest vector of squared length $`B`$ has fundamental-domain imaginary part $`Q/B`$ and $`B\ll Q`$. A nonzero vector $`2^j(u+vi)`$, $`u,v`$ not both even, of squared length $`O(Q)`$ lies in at most $`2^j`$ such lattices. This follows by solving the congruence when $`u`$ is odd, and when $`u`$ is even either there are no solutions or $`2^j\ge Q`$. Summing $`Q/B`$ by these vectors thus gives at most
```math
Q\sum_{j\ge0} 2^{-j}
             \sum_{0<u^2+v^2\ll Q} (u^2+v^2)^{-1}\ll Q\log Q .
```
The CM $`j`$-invariant is integral and the logarithm of its archimedean size is bounded above by $`2\pi Q/B+O(1)`$. This proves a logarithmic height bound $`O(a)`$. Height comparison on the fixed modular curve between the nonconstant maps $`j`$ and $`x\circ\phi`$, and the bounded difference between canonical and naive heights on $`E`$, give the assertion. The height triangle inequality for $`\sqrt H`$ now gives
```math
H(Z)\ll_N a\,m^2\,\ell^{-8/m}.                   \tag{8}
```

We obtain the opposite bound from (7). Fix any place over an inert prime there. For the conjugates of $`\ell Z`$, the entire block of reductions entering a sum is determined by one element of $`\mathscr X/U_k`$, by the labeled calculation in §2 with $`f_0`$ in place of $`f`$. This remains true at every place above $`r`$, since changing the place translates or inverts the indices and may change the overall sign by $`cY_a=-\sigma Y_a`$. Hence there are $`O_N(r\,2^{3k})`$ possible reductions. By (7), multiplication by $`\ell`$ is injective on the residue point group, so the same count holds for the reductions of the conjugates of $`Z`$.

By Cauchy–Schwarz, among the $`D^2`$ ordered pairs of rotations, the fraction of **distinct** rotations with equal reduction is at least
```math
\frac{c_N}{r\,2^{3k}}-\frac1D
```
for a positive constant $`c_N`$. For each such pair $`g,h`$, the $`x`$-coordinate of $`gZ-hZ`$ has a pole of order at least two at this place. Sum the nonarchimedean contributions to absolute logarithmic height over all places above $`r`$, then over primes in (7), and average over the ordered pairs. The local degrees above $`r`$ sum to the field degree and $`r`$ is unramified. Since $`h_x(gZ-hZ)\le4H(Z)+O_E(1)`$ for distinct rotations, this proves
```math
4H(Z)+O_E(1)\ \ge\
          2\sum_{r\text{ in }(7)}
             \left(\frac{c_N}{r\,2^{3k}}-\frac1D\right)\log r
          \ \gg_N\ a\,2^{-3k}
```
for large $`a`$ in the indicated range, by the prime number theorem in the fixed progression $`3\bmod4`$. The excluded single variable prime costs $`O(1)`$ in the sum of $`(\log r)/r`$, and the diagonal loss is $`O(2^{a/4}/D)`$.

If $`a\ll_N 2^{3k}`$ the second bound of (1) is immediate. Otherwise the additive height error can be absorbed. Comparing with (8) gives $`\ell^{8/m}\ll_N 2^{5k}`$, so $`\log\ell\ll_N k2^k`$. Combining this with the first bound of (1) proves the second.

## 6. Effect on the leading term

Under the inputs for the leading-term formula of [`dyadic-reflection.md`](dyadic-reflection.md), the new analytic-to-arithmetic factor for $`E^{(-1)}/B_a`$ is $`(J_a/s_a)^2`$. At every fixed odd prime this factor eventually has valuation zero, uniformly over any set of primes with bounded $`v_2(\ell^2-1)`$. The same applies to the relative factor for $`E`$ without any assumption on the rational leading coefficient. These assertions do not rule out moving prime divisors with large $`v_2(\ell^2-1)`$. They neither give $`J_a=s_a`$ in general nor determine $`\Delta_E(\mathbb Q)`$.
