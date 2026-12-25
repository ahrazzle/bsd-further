# Rigidity of the marked comparison with split Tate terms

Let $`E/\mathbb Q`$ have equal algebraic and analytic rank $`r>0`$. Use the full abscissa height and connected real period $`\omega_E`$ of [`marked-period.md`](marked-period.md). Put $`P=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}`$. Let $`H`$ be the height matrix in a free basis and $`R_E=\det H`$.

Consider any 1-motive
```math
\mathcal N=[Y\xrightarrow{W}G],\qquad
       0\longrightarrow T\longrightarrow G\longrightarrow E
                                                  \longrightarrow0
```
over $`\mathbb Q`$, where $`Y`$ is a constant lattice and $`T`$ is a split torus, both of rank $`n`$. Put $`X=X^*(T)`$ and $`M=\mathcal N^\vee_{\rm coh}`$, by which we mean the cohomological realization dual to the homological realization of $`\mathcal N`$. This convention gives graded pieces $`\mathbb Q^n,H^1(E),\mathbb Q(-1)^n`$. Use the extension and point maps
```math
e:X\to P,\qquad u:Y\to P .
```
The first classifies the torus pushouts using the identification with the dual elliptic curve, and the second is projection of $`W`$, both modulo torsion. We use the divisor sign convention of [`marked-period.md`](marked-period.md) §§1–3.

**Claim.** Suppose $`L(M,s)`$ has a finite nonzero value at $`s=1`$ and the balanced real period determinant is nonzero. Then up to rational isogeny
```math
\boxed{\qquad
        \mathcal N\ \sim\ \mathcal N_{\min}
                  \oplus\bigoplus_l [\,\mathbb Z\to\mathbb G_m,\
                                    1\mapsto l\,]^{\,t_l}.
             \qquad}                                               \tag{1}
```
Here $`\mathcal N_{\min}`$ is the rank-$`r`$ marking of [`marked-period.md`](marked-period.md) §10, the sum runs over rational primes, and the $`t_l`$ are explicit local ranks of finite support. Thus $`n=r+\sum_l t_l`$. The period quotient is a known rational factor times
```math
\frac{L^{(r)}(E,1)}{r!\,\omega_E R_E}.
```
The rational factor is computed in (6) below. Extra split Tate extensions with nonzero valuation at a finite prime supply exactly the logarithms that appear in the Euler factors. They give no independent normalization of the rank-$`r`$ quotient.

## 1. The matrices at finite and real places

For $`x\in X,\ y\in Y`$ use the Poincaré fiber of $`W(y)`$ in the pushout by $`x`$. Its normalized local valuation at $`l`$, in units of $`\log l`$, gives
```math
C_l(x,y)\in\mathbb Q .
```
We choose the sign that a torus scalar $`a`$ contributes $`v_l(a)`$. In a divisor model with extension parameter represented by $`A`$ and the point lift by a trivialized divisor $`D`$, this is $`g_l(A,D)/\log l`$. Multiplying the lift by $`a`$ changes the pairing by $`-\log|a|_l`$. One can represent each nonzero extension parameter by a difference of two rational points and choose the point representative away from those two points, using positive rank. The split parameter uses just the torus scalar. The local homomorphism is independent of the chosen description because its restriction to the torus determines it, by compactness of $`E(\mathbb Q_l)`$. It is additive in both entries. This follows also from the biextension law. The entries are rational and vanish at almost all primes, by the local intersection formula and the finite component corrections. If $`d_l`$ is the geometric component order, then $`d_l C_l`$ is integral. Indeed multiplying a lift by $`d_l`$ in the group law puts its elliptic projection in the identity component, where the two endpoint corrections cancel as in [`marked-period.md`](marked-period.md) §11.

For the real matrix $`B_\infty`$ take the opposite of the real local pairing, so a torus scalar contributes $`+\log|a|`$. Summing the Néron pairings gives
```math
B_\infty=e^t H u+\sum_l C_l\log l .              \tag{2}
```
Here and below matrices are in chosen integral bases, with rows indexed by torus characters and columns by the boundary. For the height part one can evaluate the four differences of the origin Néron function on two disjoint divisors of the form $`[A]-[B]`$ and $`[C]-[D]`$. Their sum over all places is $`-H(A-B,C-D)`$ by the parallelogram law with the half-height in the local functions. The torus scalar cancels by the product formula.

The period with the **integral** invariant Betti lattice has absolute value
```math
\mathcal P(M)=j_\infty\omega_E
                                                |\det B_\infty|,    \tag{3}
```
where $`j_\infty`$ is an index which is a power of two. For the details, use for $`F^1`$ the invariant differential of $`E`$ and rational invariant differentials of $`G`$ lifting the $`d\log`$ characters of $`T`$. This is the usual homological 1-motive period description dualized, or follows from the logarithmic differential description of [`marked-period.md`](marked-period.md) §4 after a pushout of a generalized Jacobian. The homological Betti lattice $`L`$ consists of paths from the identity to the specified $`W(y)`$, modulo homotopy, retaining the boundary $`y`$, with closed part $`H_1(G(\mathbb C),\mathbb Z)`$. In logarithm coordinates the same lattice consists of pairs $`(y,z)`$ with $`z\in\operatorname{Lie}G(\mathbb C)`$ and $`\exp z=W(y)`$.

A rational invariant lift of the primitive real compact cycle exists by conjugation averaging. Subtract multiples of the invariant elliptic differential to kill the periods of the lifted logarithmic forms on that cycle. Their real integrals now give single-valued continuous homomorphisms $`G(\mathbb C)\to\mathbb R`$, since the torus loops have purely imaginary periods and the anti-invariant compact periods are also purely imaginary. They restrict on the torus to the logarithms of absolute values. These homomorphisms equal the real entries of (2) when evaluated on $`W(y)`$, by uniqueness from the compact quotient. Evaluating on invariant rational paths therefore gives $`B_\infty`$. Expansion on the compact row gives $`\omega_E\det B_\infty`$ in the rational lifts.

Precisely, $`j_\infty`$ is the product of the index of $`H_1(G)^+`$ in $`H_1(E)^+`$ under projection and the index of the image of $`L^+`$ in $`Y`$. The first map has zero kernel since the torus cycles are anti-invariant. Both cokernels are killed by two by averaging without division. This proves (3) with $`j_\infty\mid 2^{n+1}`$. It agrees with the index of [`marked-period.md`](marked-period.md) §10 when the boundary paths lift integrally.

## 2. Why the finite valuations affect the order at one

View $`C_l:Y\to X^\vee\otimes\mathbb Q`$ as a matrix and put $`t_l=\operatorname{rank} C_l`$. For each $`l`$ choose a coefficient prime $`p\ne l`$. Over $`\mathbb Q_p`$, the local Tate module of $`G`$ is split as a representation at $`l`$, since the extension parameters are points of the compact elliptic group. Its decomposition is $`V_p E\oplus (X^\vee\otimes\mathbb Q_p(1))`$.

The Kummer classes of the $`W(y)`$ in this decomposition project to zero on $`V_pE`$. In the torus part they are precisely $`C_l(y)`$ times the Kummer class of $`l`$. Indeed the valuation map has compact kernel by [`marked-period.md`](marked-period.md) §3. After multiplying by an integer clearing denominators and subtracting a torus point of the resulting valuations, the Kummer class vanishes rationally. Thus the local homological representation is the direct sum of $`V_pE`$ and an extension of the constant space $`Y\otimes\mathbb Q_p`$ by the torus Tate space with this matrix of uniformizer classes.

In the dual realization the inertia invariants on the latter extension contain the entire constant space $`Y^\vee\otimes\mathbb Q_p`$. Their projection to the weight-two Tate quotient is exactly the kernel of the transposed matrix $`C_l^t`$. Indeed the Kummer class of a uniformizer on inertia is a nonzero tame character, whereas inertia acts trivially on both pure pieces. The kernel has dimension $`n-t_l`$ and geometric Frobenius acts by $`l`$ on it. This gives the genuine local correction, including at a bad prime of $`E`$,
```math
L(M,s)=L(E,s)\zeta(s)^n\zeta(s-1)^n
                                      \prod_l(1-l^{1-s})^{t_l}.      \tag{4}
```
In particular the order at one is $`r-n+\sum_l t_l`$. For the finite nonzero case the order is zero, and
```math
L(M,1)=(-1/2)^n\frac{L^{(r)}(E,1)}{r!}
                                               \prod_l(\log l)^{t_l}.
```
No nonzero finite valuation can be inserted into a minimal marking of rank $`n=r`$ while preserving a nonzero central value.

## 3. Separation and the rational factor

Put $`D_l=Y/\ker C_l`$, a free lattice of rank $`t_l`$, and let $`\rho_l:Y\to D_l`$ be the quotient. Write $`C_l=L_l\rho_l`$, with $`L_l:D_l\to X^\vee\otimes\mathbb Q`$ injective. Use the maps
```math
\begin{aligned}
     U &:Y\longrightarrow P\oplus\bigoplus_l D_l,\qquad
                 y\longmapsto (u(y),(\rho_l(y))_l),\\
     A &:P^\vee\oplus\bigoplus_l D_l
                   \longrightarrow X^\vee\otimes\mathbb Q,\qquad
            (\lambda,(d_l)_l)\longmapsto
                                e^*\lambda+\sum_l L_l d_l .
 \end{aligned}
```
The letter $`U`$ here denotes a lattice map. In these terms (2) is
```math
B_\infty=A\left(H\oplus
                             \bigoplus_l(\log l) I_{t_l}\right)U.     \tag{5}
```
When $`L(M,1)`$ is finite and nonzero the maps on either side are square by (4). Thus the nonzero period condition forces both maps to be invertible over $`\mathbb Q`$, with
```math
\boxed{\qquad
         \frac{L(M,1)}{\mathcal P(M)}
              =\frac{(-1/2)^n}{j_\infty|\det A\det U|}
                           \frac{L^{(r)}(E,1)}{r!\,\omega_E R_E}.
                \qquad}                                            \tag{6}
```
The determinant absolute values are independent of the integral basis choices, including those on the $`D_l`$. This proves the numerical rigidity without requiring algebraic independence of heights and logarithms.

For (1), change the rational lattice coordinates by $`U`$ and the rational cocharacter coordinates by $`A^{-1}`$. In these coordinates the point map is projection onto $`P`$, the extension map is projection onto $`P`$ on the dual coordinates, and each finite valuation matrix is supported on its corresponding $`D_l`$-block, where it is the identity. These are legitimate changes up to isogeny by clearing denominators and ignoring finite order points. The classification of extensions of $`E`$ by a split torus now separates the semiabelian variety into the minimal $`r`$-dimensional torus extension and a split torus for the other coordinates.

On the first $`r`$ lattice generators the lifts in the minimal extension have zero finite valuations, hence agree rationally with the normalized lifts of [`marked-period.md`](marked-period.md) §10 after division by $`b`$. Indeed the difference after clearing denominators and torsion is a rational torus point of zero valuation everywhere, so consists of signs. The projections to the extra torus coordinates on those generators vanish rationally for the same reason. On the remaining lattice the elliptic projections are torsion. The minimal torus coordinates there are again signs after clearing torsion. The last block is determined by its valuations since a rational scalar with prescribed finite prime powers is determined up to sign. It gives exactly the Kummer objects $`1\mapsto l`$. This proves (1).

The same calculation applies to a partial marking if the point rank is $`r_{\rm alg}`$ and the analytic rank is $`r_{\rm an}`$, without assuming equality first. A finite nonzero value forces $`n=r_{\rm an}+\sum t_l`$. A nonzero period then forces $`r_{\rm alg}\ge r_{\rm an}`$ by the dimension bound in (5). The equality in dimension is what gives the full decomposition in (1).

## 4. The same rational factor in a compact Selmer complex

Assume the hypotheses of (1). Let $`p`$ be an odd prime of good reduction, prime to the order of the rational torsion and to every geometric component order. Assume $`C_p=0`$ at the place $`p`$, and $`\mathrm{Ш}(E/\mathbb Q)[p^\infty]`$ finite. These assumptions leave room for $`p`$ to divide either determinant in (6) or a nonzero Smith factor of an $`L_l`$ with $`l\ne p`$.

Use the homological compact realization $`\mathbb V=T_p\mathcal N`$. Define $`C_f(\mathbb V)`$ by the fiber in [`marked-period.md`](marked-period.md) (13) with continuous compact cochains. At each $`l\ne p,\infty`$ take precisely
```math
R\Gamma(\mathbb F_l,\mathbb V^{I_l}),
```
using invariants of the **compact** lattice. At $`p`$ take the derived inverse limit of the degree-at-most-one flat complexes at $`p^k`$ defined there, with transition given by multiplication by $`p`$ on torsion realizations. The models exist by $`C_p=0`$ as in that note. Use the same convention on the coefficient pieces. The resulting cohomology of $`C_f(\mathbb V)`$ is finite, and with $`\ell_p`$ denoting $`\mathbb Z_p`$-length,
```math
\boxed{\quad
          \sum_j(-1)^j\ell_p H^j_f(\mathbb V)
             = v_p\#\mathrm{Ш}(E/\mathbb Q)[p^\infty]
                               -v_p(\det A\det U).\quad}             \tag{7}
```
Thus the extra rational indices in the period calculation also occur integrally on this side. We give the details to distinguish the compact local condition from one imposed separately on reductions with extra inertia invariants.

### 4.1. The semiabelian part

Tensor the lattices $`X,Y,P,D_l`$ and their duals with $`\mathbb Z_p`$ in this section without changing their names. Write
```math
\mathbb T=X^\vee(1),\qquad
   \mathbb B=T_pG,\qquad \mathbb E=T_pE,\qquad
   S_p=\mathrm{Ш}(E/\mathbb Q)[p^\infty]^\vee
```
using Pontryagin duality for the finite group $`S_p`$. The coefficient sequence $`0\to\mathbb T\to\mathbb B\to\mathbb E\to0`$ gives an exact triangle for the stated local conditions. At $`l\ne p`$ the extension of $`\mathbb E`$ by $`\mathbb T`$ is split on inertia by divisibility of the parameters over the maximal unramified extension. For the finite reductions of $`\mathbb E`$ the inertia invariants agree with the reduced compact invariants. Indeed the invariants at level $`p^\infty`$ are divisible by the prime-to-$`p`$ geometric component condition and the surjectivity of $`p`$ on points of the identity component over the maximal unramified extension. This also gives the assertion for $`\mathbb B`$ by inertia splitting. At $`p`$ use the flat calculation of [`marked-period.md`](marked-period.md) §11 for the first row of (12) there.

Write $`H_f^j`$ for cohomology of these complexes. The finite Kummer and Poitou–Tate computations of that section give
```math
\begin{array}{c|cccc}
       &H_f^0&H_f^1&H_f^2&H_f^3\\ \hline
    \mathbb T&0&0&0&X^\vee\\
    \mathbb E&0&P&\operatorname{Sel}_{p^\infty}(E/\mathbb Q)^\vee&0\\
    Y&Y&0&0&0 .
 \end{array}                                                       \tag{8}
```
Here $`Y`$ in the last row has the ordinary unramified conditions everywhere, including the constant finite flat model at $`p`$. These calculations follow by inverse limits of finite cohomology groups. For $`\mathbb E`$, degree one uses finiteness of the primary Sha, and degree two uses the direct limit on the dual Selmer groups. No derived limit error occurs for inverse systems of finite groups.

The map $`H_f^2(\mathbb E)\to H_f^3(\mathbb T)`$ is the projection to $`P^\vee`$ followed by $`e^*`$, up to sign. To see this, dualize the first coefficient sequence at level $`p^k`$. The dual of the semiabelian torsion is the torsion of the 1-motive with boundary $`X`$ and map to the dual elliptic curve by the extension parameters. Therefore the dual connecting map on constants sends a basis to the corresponding point Kummer classes. This duality respects the local conditions. Away from $`p`$ use inertia splitting and unramified duality. At $`p`$ the dual sequence has integral point lifts on the abelian scheme. Its flat $`H^1`$ surjects onto the classes of the constant quotient by the same unramified norm argument as in [`marked-period.md`](marked-period.md) §11. The flat pairings annihilate one another and the local orders there give full annihilators. Now use the compatibility of connecting maps under finite Poitou–Tate and take limits.

Since $`A`$ is invertible rationally, $`e^*:P^\vee\to X^\vee`$ is injective. We have
```math
H_f^0(\mathbb B)=0,\quad H_f^1(\mathbb B)=P,\quad
      H_f^2(\mathbb B)=S_p,\quad
      H_f^3(\mathbb B)=X^\vee/e^*P^\vee .                            \tag{9}
```

### 4.2. The quotient of local conditions

Put $`K_l=\ker(C_l:Y\to X^\vee)`$ over $`\mathbb Z_p`$. The entries are integral by the component hypothesis. The image of $`\mathbb V^{I_l}`$ in $`Y`$ is exactly $`K_l`$. Rationally this is the uniformizer calculation in §2. Integrally, a rational lattice vector of zero valuation has a lift with all its compatible divisions over the maximal unramified extension in the sense of inertia invariants. More explicitly for the original integral kernel, divide the elliptic projection first by $`p^k`$ over an unramified extension using the prime-to-$`p`$ component group. For a lift of that division point, the local valuations have denominators dividing the geometric component order. To divide in the torus without fractional adjustments one can first multiply the original lattice vector by this component order. Its elliptic projection is then on the identity component. Divide there and use the lift with zero valuation as in [`marked-period.md`](marked-period.md) §11. This gives inertia-invariant lifts at all levels for the multiplied vector. Compatible lifts follow by compactness of the inverse system of the finite nonempty solution sets. The multiplier is a $`p`$-unit, and the integral kernel spans $`K_l`$ over $`\mathbb Z_p`$. This proves integral surjectivity onto $`K_l`$.

Let $`C_Y'`$ be the complex defined as in (13) of the preceding note for $`Y`$, with the change $`R\Gamma(\mathbb F_l,K_l)`$ in place of $`R\Gamma(\mathbb F_l,Y)`$. Only $`l`$ with $`C_l\ne0`$ change anything. The preceding calculation and the flat norm argument at $`p`$ give the two exact triangles
```math
\begin{aligned}
     C_f(\mathbb B)&\longrightarrow C_f(\mathbb V)
                              \longrightarrow C_Y'\longrightarrow,\\
     C_Y'&\longrightarrow C_f(Y)
             \longrightarrow\bigoplus_{l:C_l\ne0}R\Gamma(\mathbb F_l,D_l)
                              \longrightarrow .
 \end{aligned}                                                     \tag{10}
```
In the second line the maps on degree zero at the displayed primes are the $`\rho_l`$. Write $`D=\bigoplus_l D_l`$, $`\rho=(\rho_l):Y\to D`$, $`K=\ker\rho`$, $`J=\operatorname{coker}\rho`$. Invertibility of $`U`$ over $`\mathbb Q_p`$ makes $`J`$ finite. By (8) the cohomology of $`C_Y'`$ in degrees $`0,1,2,3`$ is respectively $`K,J,D,0`$, identifying residue-field degree one by arithmetic Frobenius.

### 4.3. The two edge maps

The first connecting map $`K\to P`$ in the top triangle of (10) is $`u|_K`$, by projection of the Kummer classes of $`W`$. The last one
```math
D\longrightarrow X^\vee/e^*P^\vee
```
is the sum of the $`L_l`$ modulo $`e^*P^\vee`$, up to the common sign.

For the latter assertion represent an element of $`D_l`$ by an unramified degree-one cocycle in $`Y`$ at $`l`$, whose Frobenius value $`y`$ maps to that element. View it in the local term of the fiber for $`C_Y'`$, in total degree two, with zero global cochain. Lifting it locally to $`\mathbb V`$ has obstruction in $`H^2(\mathbb Q_l,\mathbb B)`$ the cup of the unramified character with the Kummer class of $`W(y)`$. The image in $`H^2(\mathbb Q_l,\mathbb E)`$ is zero, since the projected point class is unramified. The cup comes from a **unique** class in $`H^2(\mathbb Q_l,\mathbb T)=X^\vee`$. Indeed $`H^1(\mathbb Q_l,\mathbb E)`$ is torsion by the local Euler characteristic, local duality and absence of local rational Tate vectors, whereas $`X^\vee`$ is torsion-free. This forces the preceding connecting map to $`X^\vee`$ to be zero. The unique class can now be computed rationally without losing any integral information. Pairing the uniformizer calculation of §2 with the unramified character of Frobenius value one gives $`C_l(y)=L_l\rho_l(y)`$ by local reciprocity, up to sign. The map from the local degree-two term to the global degree-three term for $`\mathbb T`$ is the local invariant under (8). Functoriality with (9) gives the asserted map. This argument includes possible torsion in $`X^\vee/e^*P^\vee`$.

Both edge maps are injective with finite cokernel by the two rational isomorphisms in (5). The last cokernel has length $`v_p(\det A)`$. The length of $`P/u(K)`$ plus that of $`J`$ equals $`v_p(\det U)`$, by projection of the target of $`U`$ to $`D`$. For the middle connecting map $`J\to S_p`$ put $`\delta=\ell_p(\operatorname{im}(J\to S_p))`$. The long exact sequence gives
```math
H_f^0(\mathbb V)=0,\quad
     \ell_p H_f^1(\mathbb V)=v_p(\det U)-\delta,\quad
     \ell_p H_f^2(\mathbb V)=\ell_p S_p-\delta,\quad
     \ell_p H_f^3(\mathbb V)=v_p(\det A).
```
This proves (7). In particular one need not assert that the middle connecting map vanishes. The finite complexes in [`marked-period.md`](marked-period.md) §11 had zero finite valuations. In the present setting extra inertia invariants on a finite reduction of $`\mathbb V`$ can change the answer if one replaces the compact definition by a levelwise unramified one.
