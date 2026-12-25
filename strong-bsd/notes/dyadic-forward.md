# A forward-walk estimate for the first inert class

In the dyadic tower of $`E:y^2+y=x^3+x^2-2x`$, let $`J_a`$ be the odd index of [`dyadic-reflection.md`](dyadic-reflection.md). For primes $`\ell`$ we prove
```math
a\ge43,\quad \ell\equiv15\bmod32
                  \quad\Longrightarrow\quad\ell\nmid J_a.          \tag{1}
```
Together with [`dyadic-fricke.md`](dyadic-fricke.md) and [`dyadic-combined.md`](dyadic-combined.md) this leaves only primes $`\ell\equiv\pm1\bmod32`$ for all $`a\ge43`$. The proof uses the lifted supersingular graph of [`dyadic-deformations.md`](dyadic-deformations.md) §§1–4. The new spectral calculation is on the distribution starting at the CM root.

It suffices to consider $`43\le a\le57`$ by [`dyadic-combined.md`](dyadic-combined.md). Suppose $`\ell\mid J_a`$, $`\ell\equiv15\bmod32`$. By [`dyadic-thirty-two.md`](dyadic-thirty-two.md) we have $`\ell\ge239`$. We will use
```math
H(R)<1.965a+50,\qquad
       \ell<\big((1.965a+50)/1.477\big)^2 .                       \tag{2}
```
Indeed one can use $`13800`$ in place of $`14800`$ in [`dyadic-combined.md`](dyadic-combined.md) §2 by the coefficient bound of [`dyadic-siblings.md`](dyadic-siblings.md) §5, giving the first inequality. The second follows by the height result of [`dyadic-combined.md`](dyadic-combined.md).

## 1. A small set of marked endpoints

Work with $`b=16`$ and $`N=389`$. We use the graph whose vertices are the supersingular pairs with cyclic level $`N`$, together with the lifts modulo $`\ell^2`$ transported from the Gaussian root. Its unnormalized vertex mass for projective automorphisms is $`V=65(\ell-1)\ell^2/2`$. An oriented edge additionally specifies the reverse kernel of degree two, and its total mass is $`3V`$. At marking order $`2^d`$, add a point $`P`$ of that exact order as in [`dyadic-marked.md`](dyadic-marked.md) §2. Thus $`d=1`$ gives oriented edges. At $`d=4`$ there are $`M=3120(\ell-1)\ell^2=96V`$ marked states, each of probability $`1/M`$. All function spaces below use the corresponding stationary probability measures.

Fix a primitive $`16`$-th root $`\eta`$ for the pairing. Let $`\mathcal Z`$ consist of states on which **both** sums
```math
\sum_{j\bmod16}\xi^{\pm j}
                 \Psi\big(\phi(p_j(\widetilde z,A,P))\big)=0         \tag{3}
```
vanish. Here $`e_{16}(A,P)=\eta`$, $`p_j`$ is quotient by $`A+jP`$, and the primitive frequency $`\xi`$ is chosen by the division relation of [`dyadic-marked.md`](dyadic-marked.md) §1 as applied to $`\Psi`$ in [`dyadic-ordinary.md`](dyadic-ordinary.md). Replacing $`A`$ by $`A+tP`$ preserves (3). As in [`dyadic-deformations.md`](dyadic-deformations.md) §3 the relative mass of $`\mathcal Z`$ is at most
```math
\delta=\frac{2}{\ell-1}+\frac1{\ell^m},\qquad
        m=\begin{cases}2 & a_\ell^2\not\equiv1\bmod\ell,\\
                        1 & a_\ell^2\equiv1\bmod\ell.\end{cases}     \tag{4}
```

Here are details for the improvement when $`m=2`$. Use the root model $`y^2=x^3-x`$ with $`\ell^2`$-power Frobenius equal to $`[-\ell]`$ on the special fiber. Every path and transported lift descends to the unramified quadratic ring modulo $`\ell^2`$. Indeed all prime-to-$`\ell`$ kernel subgroups are defined over $`\mathbb F_{\ell^2}`$, their lifts as finite étale subgroups are unique, and every quotient again has scalar square Frobenius. The points of the transported frame are rational over that residue field since $`-\ell\equiv1\bmod16`$. Special-fiber isomorphisms between the quotient models are defined there as well, by commutation with square Frobenius. Thus in a tangent coordinate defined over $`\mathbb F_{\ell^2}`$, the differences of lifts and the differential coefficients $`c_j`$ of [`dyadic-deformations.md`](dyadic-deformations.md) §3 are in this field.

Away from the exceptional fraction $`2/(\ell-1)`$ of special frames bounded there, $`C_+=\sum_j\xi^j c_j`$ is nonzero. Write $`C_-=\sum_j\xi^{-j}c_j`$. If two lifts satisfy (3), their tangent difference $`u`$ satisfies
```math
u C_\pm=a_\ell (u C_\mp)^\ell ,
```
by the variation formula there and $`\xi^\ell=\xi^{-1}`$. Substitution gives $`u C_+=a_\ell^2 u C_+`$, proving uniqueness when $`m=2`$. For $`m=1`$ the original bound of $`\ell`$ lifts suffices.

Two useful symmetries of $`\mathcal Z`$ are
```math
P\longmapsto9P,\qquad
               P\longmapsto3P+8A .
```
The first change uses $`9A`$ in the new frame. For the second, use $`11A`$. It gives the same leaf indices since $`3j/(11+8j)=9j/(1+8j)=j\bmod16`$. Either independent two-torsion point can be used in place of $`8A`$, by changing $`A`$.

## 2. The starting distribution

Use both orientations of the Gaussian $`N`$-line at the root $`C`$. The conjugate orientation with the same Gaussian lift belongs to the same lifted graph. For example, in the strong approximation argument of [`dyadic-deformations.md`](dyadic-deformations.md) §2 prescribe an integral determinant-one matrix at $`N`$ carrying the first line to the second, prescribe the lift stabilizer at $`\ell`$, and keep integrality elsewhere away from two. This gives a norm-one quasi-endomorphism preserving the root lift and changing the line as required. Clearing a power of two realizes the transport by the degree-two correspondences. The two oriented root pairs are distinct because their Gaussian automorphisms preserve both lines individually.

At each root take the four depth-four paths of slopes $`s=0,4,8,12\bmod16`$ as in [`dyadic-deformations.md`](dyadic-deformations.md) §4. Mark initially $`h_s(0,1)`$, where $`h_s^2=1+s^2\bmod16`$, and average also over $`9h_s(0,1)`$. Transport these points to depth four. Call the density of the uniform distribution over the resulting sixteen states $`v`$.

All allowed continuations for $`j=a-8`$ steps land in $`\mathcal Z`$. For the first orientation this is exactly the frame calculation of [`dyadic-deformations.md`](dyadic-deformations.md) §4 with $`\eta`$ the root pairing. For the other orientation, apply Fricke at $`N`$ to the original CM paths of slopes $`s\equiv2\bmod4`$. In the Gaussian basis the transport is multiplication by $`17-10i`$ as in [`dyadic-fricke.md`](dyadic-fricke.md) §1. It gives
```math
s'=\frac{-10+17s}{17+10s},\qquad
    \begin{pmatrix}17&10\\-10&17\end{pmatrix}
    \begin{pmatrix}1&-s\\s&1\end{pmatrix}
       =(17+10s)\begin{pmatrix}1&-s'\\s'&1\end{pmatrix}.
```
This is a bijection of the two specified slope classes $`2\bmod4`$ and $`0\bmod4`$ at every relevant precision. The common scalar preserves the projective leaf labels in the transported frame, including after division of its first column by the path degree. The frame can therefore be taken directly in the second Gaussian root basis with its original pairing $`\eta`$, then normalized by $`h_{s'}`$ as for the first orientation. Fricke changes the sign of $`\phi`$, preserving the two vanishing sums. The marking symmetry by $`9`$ covers the additional choice of point. This proves the assertion for all starts with the same $`\xi`$.

We record the local injectivity needed here and below. Suppose $`4\cdot 2^{2r}<\ell^3`$. If two paths of lengths at most $`r`$ from the Gaussian roots have isomorphic lifted endpoints, composing the first path with the isomorphism and the dual of the second gives a liftable root endomorphism of norm at most $`2^{2r}`$. It is Gaussian, by the bound $`\ell^3/4`$ of [`dyadic-deformations.md`](dyadic-deformations.md) §4. It preserves the two individual $`N`$-lines and so cannot join opposite orientations. At equal path lengths its norm is $`2^{2k}`$, hence it is $`2^k`$ times a Gaussian unit. It follows by cancellation that among nonbacktracking paths starting with direction $`(1,0)\bmod2`$ the endpoints are distinct and have trivial projective stabilizer. Indeed $`i`$ changes the first direction, and a cyclic kernel determines the whole path. This applies at lengths two through four and proves the claimed multiplicity of starts.

## 3. Projection on the smaller marking

Write $`U_d`$ for the operator averaging the two allowed outgoing steps at marking order $`2^d`$, and $`I_d`$ for the isometric pullback from $`d-1`$ by doubling the point. Recall $`U_d I_d= I_d U_{d-1}`$. On the positive subspace for $`P\mapsto(1+2^{d-1})P`$, one has $`U_d U_d^*=I_d I_d^*`$, and on the negative subspace $`U_d U_d^*=1/2`$ by [`dyadic-marked.md`](dyadic-marked.md) (5). These identities also hold on the lifted graph as explained in [`dyadic-deformations.md`](dyadic-deformations.md) §5.

The start and end densities are invariant under multiplication by $`9`$. On this invariant space let $`S`$ denote multiplication by $`3`$ on the mark and write $`+`$ and $`-`$ for its two eigenspaces. Put $`I=I_4,\ \Pi=II^*`$. At a fixed pair, the four lifts of $`2P`$ are $`P,9P,P+8A,9P+8A`$. Hence on this space $`2\Pi-1`$ acts by changing $`P`$ to $`P+8A`$, and $`S(2\Pi-1)`$ acts by changing $`P`$ to $`3P+8A`$ up to multiplication by $`9`$. Both $`S`$ and $`2\Pi-1`$ are commuting self-adjoint involutions. Consequently the projection
```math
\tfrac12(1+S(2\Pi-1))
```
keeps $`\Pi`$ on the plus part and $`1-\Pi`$ on the minus part. It preserves the mean and the support condition on $`\mathcal Z`$. Apply it to $`w=(U_4^*)^j v`$, writing the result as $`z`$.

For the minus part, $`I^*v_-`$ at marking order eight is negative for multiplication by $`5=-3\bmod8`$, since scalar negation is immaterial. Its squared norm is $`M/64`$. In fact after doubling there are eight equal atoms at different underlying pairs, in a space of $`M/4`$ equally likely states. Multiplication by $`3`$ moves these atoms off the original support, since the pairs have trivial projective stabilizers. The minus projection therefore divides the squared norm by two. On the order-sixteen subspace invariant under $`9`$, $`U_4`$ has image in $`I`$ and $`U_4^*`$ is isometric on $`I`$. Thus for $`j\ge1`$,
```math
w_-=U_4^* I (U_3^*)^{j-1} I^*v_- ,\qquad
  I^* w_-=(U_3^*)^j I^*v_- .
```
On this space $`U_3^*`$ multiplies squared norms by $`1/2`$. Subtracting the squared norm of the projection yields
```math
\|z_-\|^2=2^{-j} M/64 .                       \tag{5}
```

For the plus part $`I^* w_+=(U_3^*)^j I^*v_+`$ is invariant under all odd scalings. Reduce successively at $`d=3,2`$ by the same positive-subspace identity. Its norm after subtracting the mean equals that of
```math
(U_1^*)^{j-2} I_2^*I_3^* I^*v_+-1 .
```
Indeed $`U_d^*`$ on a pullback is isometric on the positive part, and the intervening pullback adjoints intertwine the operators. Let $`g`$ denote the density of the two equiprobable directed edges reached at depth two by slope $`0\bmod4`$, one per orientation. The projected input $`I_2^*I_3^* I^*v_+`$ is exactly $`(U_1^*)^2g`$, since these two steps give all the depth-four starts after forgetting the finer marking. Its initial density $`g`$ has squared norm $`3V/2=M/64`$.

Let $`D_1=\sqrt2 U_1^*`$ on edges and set
```math
p_j=\frac{\|D_1^j(g-1)\|^2}{3V/2}.
```
Combining the plus part with (5), and using Cauchy–Schwarz on a mean-one function supported on a set of measure at most $`\delta`$, gives
```math
\frac{1-\delta}{\delta}\le\|z-1\|^2
                  =2^{-j}\frac M{64}(1+p_j).
```
With $`j=a-8`$ this is
```math
2^a(1-\delta)\le12480(\ell-1)\ell^2\delta(1+p_j).          \tag{6}
```

## 4. Vertex densities and short walks

Let $`A_0`$ be the adjacency sum on lifted vertices and $`X=A_0/(2\sqrt2)`$. On the mean-zero subspace the spectrum of $`X`$ is contained in $`[-1,1]`$ by [`dyadic-deformations.md`](dyadic-deformations.md) §2. Write $`s,t`$ for the source and target pullbacks on edges. Put
```math
h_n=\frac{t^*D_1^n g}{\sqrt{V/2}},
       \qquad b_n=\|h_n-\operatorname{mean}(h_n)\|^2 .
```
One has
```math
h_{n+1}=2Xh_n-h_{n-1}\quad(n\ge1),\qquad
 p_{n+1}=\frac{p_n+b_n}{2},\qquad p_0\le1 .                        \tag{7}
```
For the first identity use $`U_1 s=t,\ 2U_1 t=tA_0-s`$. For the second use $`D_1^*D_1=\frac12+\frac32tt^*`$, directly by counting forward then backward steps at a fixed target. The normalizations differ by the factor three since the total vertex mass is $`V`$.

Let $`H`$ be the largest integer with
```math
4\cdot2^{2(H+2)}<\ell^3 .
```
For $`0\le n\le H`$ the $`2^{n+1}`$ paths of length $`n+2`$ from the two roots considered here have distinct endpoints with trivial projective stabilizer by §2. Thus $`\|h_n\|=1`$. In fact $`h_0`$ is proportional to the sum of the two vertex indicators, and $`h_n`$ has values smaller by $`2^{-n/2}`$ on its forward descendants.

We also need short walks based at these two depth-two vertices. Write $`B_d`$ for the nonbacktracking walk sum of length $`d`$ on vertices, with $`B_0=1`$. For $`k\le H`$ the only nonbacktracking paths of length $`2k`$ joining either vertex to itself or the other, up to the initial choice of representative, are the trivial paths at $`k=0`$ and one return at $`k=2`$ at each vertex. To see this, lift the walk to the degree-two tree based at the Gaussian root. Prepend the length-two path to its starting vertex and append the dual path from its ending vertex after the identifying isomorphism. The liftable endomorphism has norm $`2^{2k+4}<\ell^3/4`$, and so equals $`2^{k+2}`$ times a Gaussian unit. Thus the endpoints in the tree differ at most by the root action of $`i`$, with the same orientation. The image under $`i`$ is at distance four because the first directions differ. The geodesic to that image gives exactly one return of length four. In counting walks we use the actual choices of kernels at a representative, before passage to classes, as in [`dyadic-uniform.md`](dyadic-uniform.md) §2.

The same argument for a walk of length $`d\le n\le H`$ from a depth-two vertex to one of the forward endpoints of $`h_n`$, with $`d\equiv n\bmod2`$, uses total even length $`2+d+n+2\le2H+4`$. The distance in the tree is $`n`$ through the prescribed first direction or $`n+4`$ after applying $`i`$. Hence the only walk contributing is the unique length-$`n`$ geodesic.

## 5. A polynomial bound

Use $`T_k,U_k`$ for the Chebyshev polynomials of the first and second kind in this section only, so $`T_k(\cos\theta)=\cos(k\theta)`$ and $`U_{k-1}(\cos\theta)=\sin(k\theta)/\sin\theta`$. Put $`y=h_1-Xh_0`$. Then
```math
h_n=T_n(X)h_0+U_{n-1}(X)y\quad(n\ge1).
```
For $`1\le k\le H`$ we have the exact moments
```math
\|U_{k-1}(X)y\|^2
            =\frac12-\frac{1+{\bf1}_{k>2}-{\bf1}_{k=2}}{2^{k+2}} .
                                                                    \tag{8}
```
In fact the elementary tree identities $`B_1=A_0,\ B_2=A_0^2-3,\ B_d=A_0 B_{d-1}-2B_{d-2}`$ for $`d\ge3`$ give
```math
2T_d(X)=2^{-d/2}\left(B_d-\sum_{j=1}^{\lfloor d/2\rfloor}
                                            B_{d-2j}\right),\quad d\ge1 .
```
By the geodesic count of §4, $`\langle h_k,T_k(X)h_0\rangle=1/2`$. The return count gives $`\langle h_0,T_{2k}(X)h_0\rangle=2^{-k-1}({\bf1}_{k=2}-1-{\bf1}_{k>2})`$. Now expand $`\|h_k-T_k(X)h_0\|^2`$ using $`2T_k^2=1+T_{2k}`$.

For $`n\le H`$ use $`b_n\le1`$. Otherwise, on the mean-zero spectrum,
```math
b_n\le(1+0.708\lceil n/H\rceil)^2.                       \tag{9}
```
Indeed partition $`n`$ into $`\lceil n/H\rceil`$ positive lengths $`k_i\le H`$. The sine addition law gives $`|U_{n-1}(x)|\le\sum_i|U_{k_i-1}(x)|`$ on $`[-1,1]`$, including the endpoints by continuity. The triangle inequality in the spectral decomposition and (8) give (9). The norms in (8) are for the full vectors and thus bound the mean-zero projections.

For $`H\ge15`$ and $`31\le n\le34`$ we improve (9) to $`b_n<5.381`$. Use the even polynomial
```math
P(x)=\frac{101}{100000}\sum_{k=1}^{15}c_k U_{k-1}(x)^2,
```
with the coefficients in order
```math
\begin{split}
   (&-4523,-3910,-2392,-1530,-485,108,995,1201,\\
     &2005,2257,2693,2659,2761,1840,1498).
 \end{split}
```
The exact polynomial checks below give $`P(3/(2\sqrt2))>0`$ and
```math
(2-T_n(x)^2)P(x)\ge2U_{n-1}(x)^2\qquad(-1\le x\le1).
```
By completing the square this gives
```math
|T_n(x)u+U_{n-1}(x)v|^2\le 2|u|^2+P(x)|v|^2 .
```
Use this inequality on the mean-zero spectrum, then include the constant component on the right by the additional positivity check. By (8),
```math
b_n\le 2+\langle y,P(X)y\rangle
             =17632047297/3276800000 < 5.381 .
```

## 6. Finite comparison

Run with Python 3.10 or later, assertions enabled and the Python dependencies of [`dyadic-combined.md`](dyadic-combined.md) alongside.

```bash
python3 -B dyadic-forward.py
```

For the four polynomial checks put $`Y=x^2`$ and use $`2-T_n^2=1+(1-Y)U_{n-1}^2`$. Express the cleared difference in Bernstein coordinates on $`[0,1]`$. For a polynomial $`\sum_i a_i Y^i`$ of degree at most $`d`$ the coordinates are $`\sum_{i\le j}a_i\binom ji/\binom di`$ for $`0\le j\le d`$. The script multiplies by $`d!`$ and uses integer midpoint subdivision by de Casteljau's algorithm until all the coordinates are nonnegative. The four checks take $`20,12,12,20`$ final intervals, respectively.

Test (6) for each prime in (2) with $`\ell\equiv15\bmod32`$ for $`43\le a\le57`$. The program uses (7) with $`p_0`$ replaced by one and the stated upper bounds for $`b_n`$. First test with $`m=1`$ in (4). For the sixteen primes still needed at some level, compute $`a_\ell`$ directly via the quadratic character of $`4x^3+4x^2-8x+1`$ and use (4) again. Six possibilities remain, all at $`a=43`$,
```math
7727,\ 7759,\ 7823,\ 7919,\ 7951,\ 8111 .
```
At that layer $`H(R)<135`$ and $`W`$ equals the indicated prime by [`dyadic-combined.md`](dyadic-combined.md) §2. Apply the norm calculation of §3 there with 135 in place of 118. The case $`A\ge2k`$ is again impossible. On the compact region the coordinate bounds by cofactors give the box
```math
[0,20]\times[-18,18]\times[-14,14]\times[-15,15]
```
after allowing a change of overall sign. The six absolute norms have respectively $`84,86,72,90,86,82`$ representatives. On every vertex each representative has height greater than $`135`$, a contradiction. This proves (1).

The companion calculation is in [`dyadic-forward.py`](../checks/dyadic-forward.py).
