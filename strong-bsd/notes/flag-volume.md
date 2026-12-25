# An unweighted count of rational coordinates and real modular lifts

Take $`E:y^2+y=x^3+x^2-2x`$, of conductor $`389`$. Use the global minimal model as written. Let
```math
H(P)=\lim_{j\to\infty}4^{-j}h_x(2^jP),\qquad
 h_x(P)=\log\max(|a|,b)\quad\text{for }x(P)=a/b
```
in reduced terms with $`b>0`$. Write $`R`$ for the determinant on a free basis of the pairing with quadratic form $`H`$, $`\Omega`$ for the full real Néron period, and $`C_E=L''(E,1)/2`$. As in §5 of [`circle.md`](circle.md), the ranks are two, the Tamagawa product and rational torsion order are one. Fix the optimal parametrization $`\phi:X_0(389)\to E`$ with $`\phi(\infty)=O`$. Its sign does not matter below.

## 1. The count

For $`X>0`$ count **ordered pairs of rational $`x`$-coordinates** of nonidentity points $`P,Q\in E(\mathbb Q)`$. Each point is taken up to sign separately. Impose the following conditions.

* $`\pi h_x(P)\le X`$.
* The equation
```math
x(\phi(i e^u/\sqrt{389}))=x(2P),\qquad u>0
```
  has two distinct solutions $`u_-<u_+`$.
* $`u_-^2<\pi h_x(Q)/X<u_+^2`$.

Use $`N(X)`$ for this count. Each lift is an algebraic point of the modular curve, since the map to the $`x`$-line is finite over $`\mathbb Q`$. The parameters in the upper half-plane need not be algebraic. The parameter $`u`$ is hyperbolic distance along the lifted imaginary axis from $`i/\sqrt{389}`$. The count is finite, and
```math
\boxed{\displaystyle
       \frac{N(X)}{X^2}
       =\frac{C_E}{\Omega R}
          +O_E\left(\frac{(\log\log X)^2}{\sqrt{\log X}}\right).}    \tag{1}
```
In particular, given finite Sha, strong BSD for this curve asks whether the quadratic density of these pairs is its order. We do not determine that density independently here. Sections 5–6 give a different interpretation using sublattices and relaxed torsors.

## 2. A real arc traversed twice

Write $`\alpha=2\pi/\sqrt{389}`$, let $`a_n`$ be the Fourier coefficients of the normalized newform $`f`$, and set
```math
g(y)=\sum_{n\ge1}a_n e^{-\alpha n y},\qquad
 F(u)=\sum_{n\ge1}\frac{a_n}{n}e^{-\alpha n e^u}.
```
Let $`\Omega_0`$ be the period of $`E(\mathbb R)^0`$, so $`\Omega=2\Omega_0`$ since the discriminant is positive. The isogeny and Manin constant checks in [`finite-tests.md`](finite-tests.md) give the identification of the optimal quotient with $`E`$ and the pullback of the Néron differential with $`\pm 2\pi i f(z)dz`$. That note uses [Česnavičius, Theorem 1.2](https://arxiv.org/pdf/1703.02951). With a choice of sign, $`F(u)\bmod\Omega_0`$ is therefore the elliptic logarithm of $`\phi(i e^u/\sqrt{389})`$, by integration from the cusp at infinity.

The completed Mellin formula in §5 of [`circle.md`](circle.md) gives
```math
\begin{split}
 F(0)&=\alpha\int_1^\infty g(y)\,dy=0,\qquad
 F'(u)=-\alpha e^u g(e^u),\\
 C_E&=\alpha\int_1^\infty g(y)\log^2 y\,dy
          =\int_0^\infty 2u F(u)\,du .                            \tag{2}
 \end{split}
```
For the first formula use the central vanishing and sign $`+1`$. The last step is integration by parts with rapidly decreasing tail.

We need a sign check on the entire arc. For $`0\le z\le73/100`$, put $`A(z)=\sum_{n\ge1}a_n z^{n-1}`$. Then
```math
A'(z)<0,\qquad A(2/5)<0.                        \tag{3}
```
Here is a finite rational certificate. The first 27 coefficients are
```math
(1,-2,-2,2,-3,4,-5,0,1,6,-4,-4,-3,10,6,-4,-6,-2,5,
      -6,10,8,-4,0,4,6,4).
```
They follow by counting $`p-\#\{(x,y)\in\mathbb F_p^2:y^2+y=x^3+x^2-2x\}`$ at primes and using $`a_{pm}=a_pa_m-p a_{m/p}`$ with a zero term for noninteger $`m/p`$. For $`r=73/100`$ the Bernstein coefficients of the derivative through $`n=27`$, in degree 25 on $`[0,r]`$, obey
```math
\max_{0\le j\le25}
    \sum_{n=2}^{27}(n-1)a_n r^{n-2}
        \frac{\binom j{n-2}}{\binom{25}{n-2}}=-2 .
```
This finite comparison follows by substitution, taking zero binomials for $`j<n-2`$. Since the Bernstein basis is nonnegative and sums to one, it bounds the derivative polynomial above by $`-2`$. Using $`|a_n|\le2n`$, the remaining derivative has absolute value at most
```math
\frac4{(1-r)^3}-\sum_{n=2}^{27} 2n(n-1)r^{n-2}<\frac{191}{100}.
```
For $`z=2/5`$ the upper bound
```math
\frac2{(1-z)^2}+\sum_{n=1}^{27}(a_n-2n)z^{n-1}
                 <-4/100
```
gives the second comparison. This proves (3).

Since $`2/5<e^{-\alpha}<73/100`$, the function $`g(e^u)`$ has exactly one zero for $`u\ge0`$, changing from negative to positive. Hence $`F`$ is positive for $`u>0`$, strictly increasing to its maximum and then strictly decreasing to zero. At the maximum $`z=e^{-\alpha e^u}<2/5`$, so
```math
\max F\le z-z^2+\frac{2z^3}{1-z}<\frac12.
```
On the identity component,
```math
\Omega_0\ge2\int_2^\infty\frac{dx}{\sqrt{4x^3+4x^2-8x+1}}
                \ge\frac4{\sqrt{14}}>1 .
```
Thus this arc lies strictly within a half period. For a nonidentity $`P`$, put $`\theta(P)\in[0,\Omega_0)`$ equal to the logarithm of $`2P`$ modulo $`\Omega_0`$ and $`\tau(P)=\min(\theta(P),\Omega_0-\theta(P))`$. We have $`2P\in E(\mathbb R)^0`$ and $`\tau(P)>0`$ by absence of torsion. The two positive lifts in §1 exist precisely for $`0<\tau(P)<\max F`$, and the interval between them is exactly
```math
\{u>0:\tau(P)<F(u)\}.                    \tag{4}
```
A double root at the maximum contributes no interval. This proves finiteness in §1 by bounded height in each coordinate.

## 3. Equidistribution and spacing

Use the height disk $`H(P)\le T`$ in $`M=E(\mathbb Q)`$, counting both signs. Its cardinality is
```math
\frac{\pi T}{\sqrt R}+O_E(\sqrt T+1)                 \tag{5}
```
by enclosing the disk in fundamental cells of the fixed lattice. For any interval $`I`$ modulo $`\Omega_0`$, uniformly for large $`T`$,
```math
\#\{P\in M:H(P)\le T,\ \theta(P)\in I\}
       =\frac{|I|}{\Omega_0}\frac{\pi T}{\sqrt R}
                       +O_E\left(\frac{T}{\sqrt{\log T}}\right),  \tag{6}
```
taking $`\theta(O)=0`$.

For an elementary proof, near $`O`$ the local expansion of the $`x`$-coordinate in the elliptic logarithm has pole order two, so
```math
\tau(P)\gg_E \exp(-C H(P))\qquad(P\ne O)              \tag{7}
```
using $`h_x(2P)=4H(P)+O_E(1)`$. Fix a free basis $`P_1,P_2`$. In a row of the disk with fixed $`P_2`$ coefficient the $`P_1`$ coefficients form an integer interval. At frequency $`m\ge1`$ the exponential sum in that row is $`O_E(\exp(C' m^2))`$ by the geometric sum and (7) for $`mP_1`$. There are $`O_E(\sqrt T+1)`$ rows. The Erdős–Turán discrepancy bound through $`\lfloor c_0\sqrt{\log T}\rfloor`$, for a sufficiently small constant $`c_0>0`$, gives (6), since the frequency errors total $`O_E(T^{3/4}\log\log T)`$ on decreasing $`c_0`$. The endpoints make no difference to the estimate since the logarithm map on $`M`$ is injective.

For integers $`j`$ sufficiently large, $`F(u)\ll_E e^{-\alpha e^j}`$ for $`u\ge j`$, by its defining series. The set
```math
\{P\ne O:H(P)\le T,\ \tau(P)<\sup_{u\ge j}F(u)\}
```
therefore has size
```math
O_E(1+T e^{-j})                                 \tag{8}
```
and is empty if $`e^j>C_1(T+1)`$. Indeed each such point has $`H(P)\gg_E e^j`$ by (7). Two distinct such points have $`H(P-P')\gg_E e^j`$ by the same bound and the triangle inequality on the circle. Pack disks of radius a small constant times $`e^{j/2}`$ in a disk of radius $`\sqrt T+O_E(e^{j/2})`$. This proves (8).

## 4. Passing to the integer count

First replace $`h_x`$ by $`H`$ in §1 and put $`T=X/\pi`$. Count the signed points temporarily, retaining both signs in each coordinate. At fixed $`Q\ne O`$, (4) tests whether $`\theta(P)`$ lies in a union of two intervals of total length $`2F(\sqrt{H(Q)/T})`$, excluding zero. For $`u=\sqrt{H(Q)/T}\le J=\lceil2\log\log T\rceil`$, the total error on applying (6) is $`O_E(T^2 J^2/\sqrt{\log T})`$ by (5). For the remainder split $`u`$ into intervals $`[j,j+1)`$. Each contains $`O_E(T(j+1))`$ possible $`Q`$ by (5). Thus (8) bounds the tail by
```math
O_E(T^2(J+1)e^{-J}+T(\log T)^2).
```
The corresponding main-term tail with weight $`2F(u)/\Omega_0`$ is smaller on the required scale. Partial summation in (5) gives
```math
\sum_{Q\ne O} F(\sqrt{H(Q)/T})
            =\frac{\pi T}{\sqrt R}\int_0^\infty 2u F(u)\,du
                                      +O_E(\sqrt T+1).
```
Here $`\int_0^\infty(1+u)|F'(u)|du<\infty`$. Divide the signed count by four for the two independent signs. Equations (2) and (6) give the main term
```math
\frac14\frac{2}{\Omega_0}
                 \left(\frac{\pi T}{\sqrt R}\right)^2 C_E
                         =\frac{X^2 C_E}{\Omega R}.
```

Finally $`h_x-H=O_E(1)`$. For $`P`$ in either disk, (7) and the rapid tail of $`F`$ imply $`u_+(P)=O_E(\log(T+2))`$ whenever the lifts exist. The outer disk changes by $`O_E(\sqrt T+1)`$ points, each admitting at most $`O_E(T(\log T)^2)`$ choices of $`Q`$. For every remaining $`P`$, the inner test changes only within bounded height distance of its two boundaries, at a cost of $`O_E(\sqrt T\log T+1)`$ points by (5). All changes together cost $`O_E(T^{3/2}(\log T)^2)`$. This proves (1).

## 5. A second expression using flags of sublattices

For this section let $`E/\mathbb Q`$ be any elliptic curve of rational and analytic ranks two and assume finite Sha of order $`h`$. Put $`d=\#M_{\rm tors}`$. Keep the height, regulator and $`C_E`$ conventions above. At an integer $`q\ge1`$, take
```math
B_q=\prod_{p^v\parallel q}E(\mathbb Q_p)/E_v(\mathbb Q_p),\qquad
 \Lambda_q=\ker(M\to B_q),\qquad i_q=[M:\Lambda_q].
```
Here $`E_v(\mathbb Q_p)`$ denotes the kernel of reduction modulo $`p^v`$ at the identity of the Néron model. Use the empty product at $`q=1`$. On a global minimal model, for $`P\ne O`$ the condition $`P\in\Lambda_q`$ is equivalent to $`q\mid b_P`$, where $`b_P^2`$ is the denominator of $`x(P)`$. This is the formal parameter criterion at the origin, including at bad primes.

Let $`J_q`$ be the group of global torsors locally trivial off $`q`$, including at infinity, whose local characters factor through $`B_q`$. Let $`\Psi_q`$ consist of characters of $`B_q`$ trivial on $`M`$. By the finite local quotient argument in §1 of [`volume.md`](volume.md) and §1 of [`character-flow.md`](character-flow.md), localization from $`J_q`$ onto $`\Psi_q`$ has fibers of size $`h`$, so
```math
\#J_q=h\,\#B_q/i_q .
```
One can test a single prescribed fiber over $`\Psi_q`$, or average the counts over all those characters. Denote this average number of lifts by $`h_q`$, so $`h_q=h`$.

Write $`\bar\Lambda_q`$ for the projection to the free Mordell–Weil lattice and $`t_q=\#(\Lambda_q\cap M_{\rm tors})`$. Consider finite-index flags
```math
L_1\subseteq\cdots\subseteq L_\ell
                              \subseteq\bar\Lambda_q.
```
For $`d=1`$ this amounts to imposing $`q\mid b_P,b_Q`$ on a basis $`P,Q`$ of $`L_\ell`$, with basis changes allowed. Set $`k=[\bar\Lambda_q:L_1]`$. The area $`A(L_1)`$ in the Euclidean metric of $`H`$ and the following size satisfy
```math
A(L_1)=\sqrt R\,\frac{i_q t_q}{d}\,k,\qquad
 U=\frac{A(L_1)\,\#J_q\, q}{t_q\,\# B_q}
                         =\frac{h\sqrt R}{d}\,kq .                \tag{9}
```
The index factor follows by projecting modulo torsion, as the full preimage of $`\bar\Lambda_q`$ contains $`\Lambda_q`$ with index $`d/t_q`$.

For $`\ell=3`$ and any smooth compactly supported $`\Phi`$ on the positive reals, the rank and finiteness assumptions in this section give
```math
\frac{1}{T^2}\sum_{q,\ {\rm flags}} h_q\,q\,a_q\,\Phi(U/T)
     =\zeta(2)^3 \left(\int_0^\infty x\Phi(x)\,dx\right)
           \frac{C_Ed^2}{hR}+O_{E,\Phi}(T^{-1/2}).               \tag{10}
```
Here $`a_q`$ is the actual coefficient of $`L(E,s)`$, including bad prime powers. For $`\Re s>5/2`$, the Dirichlet series of the sizes with the same weights is
```math
h(h\sqrt R/d)^{-s}
                   [\zeta(s)\zeta(s-1)]^\ell L(E,s-1).
```
Indeed a planar lattice has $`\sigma_1(m)`$ sublattices of index $`m`$ by triangular normal form. The successive indices multiply to $`k`$, giving $`\ell`$ copies of that divisor series. For $`\ell=3`$ the triple pole at $`2`$ loses two orders from the central double zero. Mellin inversion and a shift to $`\Re s=3/2`$ give (10) by polynomial vertical growth on the strip and rapid decay of the Mellin transform. This uses no hypothesis concerning noncentral zeros.

## 6. A positive grouping for conductor 389

The individual coefficients in (10) have signs. For $`389`$ take $`\ell=1`$ instead and use
```math
K(x)=\int_x^\infty \log(y/x)e^{-\alpha y}\,dy,\qquad
 \Phi(x)=x^{-2}K(x),\qquad
 B(u)=\int_u^\infty(v-u)e^v g(e^v)\,dv .
```
The sum at fixed $`T>0`$ converges absolutely by the exponential tail in $`x`$. For every real $`u`$,
```math
B(u)=\sum_{q\ge1}\frac{a_q}q K(qe^u).
```
The function $`e^v g(e^v)`$ is even by Fricke symmetry and has integral zero by central vanishing. Thus $`B`$ is even, by differentiating and using $`B'(0)=0`$. For $`u\ge0`$,
```math
B(u)=\frac1\alpha\int_u^\infty F(v)\,dv>0,
       \qquad \int_{\mathbb R}B(u)\,du=\frac{C_E}{\alpha}
```
by (2)–(3). Consequently, grouping (9) by the index $`k`$ gives the exact identity
```math
\frac1{T^2}\sum_{q,\ L_1} h_q q a_q\Phi(U/T)
       =\frac1{hR}\sum_{k\ge1}\frac{\sigma_1(k)}{k^2}
             B\big(\log(kh\sqrt R/T)\big)
       \longrightarrow\frac{\zeta(2) C_E}{\alpha h R}.           \tag{11}
```
Every grouped term is strictly positive. The limit follows by partial summation of
$`\sum_{k\le x}\sigma_1(k)=\zeta(2)x^2/2+O(x\log(2x))`$,
using the rapid decay of $`B`$ and its derivatives at both ends.

The positive grouping loses the individual reduction kernels once (9) is used. It does not give an independent evaluation of (1) or (11). In particular (1) uses the full real modular arc and contains no explicit torsor multiplicity, whereas (11) builds in that multiplicity through finite duality. Equating the density in (1) to $`h`$ still requires a separate arithmetic argument.

The companion calculation is in [`circle-389.py`](../checks/circle-389.py).
