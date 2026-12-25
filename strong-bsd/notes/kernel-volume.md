# Positive reduction probabilities and the real coefficient in rank two

Work on a global minimal model of an elliptic curve $`E/\mathbb Q`$, with analytic and rational ranks two. Put
```math
M=E(\mathbb Q),\quad d=\#M_{\rm tors},\quad
 H(P)=\lim_{j\to\infty}4^{-j}h_x(2^jP),\quad
 C_E=L''(E,1)/2.
```
Here $`h_x`$ is the logarithmic projective height of the $`x`$-coordinate, with $`h_x(O)=0`$. Write $`R`$ for the determinant on a free basis of the bilinear form with quadratic form $`H`$, $`\Omega`$ for the full real Néron period and $`c`$ for the product of Tamagawa numbers. Assume that
```math
\frac{L(E,1+s)}{s^2}
 \quad\text{has no zero on}\quad
 |s-a|\le a+\frac1{32},\qquad a=\frac9{16}.                    \tag{1}
```
This last condition holds for $`E:y^2+y=x^3+x^2-2x`$ by §5 of [`circle.md`](circle.md). Indeed the part with $`\Re s\le1/2`$ satisfies
$`|s|^2\le a+(a+1/32)^2-a^2<1`$, the gamma factor is regular there, and the rest is in the half-plane of absolutely convergent Euler product. The same section gives the ranks and $`c=d=1`$ in that example.

We give a positive mass, defined by finite sums of ordinary rational coordinates, finite local counts and an integral, with limit
```math
\frac{C_E d^2}{\Omega c R}.             \tag{2}
```
The limit is a theorem under (1) and the ranks above. Identifying it independently with the order of Sha remains open. No finiteness assumption on Sha or global Riemann hypothesis enters the limit calculation.

## 1. Positive exponents on whole local factors

For integers $`n\ge1`$, use
```math
X_n=e^{128n},\quad H_n=\sum_{j=1}^n j^{-1},\quad
 w_n(u)=e^{-au}\sum_{j=0}^n\frac{(au)^j}{j!},\quad
 w_p=w_n(\log p)\quad(p\le X_n),
```
and set $`w_p=0`$ beyond $`X_n`$. Write $`L_p=L_p(E,1)`$, and let $`b_{p,k}`$ be the sum of the $`k`$-th powers of the inverse roots of the local Euler polynomial, padded with zeros at bad primes. Put
```math
B_n=\exp\left(\sum_{p^k\le X_n}
     \frac{b_{p,k}}{k p^k}w_n(k\log p)-\sum_{p\le X_n}w_p\log L_p\right).
```
There exists $`\eta>0`$ such that
```math
C_n:=a^{-2} e^{2H_n}B_n\prod_{p\le X_n}L_p^{w_p}
      = C_E(1+O_E(e^{-\eta n})),\qquad B_n\longrightarrow\sqrt2.    \tag{3}
```

Indeed the holomorphic logarithm of the quotient in (1), real at $`a`$, is real along $`[0,a]`$. Its Taylor polynomial of degree $`n`$ at $`a`$, evaluated at zero, gives $`\log C_E`$ with exponentially small error. Near $`a`$ one can differentiate the Euler logarithm term by term. The contribution from $`-2\log s`$ is $`-2\log a+2H_n`$, and each prime power acquires its weight $`w_n(k\log p)`$. For $`u\ge0`$,
```math
w_n(u)\le18^n\exp(-17u/32)
```
by multiplying the $`j`$-th summand by $`18^{n-j}`$ and extending the resulting exponential series. Since $`|b_{p,k}|\le2p^{k/2}`$, the tail beyond $`X_n`$ costs $`O(18^n X_n^{-1/32})`$.

The second assertion in (3) is optional for the exponential estimate. The terms $`k\ge3`$ in $`\log B_n`$ tend to zero by absolute domination. The first powers cancel. At good primes the second powers have $`b_{p,2}/p=a_p^2/p-2`$, of prime mean $`-1`$ by Sato–Tate, including the CM case. For $`k=1,2`$ one may replace
$`\mathbf1_{p^k\le X_n}w_n(k\log p)`$ in such a bounded-coefficient prime harmonic sum by $`\mathbf1_{\log p\le n/(ka)}`$ at cost $`o(1)`$. To see this, on $`\log p\le128n`$ and outside a relative $`n^{-1/4}`$ neighborhood of the transition, the error is $`O(e^{-c_0\sqrt n})`$ by the Poisson tail bound. The transition has prime harmonic mass $`o(1)`$ by Mertens' theorem. Thus
```math
\log B_n=-\tfrac12
   \sum_{n/(2a)<\log p\le n/a,\ p\ {\rm good}}
       (a_p^2/p-2)/p+o(1)\longrightarrow\tfrac12\log 2
```
by partial summation. Finitely many bad primes contribute $`o(1)`$. Equivalently the weights before truncation are survival probabilities for a gamma variable of shape $`n+1`$ and rate $`a`$. They average the logarithms of sharp whole-prime products.

## 2. A finite experiment with rational coordinates

Use the good primes $`p>2`$ in
```math
{\cal P}_n=\{p:n/4<\log p\le n/2,\ p>2,\ p\ {\rm good}\},
 \quad W_n=\sum_{p\in{\cal P}_n}\frac{w_p}{p},\qquad m=n^2.
```
Then $`W_n\to\log 2`$ by the same tail bound and Mertens' theorem. Work with $`n`$ sufficiently large. For $`T\ge1`$, define the finite sums
```math
F_p(T)=\sum_{\substack{P\in M\\ h_x(P)\le T(\log p)^2}}
             e^{-\pi h_x(P)/T},\qquad
 D_p(T)=\sum_{\substack{P\in M\\ h_x(P)\le T(\log p)^2\\
                          P\bmod p=O}}
             e^{-\pi h_x(P)/T}.
```
Both contain $`O`$ with weight one. For a finite rational point the local test means that $`p`$ divides the denominator of $`x(P)`$. These sums can be defined by listing reduced rational $`x`$-coordinates in a finite box and testing the equation. They require no basis of $`M`$.

Use the observable ratio $`I_p=F_p(p^4)/D_p(p^4)`$, and independently for $`0<t\le n`$ take
```math
T_p=\frac{m W_n p I_p}{t},\qquad
 A_p(t)=\frac{D_p(T_p)-1}{F_p(T_p)}.
```
Thus $`A_p(t)`$ is the probability of sampling a **nonidentity rational point** reducing to the identity, with point weights as in $`F_p`$. Its $`m`$-th power is the success probability for $`m`$ independent trials. Put
```math
V_n(t)=C_n\prod_{p\in{\cal P}_n}(I_pA_p(t))^{m w_p}.
                                                               \tag{4}
```
Here $`C_n`$ always means the finite expression on the left of (3). In particular each local factor in the active interval is
```math
\left[\frac p{N_p}(I_p A_p(t))^m\right]^{w_p},
       \qquad N_p=\#E(\mathbb F_p).
```
All factors are positive for sufficiently large $`n`$, as will also follow below. We claim that, for some $`\kappa>0`$,
```math
\begin{split}
 V_n(t)&= C_E e^{-t\sqrt R/d}
               (1+O_E(e^{-\kappa n}))\qquad (0<t\le n),\\
 \frac1{\Omega c}\int_0^n t V_n(t)\,dt
          &=\frac{C_E d^2}{\Omega c R}+O_E(e^{-\kappa n}).
 \end{split}                                                    \tag{5}
```
The integral is understood as an improper integral at zero. The sharp height windows give piecewise continuous functions on every compact subinterval of $`0<t\le n`$.

## 3. Prime counts for small reduction images

Let $`\Lambda_p=\ker(M\to E(\mathbb F_p))`$, $`i_p=[M:\Lambda_p]`$. Rational torsion injects at a good prime $`p>2`$ by the formal logarithm. Consequently $`\Lambda_p`$ projects isomorphically to a sublattice of $`M/M_{\rm tors}`$ of index $`i_p/d`$. In the Euclidean metric of $`H`$ its covolume is $`i_p\sqrt R/d`$. Its shortest squared length satisfies
```math
c_1\log p\le \lambda_1(\Lambda_p)^2
                            \le c_2 i_p                           \tag{6}
```
with positive constants depending only on the curve. The lower bound uses divisibility of the denominator by $`p^2`$, the bounded difference $`h_x-H=O_E(1)`$ and the positive minimum of $`H`$ on the nonzero free lattice. The upper bound follows from the planar lattice point theorem.

For $`u\ge1`$, every prime with $`i_p\le u`$ therefore divides the product of nonzero denominators of the $`x`$-coordinates of points with $`0<H(P)\le c_2u`$. There are $`O_E(u)`$ such points by a disk count on the fixed lattice, each with logarithmic denominator $`O_E(u)`$. Thus
```math
\#\{p>2\ {\rm good}: i_p\le u\}\ll_E u^2,\qquad
 \sum_{\substack{p>Y\\p>2\ {\rm good}}}\frac1{p i_p}\ll_E Y^{-1/2}
                  \quad(Y\ge2).                                \tag{7}
```
For the second estimate, on $`Z<p\le2Z`$ the terms $`i_p>\sqrt Z`$ cost $`O(Z^{-1/2})`$. On dyadic ranges $`u/2<i_p\le u`$ below $`\sqrt Z`$, the first estimate bounds the cost by $`O_E(u/Z)`$. Sum both geometric series. This uses no distribution theorem for reductions of a Mordell–Weil basis.

## 4. Uniform lattice estimates

Set $`\lambda=\sqrt R/d`$. Whenever $`q=T\log p/i_p^2\ge1`$ and $`T\ge1`$, we have
```math
\begin{split}
 F_p(T)&=(T/\lambda)(1+O_E(\epsilon_p(T))),\\
 D_p(T)&=(T/(\lambda i_p))(1+O_E(\epsilon_p(T))),\\
 \epsilon_p(T)&=T^{-1}+e^{-c_3 q}+e^{-c_3(\log p)^2}              \tag{8}
 \end{split}
```
for a constant $`c_3>0`$. First use the full Gaussian and $`H`$. For a planar lattice the dual is its rotation by a right angle divided by its covolume, so the shortest squared length of the dual for $`\Lambda_p`$ is $`\gg_E\log p/i_p^2`$ by (6). The fixed lattice of $`M/M_{\rm tors}`$ has the same lower bound by (6), and has multiplicity $`d`$ in the sum. Poisson summation gives the stated leading terms. The relative errors are $`O_E(e^{-c_3 q})`$ by packing dual points in annuli of width their minimum distance. Changing $`H`$ to $`h_x`$ multiplies each summand by $`1+O_E(1/T)`$. Finally the omitted tails are bounded by $`e^{-\pi(\log p)^2/2}`$ times the corresponding full sums at $`2T`$. This proves (8).

By the Hasse bound $`i_p\le N_p\ll p`$. Applying (8) at $`T=p^4`$ now gives $`I_p=i_p(1+O_E(p^{-4}))`$ on the active interval. For $`T_p`$ in §2,
```math
q\gg_E \frac{m\log p}{t}\gg n^2,\qquad
 T_p^{-1}\ll_E\frac{t}{m p i_p}.
```
Using (8) in the definition of $`A_p`$, uniformly on the test interval,
```math
I_pA_p(t)=
  1-\frac{\lambda t}{m W_n p}
  +O_E\left(p^{-4}+\frac{t}{m p i_p}+e^{-c_4n^2}\right).          \tag{9}
```
In particular the omission of the single point $`O`$, whose weight is exactly one, supplies the first-order term. The bound proves positivity for all sufficiently large $`n`$.

Taking logarithms, the sum of the errors in (9) with multipliers $`m w_p`$ is at most
```math
O_E\left(n^2 e^{-3n/4}+n e^{-n/8}
               +n^2e^{n/2-c_4n^2}\right)
```
by (7). The quadratic cost from the displayed first-order term is
$`O_E((t^2/m)\sum_{p>e^{n/4}}p^{-2})=O_E(e^{-n/4})`$. The linear sum is exactly $`-\lambda t`$. Equation (3) proves the first line of (5). Integrate, using
$`\int_0^\infty te^{-\lambda t}\,dt=1/\lambda^2`$ and reducing $`\kappa`$ if necessary, to obtain the second.

## 5. What would still be needed

The proof also works with $`I_p=i_p`$. Put $`j_p=N_p/i_p`$. In that version the local factor inside brackets in §2 becomes
```math
\frac p{j_p} A_p(t)(i_p A_p(t))^{m-1}.
```
If Sha is finite of order $`h`$, §1 of [`volume.md`](volume.md) gives $`h j_p=\#J_{\{p\}}`$ for the relaxed torsor group. Substituting that identity alone returns (4). In particular the independent trials in (4) do not impose compatibility among local torsors at distinct primes. This is a real limitation of the construction. Multiplying $`C_n`$ by an arbitrary positive constant would preserve the entire argument for (9) and rescale the integrated mass by that constant. Only the analytic calculation of the precise local product fixes that normalization here. An independent arithmetic determination of the mass for $`E/\mathbb Q`$ would have to use additional information.
