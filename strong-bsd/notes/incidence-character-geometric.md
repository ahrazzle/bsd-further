# A ratio of two rational congruence counts in every rank

Fix an elliptic curve $`E/\mathbb Q`$ in global minimal Weierstrass form and let $`F(X,Y,Z)`$ be its homogeneous cubic as in [`incidence-character-lines.md`](incidence-character-lines.md). Write $`r`$ for the rational rank, $`b`$ for the analytic rank, $`C_E=L^{(b)}(E,1)/b!`$, $`R_E`$ for the regulator of the full logarithmic abscissa height, $`d_E`$ for the rational torsion order, $`c=\prod_p c_p(E)`$ and $`\Omega_E`$ for the full real period. The empty regulator is one.

We give a single sequence of rational numbers computed from $`F`$. Neither rank, the conductor, the bad primes, the elliptic $`L`$-coefficients nor a list of rational points are needed as inputs. We use the local identities and the discriminant estimates of [`incidence-character-lines-finite.md`](incidence-character-lines-finite.md), called the finite note. The line count below is unconditional. For the second count we assume the Riemann hypothesis for $`L(E,s)`$, as in the December elliptic RH manuscript at https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf. A different construction in [`incidence-character-reciprocal.md`](incidence-character-reciprocal.md) drops that hypothesis at the cost of a Dirichlet inversion and identifying the primes of the discriminant.

## 1. The same counts on planes and on the full space

For $`q\ge1,\ m\in\mathbb Z^3`$ put
```math
J_q(m)=\frac{1}{q^2\phi(q)}
         \sum_{\substack{v\bmod q\\m\cdot v=0\bmod q}}
              \sum_{\substack{d\mid q\\d\mid F(v)}}d\,\mu(q/d).      \tag{1}
```
Here $`\mu`$ is the Möbius function, $`\phi`$ Euler's totient and the vector $`v`$ runs over **all** triples on the indicated plane. At $`m=0`$ the plane condition is empty. Thus (1) is (3) of the finite note by the Ramanujan sum identity. In particular $`J_1(m)=1`$.

We use two weights. With $`K\ge6`$ an integer set
```math
B_K(x)=Kx(1-x)_+^{K-1}\quad(x>0),\qquad D=-x\partial_x ,
```
and define
```math
W_{K,X,P}(q)=\sum_{1\le l\le X/q}\frac1l
                            [P(D)B_K](lq/X).
```
Here $`X>0`$ is a scale and $`P`$ a polynomial of degree at most four. Endpoints pose no difficulty because the first four derivatives vanish at 1. The weights are rational for rational input and vanish for $`q\ge X`$. Use
```math
P_2(z)=z^2(1-9z^2),\qquad P_0(z)=1-3z .
```
For integer $`n\ge6`$ take $`M=2^n`$ and
```math
S_n=\sum_{\substack{m\ {\rm primitive}/\{\pm1\}\\
                                      \|m\|_\infty\le M}}
                     \sum_{q\ge1} W_{n+20,M^{12},P_2}(q)J_q(m).    \tag{2}
```

For the other count first compute the rationals
```math
\begin{split}
  u_n&=\sum_{h=1}^n\frac{1}{h2^h},\qquad
  v_n=6\sum_{h=0}^{n-1}\left(\frac1{3h+1}-\frac1{3h+2}\right),\\
  j_n&=\left\lfloor n\left(v_n-1+\frac1{2u_n}\right)\right\rfloor,\qquad
  X_I=2^{j_n}\prod_{h\in I}(1+h/n)
                      \quad(I\subseteq\{1,\ldots,n\}).
 \end{split}
```
Use
```math
Z_n=2^{-n}\sum_I\sum_{q\ge1} W_{n,X_I,P_0}(q)J_q(0),\qquad
   \mathcal T_n=-3\left(\sum_{h=1}^n h^{-2}\right)\frac{S_n}{Z_n}.  \tag{3}
```
Omit any terms with zero denominator. Only finitely many can occur under the hypothesis above.

**Result.** With $`a=(2\pi/\sqrt3)\log2`$, one has
```math
\boxed{\begin{aligned}
 S_n&=\frac{d_E^2}{6\zeta(2)R_E}\frac{(an)^r}{r!}
                                             (1+O_E(n^{-1/2})),\\
 Z_n&=-\frac{c}{2C_E}\frac{(an)^b}{b!}
                                             (1+O_E(n^{-1}\log n)),\\
 \mathcal T_n&=\frac{C_E d_E^2}{cR_E}
                  \frac{b!}{r!}(an)^{r-b}(1+O_E(n^{-1/2})).
 \end{aligned}}                                                     \tag{4}
```
Consequently, assuming finiteness of Sha, the **rank and leading-term assertions together** are equivalent to
```math
\lim_{n\to\infty}\mathcal T_n
                                 =\Omega_E\#\mathrm{Ш}(E/\mathbb Q).       \tag{5}
```
Indeed existence of a finite positive limit forces $`r=b`$ by (4), and then its prescribed value is the remaining leading-term equality. An independent proof of (5) remains open. The purpose of the two different dilation scales is to cancel powers and factorials without supplying the rank to the computation.

## 2. The line count

For the Mellin convention $`\int_0^\infty f(x)x^s\,dx/x`$, integration by parts gives $`D\leftrightarrow s`$, and the transform of $`B_K`$ is
```math
\beta_K(s)=\prod_{h=1}^K\frac{h}{s+h}.
```
For fixed $`0<\delta<1`$ and any fixed positive integer $`A`$, uniformly on $`-\delta\le\Re s\le3`$, $`K\ge A`$,
```math
|\beta_K(s)|\ll_{\delta,A}
                    K^\delta(1+|\Im s|)^{-A}.                      \tag{6}
```
Use the first $`A`$ factors for vertical decay and bound the others by $`h/(h-\delta)`$.

Write $`\mathcal J_m(s)=\sum_q J_q(m)q^{-s}`$. The sum for a single line in (2) is the Mellin integral, on $`\Re s=3`$, of
```math
M^{12s}\beta_{n+20}(s)P_2(s)\zeta(1+s)\mathcal J_m(s).
```
The initial expansions converge absolutely since $`|J_q|\le q`$. For large $`n`$ shift to $`-\delta`$, with $`\delta=3/8`$ for a line meeting the cubic in three distinct geometric points, and $`\delta=1/8`$ otherwise. The argument of §2 of the finite note applies in every rank. In particular its local identity is
```math
(1-p^{-2-3s})\mathcal J_{p,m}(s)=
      1-p^{-1-s}+p^{-2-2s}+(1-p^{-1-s})
                           \sum_{h\ge1}H_h p^{-h(1+s)}
```
where $`H_h`$ counts projective roots of the restricted binary cubic modulo $`p^h`$. The factors of $`P_2`$ remove the pole at $`-1/3`$ and leave at most a simple pole at 0 in the integrand. The denominator $`\zeta(1+s)`$ in the factorization of $`\mathcal J_m`$ cancels. The residue at zero is $`u(m)/\zeta(2)`$, with
```math
u(m)=
 \begin{cases}
     1/\prod_i\mu_i!, & \text{if all intersection points are rational,
                                      of multiplicities }\mu_i,\\
     0, &\text{otherwise}.
 \end{cases}
```
In particular this includes the lines with collisions at bad primes.

To see the uniformity needed for this shift, put $`H_m=2+\|m\|_\infty`$. The distinct-root estimate of the finite note for $`\zeta(1+s)\mathcal J_m(s)`$ on the new line costs $`O_{E,\epsilon}(H_m^{3\delta+\epsilon})`$ times a fixed vertical polynomial. It comes from the degree-six discriminant bound, the indices of the cubic orders and convexity for Dedekind zeta functions of degree at most three. For repeated roots the corresponding cost is $`O_{E,\epsilon}(H_m^\epsilon)`$ times a fixed vertical polynomial. These bounds concern local factors and their continuations independently of the elliptic curve's rank. There are $`O(M^3)`$ distinct-root directions, while a repeated rational line is determined by its rational point of tangency, of height $`O_E(1+n)`$ by (20) of the lines note. Thus the latter count is $`O_E((1+n)^r)`$, also covering flexes. By (6) the total error in the two shifts is bounded by
```math
\ll_{E,\epsilon} (1+n)^{r+1}
       \left(M^{3+9/8+\epsilon-12\cdot3/8}+M^{\epsilon-12/8}\right).
```
Taking $`\epsilon`$ small, we have proved
```math
S_n=\frac1{\zeta(2)}
                 \sum_{\substack{m\ {\rm primitive}/\{\pm1\}\\
                                   \|m\|_\infty\le M}}u(m)
                         +O_E(2^{-n/4}).                          \tag{7}
```

Each ordered pair $`P,Q`$ of rational points, including equal points, determines the line cutting out $`P,Q,-P-Q`$. Each line occurs $`6u(m)`$ times. As in §6 of [`incidence-character-lines.md`](incidence-character-lines.md), the hyperplane of divisors containing the origin in $`|3O|`$ pulls back on $`E^2`$ to the sum of $`P=O,\ Q=O,\ P+Q=O`$. The line height consequently satisfies
```math
\log\|m\|_\infty
         =\tfrac12\big(H(P)+H(Q)+H(P+Q)\big)+O_E(1)
```
for the full canonical $`x`$-height $`H`$. On the free part in orthonormal coordinates the form is $`\|v\|^2+v\cdot w+\|w\|^2`$ of determinant $`(3/4)^r`$. The dimension is $`2r`$, the product lattice has covolume $`R_E`$, and there are $`d_E^2`$ torsion choices. At parameter $`n\log2`$ the ellipsoid volume is $`(an)^r/r!`$. Covering by fundamental cells changes the count by $`O_E(n^{r-1/2})`$ for $`r>0`$, absorbing the bounded change in height. When $`r=0`$ all the finitely many directions occur eventually. This proves the first line of (4).

## 3. The zero frequency

By (6) of the lines note,
```math
\mathcal J_0(s)=
                \frac{\zeta(3s)}{L(E,1+s)}J_*(s),\qquad J_*(0)=c.   \tag{8}
```
Here $`J_*`$ is the finite correction before deleting any bad primes. It is bounded on a closed strip $`-\eta\le\Re s\le3`$ for small $`\eta>0`$, since the only possible local denominators there are inverse bad Euler polynomials, with roots to the left. Define
```math
H_n(s)=2^{j_n s}\beta_n(s)
                      \prod_{h=1}^n\frac{1+(1+h/n)^s}{2}.
```
The Mellin integral for $`Z_n`$ on $`\Re s=3`$ has integrand
```math
H_n(s)(1-3s)\zeta(1+s)\mathcal J_0(s).          \tag{9}
```
The pole at $`1/3`$ is removable. The smoothing by the sets $`I`$ is useful here because of the other poles on the imaginary axis.

We record the estimates justifying localization near $`s=0`$. By elliptic RH, uniformly for $`1/n\le\sigma\le3`$,
```math
|L(E,1+\sigma+it)|^{-1}
              \le (2+|t|)^{C\log(2n)}                            \tag{10}
```
for a constant depending only on the curve. For a proof use the completed function centered at one. Its Hadamard product pairs opposite zeros, with constant exponential factor by the functional equation after removing the central power. Compare the modulus at $`s=\sigma+it`$ to that at $`3+it`$. Each zero $`i\gamma`$, counted with multiplicity, costs at most
```math
\tfrac12\log\frac{9+(t-\gamma)^2}{n^{-2}+(t-\gamma)^2}
```
in the logarithm of the ratio of the right-hand value to the given one. For $`|t-\gamma|\le1`$ there are $`O_E(\log(2+|t|))`$ terms by the usual unit-interval zero bound, and each costs $`O(\log(2n))`$. Outside this range sum $`O((t-\gamma)^{-2})`$ by the same bound. The ratio of the gamma and conductor factors has polynomial growth by Stirling, and the inverse $`L`$-value on the right is bounded by absolute convergence. This gives (10).

Take $`0<\eta<1/8`$ small enough that $`s=0`$ is the only zero of $`L(E,1+s)`$ in the square $`\max(|\Re s|,|\Im s|)\le2\eta`$ if there is one at the center. In rank zero take the square zero-free. Uniformly for $`-\eta\le\sigma\le1/n`$, there are $`c_1,c_2>0`$ such that
```math
|H_n(\sigma+it)|\ll_E n^\eta e^{-c_1 n}
                 \qquad(\eta\le|t|\le c_2 n).                     \tag{11}
```
Indeed write $`x_h=1+h/n`$. The squared modulus of the $`h`$-th averaging factor divided by its value squared at $`\sigma`$ is
```math
1-\frac{4x_h^\sigma}{(1+x_h^\sigma)^2}
                           \sin^2(t\log(x_h)/2).
```
The prefactor of the sine square is bounded below. The integral of $`\sin^2(t\log x/2)`$ on $`1\le x\le2`$ has a positive infimum for $`|t|\ge\eta`$, by continuity, strict positivity and the limit $`1/2`$ at infinity. The difference of the Riemann mean from that integral is $`O(|t|/n)`$. Choose $`c_2`$ small enough. The undamped averaging factors and the initial power of two together are bounded by a constant at $`\sigma`$, and (6) supplies the remaining bound.

For $`\sigma=1/n`$ and $`|t|\ge c_2n`$, the beta factor is bounded by $`(1+(t/n)^2)^{-n/2}`$. This beats (10) and any fixed polynomial on $`c_2n\le |t|\le n^2`$ with exponential saving. Beyond $`n^2`$ integrate the bound $`(n/|t|)^n`$ times the same losses. We may thus shift (9) first to $`1/n`$, with (6) and (10) justifying the horizontal limits for large $`n`$. Only $`|t|<\eta`$ matters there up to exponentially small error. Shift this last segment to $`-\eta`$, taking the residue at zero. The horizontal sides are negligible by (11), and on the new segment $`2^{-\eta j_n}`$ provides exponential decay. Hence $`Z_n`$ equals this residue up to an exponentially small error.

## 4. Matching the two scales

The pole in (9) after deleting $`H_n`$ has order $`b+1`$ with top coefficient $`-c/(2C_E)`$ by (8). We have
```math
\begin{split}
 H_n(0)&=1,\\
 (\log H_n)'(0)&=j_n\log2-\sum_{h=1}^n1/h+
                   \tfrac12\sum_{h=1}^n\log(1+h/n)
                      =an+O(\log n).
 \end{split}
```
Indeed $`u_n=\log2+O(2^{-n})`$ and $`v_n=2\pi/\sqrt3+O(1/n)`$, the latter by integrating $`(1-x)/(1-x^3)`$ from zero to one. Also $`\int_1^2\log x\,dx=2\log2-1`$. Each fixed higher derivative of $`\log H_n`$ at zero is $`O(n)`$ by the product, so
```math
H_n^{(i)}(0)=(an)^i+O_i(n^{i-1}\log n)
                                      \qquad(i\ge1\text{ fixed}).
```
Taking the residue proves the second line of (4), including $`b=0`$. The third follows by division and the tail of $`\zeta(2)`$.

The program [`incidence-character-geometric.py`](../checks/incidence-character-geometric.py) checks the rational weights and congruence identities at small moduli. The estimates here concern growing lengths. The full finite sums would already be expensive at the first stated scale, and no numerical extrapolation of (5) is used.
