# One angular measure at every place and a transition at a moving prime

We continue the rank-two calculation of [`circle.md`](circle.md) and [`circle-local.md`](circle-local.md). There is a local Fourier identity, including at the real place, for the abscissa distribution on the curve. Using the same convolution powers as in the first calculation gives exponential convergence in total variation on products of local slope spaces up to a growing threshold. At the threshold the law for one moving prime interpolates between two explicit measures. A joint law for two moving primes can give negative limiting mass to a set on which no rational point can lie. These facts restrict the use of a positive averaging argument. The leading-term comparison remains open.

## 1. The local identity

Keep the minimal equation, the two quadratic forms $`Q`$ and the differential $`\omega=dx/(2y+a_1x+a_3)`$ from the companion calculations. Write
```math
\tau(\beta)=[\beta_1-a_2\beta_2:\beta_2],\qquad
   f_E(x)=x^3+(a_2+a_1^2/4)x^2+(a_4+a_1a_3/2)x+a_6+a_3^2/4.
```
Use the usual additive characters of conductor $`\mathbb Z_p`$ and Lebesgue exponential $`e^{2\pi i x}`$ at infinity, with self-dual measures. The sign at a finite place will not matter. At infinity use the Euclidean norm. At the finite places use the maximum norm. Our functions on four variables are
```math
W_\infty(X)=w(|X|),\qquad W_p(X)=\mathbf1_{\|X\|_p=1}.
```
Here $`w`$ is smooth and compactly supported at positive radii with
$`\int w(r)dr/r=1`$. It may have the additional vanishing moment $`\int w(r)dr=0`$ used in the short sums. There is **no angular cutoff** in $`W_\infty`$.

For $`v`$ a place of $`\mathbb Q`$, write
```math
K_v(\beta)=\int_{\mathbb Q_v^4}W_v(X)\,e_v(\beta\cdot Q(X))\,dX .
```
For every bounded Borel function $`F`$ on the local projective line,
```math
\boxed{\displaystyle
  \int_{\mathbb Q_v^2}F(\tau(\beta))K_v(\beta)\,d\beta
       =b_v\int_{E(\mathbb Q_v)}F(x(P))\,|\omega|_v,\qquad
  b_\infty=2,\quad b_p=1-p^{-1}.}                                  \tag{1}
```
The left side is absolutely integrable after forming $`K_v`$. In fact
```math
\int_{\|\beta\|_v>T}|K_v(\beta)|\,d\beta
                         \ll_{E,v,W} T^{-1/2}\quad(T\ge1).         \tag{2}
```
The coefficient $`b_v`$ in both cases is the radial integral
$`\int_{\mathbb Q_v^\times}w_v(|r|_v)|dr/r|_v`$, where the finite radial function selects the units.

## 2. The singular real directions

Write $`\theta\cdot Q(X)=X^{\mathsf t}A_\theta X`$ for $`\theta`$ on the unit circle. The determinant is
```math
\det(2A_\theta)
           =4\theta_2^4 f_E(\theta_1/\theta_2-a_2).                \tag{3}
```
Indeed at $`x=\theta_1/\theta_2-a_2`$ the change in §1 of the local companion and completion of the square give the form
$`\theta_2(Y^2-f_E(x)Z^2-UV)`$, with absolute Jacobian one. The polynomial identity extends to $`\theta_2=0`$. The roots on the circle are simple, including the two directions with $`\theta_2=0`$. At each such root the matrix has rank three, since its determinant has nonzero differential.

Let $`d(\theta)`$ be the distance to these directions and the other real roots of (3). For $`r\ge1`$,
```math
|K_\infty(r\theta)|\ll_N r^{-3/2}(1+r d(\theta))^{-N}.           \tag{4}
```
Away from the roots the phase is nonstationary on the support. Near a root diagonalize orthogonally. Three eigenvalues are bounded away from zero and the fourth has size comparable with $`d(\theta)`$. On the part where the projection to the first three coordinates has length bounded below, nonstationary phase gives arbitrary decay in $`r`$. On the remaining part the fourth coordinate is bounded away from zero. If $`r d(\theta)\ge1`$, integrate by parts in this coordinate $`N`$ times. The resulting amplitude, also with any fixed number of derivatives in the other three coordinates, is $`O_N((rd(\theta))^{-N})`$. For $`r d(\theta)<1`$ use the original amplitude. In both cases integration in the three nondegenerate coordinates costs $`O(r^{-3/2})`$ by quadratic stationary phase. This proves (4). Its angular integral is $`O(r^{-5/2})`$, giving (2).

For each nonsingular direction insert damping $`e^{-\epsilon r|X|^2}`$ in the integral defining $`K_\infty(r\theta)`$. The radial integral against $`r\,dr`$ converges to the undamped one as $`\epsilon\downarrow0`$. Indeed nonstationary phase at fixed nonsingular $`\theta`$ gives uniform decay since derivatives of the damping are uniformly bounded on the annulus. With damping, use polar coordinates $`X=t u`$ and change $`r`$ to $`rt^2`$. This separates $`\int w(t)dt/t=1`$, leaving twice the four-dimensional Gaussian integral. Its limit gives
```math
\int_0^\infty K_\infty(r\theta)r\,dr
       =\frac{2\exp(i\pi\,{\rm sig}(A_\theta)/4)}
                   {\sqrt{|\det(2A_\theta)|}} .                    \tag{5}
```
Here the signature is the number of positive eigenvalues minus the number of negative ones. In the coordinate $`x`$ on each semicircle the absolute angular differential is $`\theta_2^2\,dx`$. For $`f_E(x)<0`$ the signatures at the two opposite directions are $`2,-2`$, so their contributions cancel. For $`f_E(x)>0`$ both signatures are zero. Combining (3) and (5) gives the measure
```math
2\mathbf1_{f_E(x)>0}\,\frac{dx}{\sqrt{f_E(x)}} .
```
The two ordinates on the completed square give exactly this measure after multiplying $`|\omega|_\infty`$ by two. In particular its total mass is $`2\Omega_E`$.

No measure at the singular directions has been discarded, by absolute integrability in (2). At a simple real branch $`x_0`$, the mass within distance $`\delta`$ in the $`x`$-coordinate is
$`4\sqrt\delta/\sqrt{|f_E'(x_0)|}+O_E(\delta^{3/2})`$ by Taylor expansion on the side with $`f_E>0`$. At infinity, using $`s=1/x`$, the mass for $`|s|<\delta`$ is $`4\sqrt\delta+O_E(\delta^{3/2})`$. For example $`f_E=x^3+x^2-2x+1/4`$ at conductor 389 has real roots in $`(-3,-2),(0,1/2),(1/2,1)`$, each simple. The same calculation counts both real components.

## 3. The finite directions and uniform local bounds

First consider a shell $`\beta=p^{-k}\theta`$ with $`\|\theta\|_p=1`$ and $`k\ge2`$. Let $`H_\theta=2A_\theta`$ be the integral Hessian and $`d=v_p(\det H_\theta)`$. The primitive integral vanishes if $`k\ge d+2+v_p(2)`$. Indeed translate $`X`$ by $`p^{k-1} H_\theta^{-1}v`$ for integral $`v`$. The shift is in $`p\mathbb Z_p^4`$, its quadratic term is divisible by $`p^k`$, and the remaining change in the phase is $`v\cdot X/p`$. Averaging over $`v\bmod p`$ kills every primitive $`X`$.

The full integral over $`\mathbb Z_p^4`$ at this frequency is $`O_p(p^{-3k/2})`$. Its absolute square is bounded by the probability that $`H_\theta z=0\bmod p^k`$, by differencing and orthogonality. The rank is at least three everywhere on the compact set of directions by (3), so some three-rowed minor has bounded valuation uniformly there. The primitive integral satisfies the same bound after subtracting the integral on $`p\mathbb Z_p^4`$. Since the roots in (3) are simple, the directions with $`d\ge k-1-v_p(2)`$ have volume $`O_p(p^{-k})`$. For example, in the two affine charts one applies the inverse function theorem around the finitely many local roots and compactness on their complement. The shell has scaling $`p^{2k}`$, proving (2).

Let $`B_{p,k}`$ be the signed measure in the angular formula of the local companion, extended to Borel tests by averaging over each slope cylinder modulo $`p^k`$ with respect to projective Haar probability $`\eta_p`$. This probability is the image of normalized Haar measure on primitive frequency pairs. Set $`B_{p,0}=\eta_p`$ and $`B_{p,-1}=0`$. Then
```math
\int_{\|\beta\|_p\le p^k} F(\tau(\beta)) K_p(\beta)\,d\beta
                 =(B_{p,k}+B_{p,k-1})(F)\qquad (k\ge2).          \tag{6}
```
To see this replace $`W_p`$ first by the full unit ball indicator. The integral on the shell $`\|\beta\|_p=p^k`$ is $`B_{p,k}(F)`$ for $`k\ge1`$, and on the entire ball $`\|\beta\|_p\le1`$ it is $`\eta_p(F)`$. The contribution of $`X\in p\mathbb Z_p^4`$ is the same full integral with the radius divided by $`p^2`$, by homogeneity and the dimension four. Taking the difference gives (6) for $`k\ge2`$. For $`k=1`$ the smaller ball has radius $`p^{-1}`$ and its integral is $`p^{-2}\eta_p(F)`$, so the value there is $`B_{p,1}+(1-p^{-2})\eta_p`$.

For locally constant $`F`$ and all sufficiently large $`k`$, the right side in (6) equals the right side of (1), by the binary root calculation of §1 of the local companion. That calculation also works at bad reduction when the stabilized measures replace the smooth counts. Indeed the first chart uses the density on the equation in $`x,y`$ and hence the differential $`dx/(2y+a_1x+a_3)`$. In the chart at infinity the equation is
```math
L(s,z)=s+(a_1s+a_3s^2)z-(1+a_2s+a_4s^2+a_6s^3)z^2=0 .
```
There the same differential is $`ds/L_z=-dz/L_s`$. Each chart on the zero fiber over $`\mathbb Q_p`$ is smooth. On the compact integral regions, the normalized congruence measures stabilize on each fixed locally constant test by the same implicit coordinate argument as in §3 of the first companion. This proves (1) on locally constant functions. It proves the measure identity on all bounded Borel tests by (2) and uniqueness of finite measures on the slope cylinders.

Write $`G_p(z)=\sum_{k\ge0}G_{p,k} z^k`$ for the measure-valued numerator
```math
G_p(z)=(1-z^2)\sum_{k\ge0} B_{p,k} z^k .
```
Thus $`G_p(1)=b_p x_*|\omega|_p`$ by (6) and telescoping, and (2) gives normal convergence in total variation for $`|z|<\sqrt p`$. For later use at all odd good primes we record uniform estimates
```math
\|G_{p,0}\|=1,\quad \|G_{p,1}\|\ll1,\qquad
                  \|G_{p,k}\|\ll p^{-(k-1)/2}\quad(k\ge2).         \tag{7}
```
Here and below the norm is total variation. The determinant quartic has simple reduction at such primes, so the directions with $`d\ge u\ge1`$ have measure at most $`4p^{-u}`$. Three elementary divisors of $`H_\theta`$ are units, and the fourth has valuation $`d`$. For $`k\ge2`$ the full integral on $`d=k-1`$ is at most $`p^{-(3k+1)/2}`$ by the differencing bound, and on $`d\ge k`$ it is at most $`p^{-3k/2}`$. The subtracted integral from the smaller ball is at most $`p^{-4}p^{-3(k-2)/2}`$. Together with vanishing on $`d<k-1`$ and the shell volume these bounds give (7) at $`k\ge3`$, where $`G_{p,k}`$ is the integral on that shell. At $`k=2`$ the discrepancy is of norm $`p^{-2}`$ by the radius-one boundary in (6). At $`k=1`$ use $`p^{-2}`$ off the roots modulo $`p`$ and $`p^{-3/2}`$ over the roots for the full integral. This proves (7).
## 4. Joint laws up to a growing threshold

Let $`\kappa_v`$ denote the probability measure obtained by pushing forward $`|\omega|_v`$ by the abscissa map and dividing by its mass. For a set $`S`$ of finite primes take a bounded Borel test $`F`$ on the product of the real and the indicated finite slope spaces. On a primitive frequency pair $`a\bmod q`$, use the following finite-place probability measure $`\eta_{p,q,a}`$. For $`p^k\parallel q,\ k\ge1`$, take $`\eta_p`$ conditioned on the residue class of $`\tau(a)\bmod p^k`$. For $`p\nmid q`$ take $`\eta_p`$ itself. The dependence on $`a`$ is through the projective direction and hence is unchanged by the units in the Chinese remainder theorem.

Use the same real test $`W_\infty`$ in the finite theta sum as above. To leave room for the slower decay (2), take $`B=q^{10}`$ and $`\|\beta\|\le q^{-12}`$ in the long arcs of (1) of the first companion. In each integral at $`a/q`$ multiply the integrand by the average of $`F(\tau(\beta),\cdot)`$ against $`\bigotimes_{p\in S}\eta_{p,q,a}`$. Values at $`\beta=0`$ do not matter. Call the result summed over primitive pairs $`A_S(q;F)`$. With the original density $`f`$, its transform $`M`$, convolution powers $`\Phi_j`$, and fixed polynomial $`P`$ from the first companion, use
```math
\Psi_{2n}=P(-\partial_u)\Phi_{2n},\qquad
 \mathcal A_{n,S}(F)=-\sum_{q\ge2}\Psi_{2n}(\log q)A_S(q;F).
```
For this calculation take the polynomial with the full multiplicities of all noncentral denominator zeros on the rectangle, as permitted in §4 of the first companion. This still gives $`P(s)=1-2s`$ at conductor 389. There is no prescribed divisibility of $`q`$ here. Digits beyond the precision supplied by $`q`$ are averaged by the indicated probability measures. This convention differs from retaining only multiples of a specified modulus in §4 of the local companion.

Let $`\mu,\sigma^2`$ be the mean and variance of $`f`$, and $`c=\prod_p c_p(E)`$. For every fixed $`\epsilon>0`$, uniformly in all $`S`$ with $`\sum_{p\in S}\log p\le(2\mu-\epsilon)n`$,
```math
\boxed{\displaystyle
  \mathcal A_{n,S}
   =\frac{2\Omega_E c}{C_E}
            \ \kappa_\infty\otimes\bigotimes_{p\in S}\kappa_p
        +O_\epsilon(e^{-\delta_1 n})}                              \tag{8}
```
in total variation, for some $`\delta_1>0`$. The first companion's rank-two assumptions apply, with $`P(s)=1-2s`$ sufficient at conductor 389. In particular (8) is uniform in the number of digits tested at **every** prime in $`S`$.

**Proof.** Apply the same Poisson calculation as in (9) of the first companion. Now $`\gamma=B^2\beta`$ ranges to radius $`q^8`$. The nonzero dual frequencies still save arbitrary powers since $`(1+\|\gamma\|)q/B\ll q^{-1}`$. Absolute values give these errors uniformly on the unit ball of tests. Extending the zero frequency integral to all real slopes costs $`O(q^{-4})`$ per primitive frequency by (2), hence $`O(q^{-2})`$ in total. This error after applying $`\Psi_{2n}`$ is exponentially small by support. Formula (1) gives the real measure $`2\Omega_E\kappa_\infty`$.

At $`p\notin S`$ retain the scalar $`G_p^{\rm sc}`$ of the first companion, which is the total mass of $`G_p`$. At $`p\in S`$ the complete coefficient is $`B_{p,k}`$ if $`k=v_p(q)`$ by the averaging convention. Therefore the Dirichlet series of the main measures after factoring out the real measure is exactly
```math
D_S(s)=
 \frac{\zeta(2s)}{\zeta(1+2s)L(E,1+s)}
 \left(\prod_{p\notin S}
      \frac{G_p^{\rm sc}(p^{-s})}{(1-p^{-1-2s})L_p(E,1+s)^{-1}}\right)
 \bigotimes_{p\in S}
      \frac{G_p(p^{-s})}{(1-p^{-1-2s})L_p(E,1+s)^{-1}} .           \tag{9}
```
For an empty tensor use the scalar one. Absolute convergence on the original line $`\Re s=9/16`$ follows for each finite $`S`$ from the scalar convergence and (7), or (2) for the finitely many exceptional primes. Formula (9) continues as a measure-valued function on the same bounded contour as before with the same possible poles. At the origin its residue is
$`-c\bigotimes_{p\in S}\kappa_p/C_E`$ by (1).

Move the bounded segment to $`\Re s=-\delta`$ with $`0<\delta\le1/16`$ to be chosen. On this rectangle each new local numerator has norm $`O(p^\delta)`$ by (7), since
$`\sum_{k\ge2} p^{k\delta-(k-1)/2}=O(1)`$.
The local denominators are uniformly bounded away from zero. The finitely many exceptional primes have bounded cost by (2). The scalar product outside $`S`$ is bounded independently of $`S`$ by normal convergence. Thus the local factors together cost at most
```math
O_E(1)\,\exp\!\left(C|S|+\delta\sum_{p\in S}\log p\right).
```
Here $`|S|=o(n)`$ uniformly, for the product of $`m`$ distinct primes is at least $`m!`$. On the original tails above and below the rectangle the same bound holds without the $`\delta`$ term. The remaining scalar poles other than the origin have been canceled by $`P`$.

On the left edge $`|M(s)|\le M(-\delta)=\exp(-\mu\delta+O(\delta^2))`$. Hence the exponent after including $`M(s)^{2n}`$ is at most
$`-\epsilon\delta n+O(\delta^2 n)+o(n)`$.
The horizontal segments and tails have the exponential saving from $`|M(s)|<0.9`$ in the first companion. Taking $`\delta`$ sufficiently small proves (8) by inversion. All bounds hold uniformly on the unit ball of Borel tests.

## 5. The transition and a negative joint mass

Here is a sharper law for any fixed number of exponentially growing primes. Put
```math
\Delta_p=\kappa_p-\eta_p,\qquad
      Q_{\rm G}(z)=\frac1{\sqrt{2\pi}}\int_z^\infty e^{-t^2/2}\,dt .
```
Suppose $`|S|\le m_0`$ is bounded and every $`p\in S`$ has $`\log p\ge c_0 n`$ for some $`c_0>0`$. For $`J\subset S`$ write
```math
z_J=\frac{\sum_{p\in J}\log p-2\mu n}{\sigma\sqrt{2n}},\qquad
     \nu_J=\bigotimes_{p\in S}
       \begin{cases}\Delta_p,&p\in J,\\ \eta_p,&p\notin J.\end{cases}
```
Then uniformly in these sets,
```math
\frac{C_E}{2\Omega_E c}\mathcal A_{n,S}
  =\kappa_\infty\otimes
       \sum_{J\subset S}Q_{\rm G}(z_J)\nu_J
        +O_{m_0,c_0}(n^{-1/2})                                     \tag{10}
```
in total variation. For a subset with
$`\sum_{p\in J}\log p\ge (2\mu+\epsilon)n`$
its transition coefficient can instead be taken exponentially small. Below $`(2\mu-\epsilon)n`$ it can be taken exponentially close to one.

To prove this, observe that for $`|z|\le1`$ and large good $`p`$,
```math
\frac{G_p(z)}{G_p^{\rm sc}(z)}
                      =\eta_p+z\Delta_p+O(p^{-1/2})                \tag{11}
```
in total variation. Indeed all degrees at least two together cost $`O(p^{-1/2})`$ by (7), the constant term is $`\eta_p`$, and at $`z=1`$ the numerator is $`G_p^{\rm sc}(1)\kappa_p`$. The scalar polynomial differs uniformly from one by $`O(p^{-1/2})`$. This argument uses only the right half-plane, where the scalar division is harmless for large $`p`$.

Write $`D`$ for the scalar series of the first companion. Invert on the original line, move its bounded middle segment to $`\Re s=1/n`$, and apply (11) in (9). The factors discarded in this expansion cost $`O(e^{-c_3 n})`$ in the integral, since $`m_0`$ is fixed and on the new segment $`|P(s)D(s)|\ll_E1+1/|s|`$, $`|M(s)|^{2n}=O(1)`$. The tails and horizontal segments remain exponentially small. Each subset $`J`$ has the scalar multiplier $`e^{-s u}`$ with $`u=\sum_{p\in J}\log p\ge0`$. On $`\Re s=1/n,\ |\Im s|\le13/16`$ one has
```math
|M(s)|^{2n}\ll\exp(-c_4 n(\Im s)^2).
```
This follows from positive variance near zero and strict contraction for the characteristic function away from zero, also for the small exponential tilt $`1/n`$. The bounded part of
$`P(s)D(s)=-c/(C_Es)+O_E(1)`$
therefore costs $`O_E(n^{-1/2})`$. The remaining pole integral, after removal of the constant, is
```math
\frac{1}{2\pi i}\int_{\Re s=1/n}
             e^{-s u}M(s)^{2n}\frac{ds}{s}
        =\Pr(Y_1+\cdots+Y_{2n}>u)
```
for independent variables of density $`f`$. Restoring the omitted tails here costs exponentially little. The normal tail in (10) follows with error $`O(n^{-1/2})`$, for instance by expanding
$`\log M(s)=\mu s+\sigma^2s^2/2+O(|s|^3)`$
near zero. The difference of the two powers after the division by $`s`$ is bounded by $`O(n|s|^2 e^{-c_5n(\Im s)^2})`$ on a sufficiently short segment, giving the claimed error after integration. The inverse integral for the Gaussian is its exact survival probability. For the exponential assertion off the transition, move the original bounded integral with $`e^{-su}P(s)D(s)M(s)^{2n}`$ instead to a fixed line $`\Re s=\delta`$ above threshold, or to $`-\delta`$ below threshold, crossing the pole in the latter case. The estimate of §4 and $`M(\delta)=\exp(\mu\delta+O(\delta^2))`$ give the two assertions.

For one prime with $`z_{\{p\}}\to z`$, the finite factor in (10) is
```math
\eta_p+ Q_{\rm G}(z)\,(\kappa_p-\eta_p)+o(1).
```
Let $`N_p`$ be the union of slope classes modulo $`p`$ having no point of $`E(\mathbb F_p)`$ above them. Then $`\kappa_p(N_p)=0`$ and $`\eta_p(N_p)=1/2+O(p^{-1/2})`$ by the Hasse bound and at most four branch directions. Thus the normalized long mass of $`N_p`$ tends to $`(1-Q_{\rm G}(z))/2`$. Every rational point avoids $`N_p`$. In particular no scalar multiple can make the two local statistics coincide at this scale while preserving the nonzero unweighted mass.

Now choose distinct primes $`p,l`$ with $`\log p,\log l=\mu n+O(\sqrt n)`$ and $`z_{\{p,l\}}\to z`$ finite. Existence follows even by choosing primes in intervals of a factor two around the required scales, taking disjoint such intervals if necessary. Each single marginal has the elliptic law to an error tending to zero. Yet the normalized long mass of $`N_p\times N_l`$ tends to
```math
-\frac{1-Q_{\rm G}(z)}4 .
```
Indeed the term $`\Delta_p\otimes\Delta_l`$ has coefficient $`Q_{\rm G}(z)`$ in place of one in the expansion of $`\kappa_p\otimes\kappa_l`$. At $`z=0`$ this gives $`-1/8`$. The signs in the long integral therefore matter even for a pair of tests invisible to rational points. Positivity at moving levels fails. The unweighted formula conjectured in the companion note remains open.
