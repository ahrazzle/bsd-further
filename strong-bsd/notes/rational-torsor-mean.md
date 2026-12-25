# A finite rational test for the leading formula in positive rank

Let $`E/\mathbb Q`$ be given by a global minimal equation. Assume its rational rank and analytic rank agree and are $`r\ge1`$. Use the finite Euler product with all bad factors and the normalizations in the [overview](../README.md). Write
```math
C_E=\frac{L^{(r)}(E,1)}{r!},\qquad c=\prod_p c_p(E),\qquad
 d_E=|E(\mathbb Q)_{\rm tors}|,\qquad \mathcal X=\mathrm{Ш}(E/\mathbb Q).
```
The period $`\Omega_E`$ uses all real components. The regulator $`R_E`$ uses a basis modulo torsion and the full canonical logarithmic abscissa height $`H`$. Put
```math
\mathcal B_E=\frac{C_Ed_E^2}{\Omega_E cR_E}.
```

We give a finite rational sequence whose limit, after division by a constant depending only on the rank, is $`\mathcal B_E/|\mathcal X|`$, taken as zero if the group is infinite. The outer arithmetic operations are a sum over pairs of rational points, tests on their difference, and counts of finite groups of torsors with prescribed local conditions. At conductor 19040 one can even use just **two integer denominators** as the real weight and one of them for the height cutoff.

The two points play different roles. Applying the real weight to just one point lets the other point range over a congruence class with a uniform estimate. This keeps the scale polynomial in the largest modulus. Both the analytic coefficient and the period enter the proof of the limit. Its independent arithmetic evaluation is open.

## 1. The finite test

Use $`D_{n,r}(d)`$ of [`rational-torsor-scale.md`](rational-torsor-scale.md) (1), defined there by rational sums of positive parts of powers. For $`n\ge1`$ set
```math
X=2^n,\quad t=X^3,\quad F=(X^2)!,\quad M=F^{1+10n}.
```
For each $`d\le2X`$, use $`A_d,N_d`$ of that note and put $`P\equiv Q\bmod d`$ when their images in $`A_d`$ agree. This includes $`P=Q`$. For $`P\ne Q`$ it means $`d\mid B(P-Q)`$, where $`B`$ is the positive square root of the reduced denominator of $`x`$. This interpretation uses the formal kernel even at bad primes.

Let $`\mathcal W_{M,d}\subset H^1(\mathbb Q,E)[M]`$ be the classes locally trivial away from $`d`$, including at infinity, whose localization at each $`p^j\Vert d`$ annihilates $`E_j(\mathbb Q_p)`$ under local Tate duality. At $`d=1`$ this is $`\mathcal X[M]`$. These groups are finite by the finite local quotients and finiteness of the $`M`$-Selmer group.

Here is one rational height cutoff. Write $`x(P)=A/B^2`$ in lowest terms for a finite point and set $`m(P)=\max(|A|,B^2)`$, with $`m(O)=1`$. For $`h\ge1`$ an integer put
```math
j=\lfloor\log_2 h\rfloor,\qquad
  \lambda(h)=j\sum_{i=1}^j\frac1{i2^i},\qquad
  H_0(P)=\lambda(m(P)).
```
The integer $`j`$ is computed from the binary length. We have $`0\le\log h-\lambda(h)<2`$ by the series for $`\log 2`$, and $`j/2\le\lambda(h)`$ for all $`j\ge0`$. Thus $`H_0=H+O_E(1)`$ by bounded difference of the naive and canonical heights. Put
```math
\begin{split}
 k&=\max(6,r+1),\qquad l=\lfloor r/2\rfloor,\\
 b_{r,k}&=\frac{\Gamma(k+1+r/2)}
                {k!\,\pi^{(r-2l)/2}},\qquad
 b_t(P)=b_{r,k}(1-H_0(P)/t)_+^k .
 \end{split}                                                        \tag{1}
```
Here $`b_{r,k}`$ is rational, equal to $`\prod_{i=1}^l(k+i)`$ for even rank and $`\prod_{i=0}^{k+l}(i+1/2)/k!`$ for odd rank. The support is contained in $`m(P)<2^{2t+1}`$, so it can be enumerated without a point basis.

Take the rational function on each real component specified in §2, with values $`w(P)\in\mathbb Q`$ for rational points. Define
```math
\boxed{\displaystyle
 Z_n(w)=t^{-r}\!
  \sum_{P,Q\in E(\mathbb Q)} b_t(P)b_t(Q)w(P)
       \sum_{\substack{1\le d\le2X\\P\equiv Q\bmod d}}
                   \frac{d\,D_{n,r}(d)}{|\mathcal W_{M,d}|}.}         \tag{2}
```
All data in this expression are rational. It is a finite criterion, with no suggestion of practical sizes at high precision.

In fact, for $`x_M=|\mathcal X[M]|`$ there is $`\epsilon>0`$ such that
```math
\boxed{\displaystyle
 Z_n(w)=\frac{\pi^{2l+1}}4\frac{\mathcal B_E}{x_M}
       +O_E\!\left(\exp(-\epsilon n^{\min(1,r/2)})\right).}           \tag{3}
```
Constants may depend on the fixed choices for $`E`$. In particular the error decays exponentially in $`n`$ for $`r\ge2`$. This estimate compares with $`x_M`$ at the **same level**. It gives no bound for the level at which $`x_M`$ stabilizes.

The levels increase by divisibility, and are eventually multiples of every positive integer. The Weil–Châtelet group is torsion by restriction and corestriction over splitting fields, so the groups $`\mathcal X[M]`$ exhaust $`\mathcal X`$. Therefore
```math
\lim_{n\to\infty} Z_n(w)=\pi^{2l+1}/4
    \quad\Longleftrightarrow\quad
    \mathcal X\ \text{is finite and}\ \mathcal B_E=|\mathcal X|.      \tag{4}
```

## 2. Getting the real period from rational values

Complete the square to obtain $`Y^2=f(x)`$, with $`f`$ monic cubic, $`Y=y+(a_1x+a_3)/2`$ and $`\omega=dx/(2Y)`$. Write $`h_\infty`$ for the number of components of $`E(\mathbb R)`$. If there is one component choose $`a\in\mathbb Q`$ strictly below the unique real root. If there are two, choose a rational number strictly between the first and second roots in increasing order. Set
```math
u=\frac{Y}{x-a},\qquad
 W=\frac{(x-a)f'(x)-2f(x)}{(x-a)^2+f(x)},\qquad W(O)=1 .
```
Then $`W\omega=du/(1+u^2)`$ off the poles and the equality extends smoothly over them. The displayed denominator is positive at every finite real point, and $`W`$ is real analytic at infinity.

Orient each component by $`\omega`$. The map $`u`$ to the real projective line has degree one on the identity component. Indeed it has just the simple pole at $`O`$ there, where $`W=1`$. In the two-component case its two poles on the bounded component are simple, with $`W=-2`$ at both, so its degree there is $`-2`$. This degree calculation uses the orientation given by $`du/(1+u^2)`$, of total mass $`\pi`$. Define
```math
w=\begin{cases}
                  W/h_\infty &\text{on the identity component},\\
                  -W/(2h_\infty) &\text{on the other component}.
          \end{cases}
```
The component decision uses just the real root intervals. The mean of $`w`$ on **each** component with Haar probability is $`\pi/\Omega_E`$, since every component has mass $`\Omega_E/h_\infty`$. The equality of the means removes any need for the rational group to meet both components. No positivity of this general weight is required.

The proof below applies to any bounded real analytic weight on the components with common mean $`m_w`$. In (3) multiply the main term by $`\Omega_E m_w/\pi`$. It also permits any nonnegative rational replacement of $`H_0`$ within bounded distance of $`H`$ with effectively finite support in (1).

## 3. A uniform count in the second variable

Write $`\mathcal T=E(\mathbb Q)_{\rm tors}`$, $`\Gamma=E(\mathbb Q)/\mathcal T`$ in the Euclidean norm $`\sqrt H`$. Its covolume is $`\sqrt{R_E}`$. Put $`K_d=\ker(E(\mathbb Q)\to A_d)`$, $`I_d=[E(\mathbb Q):K_d]`$, and let $`\Lambda_d`$ be the projection of $`K_d`$ in $`\Gamma`$. Then
```math
i_d=[\Gamma:\Lambda_d]=I_d|\mathcal T\cap K_d|/d_E .
```
For arbitrary fixed $`\delta>0`$ and $`d\le2X`$, $`i_d\le I_d\le N_d\ll_{E,\delta} X^{1+\delta}`$ by the local formula and Hasse's bound. Take $`\delta=1/40`$ below.

For $`P`$ arbitrary, the following estimate is uniform in the class and modulus,
```math
t^{-r/2}\sum_{Q\equiv P\bmod d} b_t(Q)
       =\frac{d_E\pi^l}{I_d\sqrt{R_E}}
        \left(1+O_E(t^{-1}+(i_d/\sqrt t)^k)\right).                \tag{5}
```
First replace $`H_0`$ by $`H`$. On the free lattice this gives $`f_0(v/\sqrt t)`$, with
```math
f_0(v)=b_{r,k}(1-\|v\|^2)_+^k,\qquad
        \int_{\mathbb R^r}f_0(v)\,dv=\pi^l
```
by radial integration. The Fourier transform decays as $`O((1+\|\xi\|)^{-k})`$. Indeed every directional derivative of order $`k`$ in the weak sense is integrable with a uniform bound over unit directions, since the lower derivatives vanish at the boundary. This suffices for absolute convergence in Poisson summation. The dual of $`\Lambda_d`$ lies in $`i_d^{-1}\Gamma^\vee`$, so the sum of the nonzero terms after extracting the dilation and covolume is $`O_E((i_d/\sqrt t)^k)`$ since $`k>r`$. Phase factors from a translate have modulus one. The multiplicity on the coset is $`|\mathcal T\cap K_d|`$, giving (5) for $`H`$.

The replacement of the true height costs $`O_E(1/t)`$ per point in a ball of radius $`2\sqrt t`$, by the Lipschitz bound. A nonnegative smooth majorant of that ball after scaling and the same Poisson estimate bound the count by $`O_E(t^{r/2}/I_d)`$. This proves (5). In particular its relative error is $`O_E(X^{-57/20})`$ since $`t=X^3`$ and $`k\ge6`$.

## 4. The first variable

For a common component mean $`m_w`$ put
```math
L_t(w)=t^{-r/2}\sum_P b_t(P)w(P).
```
We claim
```math
L_t(w)=\frac{d_E\pi^l m_w}{\sqrt{R_E}}
                +O_{E,w}\!\left(\exp(-\eta n^{\min(1,r/2)})\right)
                                                                       \tag{6}
```
for some $`\eta>0`$. Only the unconstrained rational group is used here.

Choose coordinates in $`(\mathbb R/\mathbb Z)\times(\mathbb Z/h_\infty)`$ on the real group, using translation by a point of order two on the second component if present. The usual elliptic parametrization is real analytic. Fix a basis of $`\Gamma`$ with rational lifts. A character of frequency $`m`$ in the circle coordinate, with any character on the components, restricts on the free lifts to a linear phase of vector $`\xi_m`$ modulo the dual lattice. If $`\alpha`$ is the vector of circle coordinates of the lifts, $`2\xi_m=2m\alpha\bmod\Gamma^\vee`$. Frequencies with $`m=0`$ give just the common constant term, by equality of the component means. All Fourier coefficients are $`O_{E,w}(e^{-c_w |m|})`$ for some $`c_w>0`$ by analyticity and compactness.

For clarity we prove an elementary simultaneous bound for $`m\ne0`$, extending the rank-two argument in [`incidence-character-pencil-modular-transfer.md`](incidence-character-pencil-modular-transfer.md) §3. In integral basis coordinates take $`q=2|m|`$, and choose $`a\in\mathbb Z^r`$ nearest $`q\alpha`$. By pigeonholing residues of $`v\cdot a\bmod q`$ in a cube of side $`\lceil q^{1/r}\rceil`$ and subtracting, there is a nonzero integer vector $`v`$ with
```math
\|v\|\ll_E q^{1/r},\qquad v\cdot a\equiv0\bmod q.
```
The rational point $`R`$ from this combination of lifts is nontorsion, and $`2R`$ lies in the identity component. Its distance to the origin on that circle is at most a constant times $`q^{1/r-1}\|q\alpha-a\|`$. It is also at least $`\gg_E e^{-H(2R)/2}`$. Indeed near the origin the absolute abscissa is comparable to the inverse squared distance, and its logarithm is at most the naive height, hence at most $`H(2R)+O_E(1)`$. Away from the origin the bound is immediate. Since $`H(2R)\ll_E q^{2/r}`$, equivalence of fixed norms gives
```math
\operatorname{dist}(\xi_m,\Gamma^\vee)
                       \gg_E \exp(-C_E' |m|^{2/r}) .              \tag{7}
```
Here $`C_E'`$ is just a positive bound depending on the lifts.

For $`|m|\le c_0 n^{r/2}`$ nonzero, take $`c_0>0`$ sufficiently small in (7) that $`\sqrt t\operatorname{dist}(\xi_m,\Gamma^\vee)\gg_E t^{1/4}`$. The modulated Poisson sum with $`f_0`$ after normalization is $`O_E(t^{-k/4})`$. The nearest finitely many frequencies satisfy this bound separately and the remaining tail is $`O_E(t^{-k/2})`$ by lattice counting. Torsion translations only supply phases. Higher modes have exponentially small total coefficient by the analytic Fourier estimate, and the normalized masses are bounded by (5) for $`d=1`$. The height replacement costs $`O_E(1/t)`$ as above. This proves (6).

## 5. The torsor count

We recall why the torsor mass cancels the congruence index. The argument of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md) §2 does not use rank two. For large $`n`$ we have $`N_d\le X^2`$ for every $`d\le2X`$, so $`F`$ kills $`A_d`$. Let $`J_{M,d}`$ be the order of the image of $`\operatorname{Sel}_M(E)`$ under the local Kummer identifications followed by projection to $`A_d`$. The self-dual Kummer conditions and the Poitou–Tate comparison with the relaxed conditions give
```math
|\mathcal W_{M,d}|=x_M N_d/J_{M,d}.
```
If $`M/F`$ kills $`\mathcal X[M]`$, projection of the level-$`M`$ Selmer classes to level $`F`$ comes from rational points and retains the same image in $`A_d`$. Thus $`J_{M,d}=I_d`$ simultaneously. Otherwise some primary order in $`\mathcal X[M]`$ exceeds its prime part in $`F^{10n}`$, giving $`x_M\ge2^{10n}`$. Since $`\mathcal W_{M,d}`$ contains $`\mathcal X[M]`$, in both cases
```math
\frac1{I_d|\mathcal W_{M,d}|}
               = \frac1{x_M N_d} +O(X^{-10}).                      \tag{8}
```

Apply (5) in (2) and then (8). The sum of $`d|D_{n,r}(d)|`$ is $`O_r(X^2(1+n)^r)`$. Even using only $`I_d,|\mathcal W_{M,d}|\ge1`$, the uniform error of (5) against this mass is exponentially small, since $`L_t(|w|)`$ is bounded. It follows that for some $`\eta'>0`$,
```math
Z_n(w)=L_t(w)\,\frac{d_E\pi^l}{\sqrt{R_E}x_M}
                 \sum_{d\le2X}\frac d{N_d}D_{n,r}(d)
                        +O_E(e^{-\eta'n}).
```
The entire last sum is bounded and equals $`C_E/(4c)+O_E(e^{-\epsilon_E n})`$ by [`rational-torsor-scale.md`](rational-torsor-scale.md) (2). This is where the equality of analytic and rational ranks is used. Only **after** this cancellation do we apply (6). This proves (3) and the variant stated after §2, including when $`\mathcal X`$ is infinite.

## 6. Just two denominators at conductor 19040

Let $`E:y^2=x(x-10)(x-17)`$, $`S=(10,0)`$, $`T_0=(0,0)`$. Use the rank-two and torsion inputs of [`cassels-full-analytic.md`](cassels-full-analytic.md) and [`cassels-full-two.md`](cassels-full-two.md). Neither $`S`$ nor $`T_0`$ is a double in $`E(\mathbb Q)`$. Set
```math
h_1(P)=B(2P+S),\quad h_0(P)=B(2P+T_0),\qquad
             w_*(P)=\frac{h_1(P)}{h_0(P)} .
```
These are finite positive integers in the numerator and denominator even at torsion points. By [`incidence-character-pencil-modular-coset.md`](incidence-character-pencil-modular-coset.md) (2) the common bad-prime correction cancels and
```math
w_*(P)=\frac{x(P)^2-20x(P)+170}{|x(P)^2-170|},
                        \qquad w_*(O)=1.                            \tag{9}
```
The two real abscissa ranges are $`[0,10]`$ and $`[17,\infty)`$, so there are no real poles. Here the numerator is positive, and the weight is invariant under rational torsion translation.

Use $`u=y/(x-10)`$. One has
```math
\frac{du}{\omega}=\frac{x^2-20x+170}{x-10},\qquad
       u^2+17=\frac{x^2-170}{x-10}.
```
The poles of $`u`$ are $`O,S`$, both simple, one on each component. The map has no real ramification by the first identity and the local behavior at the poles. Thus on each component $`w_*|\omega|=|du|/(u^2+17)`$ has integral $`\pi/\sqrt{17}`$. In particular its common probability mean is $`2\pi/(\Omega_E\sqrt{17})`$, the square of the one-point mean in [`incidence-character-pencil-modular-denominators.md`](incidence-character-pencil-modular-denominators.md) (1).

In (1) we may now take
```math
k=6,\qquad b_{2,6}=7,\qquad
               H_0(P)=\tfrac12\lambda(h_1(P)).
```
Indeed $`h_1(P)e^{-2H(P)}`$ is bounded above and bounded away from zero by [`incidence-character-pencil-modular-coset.md`](incidence-character-pencil-modular-coset.md) §3. Alternatively, in the integral formula the numerator is a fixed positive definite quadratic form in $`(A,B^2)`$, and the correction divides $`1190`$. These also give a direct finite search bound. For example the form $`A^2-20AB^2+170B^4`$ is at least $`(70/171)(A^2+B^4)`$ by its trace and determinant. With $`(A,B)=(1,0)`$ at $`O`$, the same bound works there.

For this choice of cutoff and the rational positive weight (9) the result is
```math
\boxed{\displaystyle
     \lim_{n\to\infty} Z_n(w_*)=
               \frac{\pi^3}{2\sqrt{17}}\frac{\mathcal B_E}{|\mathcal X|}.} \tag{10}
```
In this formula the outer sum uses only the two denominators, the divisibility of the denominator of a difference and the finite torsor counts. It includes the diagonal at every modulus. In particular it never restricts the moduli to the primes of $`h_1(P)`$.

The equality of the left side with $`\pi^3/(2\sqrt{17})`$ would settle strong BSD for this curve under the stated rank inputs. The proof of (10) does not supply that equality. The dependence on the unknown order is retained exactly in (8).

## 7. Finite checks

The companion [`rational-torsor-mean.py`](../checks/rational-torsor-mean.py) checks (9) on a box of points with all rational torsion translations. It tests the cutoff, the normalizing constants and the signed degree prescription in §2. It compares a direct ordered-pair sum with the class-sum implementation of (2), using finite test multiplicities in place of the global torsor orders. It also tests both cases of the estimate (8) on small finite data. None of these computations counts the full groups $`\mathcal W_{M,d}`$ in (10).
