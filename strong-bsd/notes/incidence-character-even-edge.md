# A fixed interval of the limiting Fourier transform of the mean, and the low central derivatives

Use $`E,\mathcal D(X),\chi_D,T=\log X,V=\log T`$, the probability $`\nu`$ and the tilted sign probabilities $`\nu_k`$ from [`incidence-character-even-shift.md`](incidence-character-even-shift.md). Use $`\Xi_D,B_{n,D}`$ of [`incidence-character-even-jets.md`](incidence-character-even-jets.md). Refer to these as the shift and jets notes. We retain the shift hypotheses, in particular RH on the family and the fixed-system prime tuple theorem. Use the even functional equation, and no leading coefficient formula on these twists. The specialization to the growing tests $`F_Y`$ uses the additional RH and analytic rank two hypotheses on $`E`$ as in the shift note.

For a nonnegative fixed test $`F`$ of finitely many signs with $`\nu(F)>0`$ put
```math
\begin{split}
       K &=\lim_{s\downarrow0} M_1(s)/s>0,\qquad K_F=K\nu_1(F),\\
       \mathcal A_X(z)&=T\,\mathbb E_X[F(\chi_D)\Xi_D(z/T)].
 \end{split}
```
The product $`M_1`$ and its leading term are given by §2 of the shift note. We first let $`X\to\infty`$ while keeping the order of the derivative **fixed**. This differs from assuming that the order already tends to infinity with $`X`$.

## 1. Main statement

The entire functions $`\mathcal A_X`$ form a normal family along $`X\to\infty`$. Every subsequential limit has the form
```math
\boxed{\displaystyle
       \mathcal A(z)=K_F z(e^{4z}-e^{-4z})
                 +\langle R(t),e^{tz}\rangle,\qquad
                    \operatorname{supp}R\subset[-31/8,31/8].}       \tag{1}
```
Here $`R`$ is an even real distribution, possibly depending on the subsequence, satisfying
```math
|\langle R(t),e^{iyt}\rangle|
                            \ll \nu_1(F)(1+|y|)^{5/4}.             \tag{2}
```
The implied constant is independent of the fixed test and subsequence. In particular,
```math
\boxed{\displaystyle
     \limsup_{X\to\infty}\left|
        \frac{\mathbb E_X[F B_{n,D}]}{K_F}-1\right|
              \ll n^{1/4}(31/32)^{2n}\qquad(n\ge1).}              \tag{3}
```
The constant is independent of $`n,F`$. The bound concerns the limiting error at each fixed order. It does not supply a rate of convergence in $`X`$.

For $`F=F_Y`$ of (1) of the shift note, $`K_F/\theta\to C_E`$ by that note. Therefore (3) gives
```math
\limsup_{Y\to\infty}\limsup_{X\to\infty}
        \left|\frac{\mathbb E_X[F_Y B_{n,D}]}{\theta C_E}-1\right|
                              \ll n^{1/4}(31/32)^{2n}.
```
For rank two on the twists, $`B_{1,D}=C_D/(8T)`$. At this low coefficient the interior distribution in (1) still matters. Section 6 gives the exact remaining term and the interval of Dirichlet coefficients it requires.

## 2. Longer signed polynomial transfer for a smooth cutoff

We use (3) of [`incidence-character-even-inverse.md`](incidence-character-even-inverse.md), called the inverse note, with a longer polynomial and a smoothed boundary. Let $`0<\delta<1/8`$ be fixed. Write $`\mathcal P`$ for the polygon in the scaled coordinates $`(u/X,v/X)`$ of (1) of the even note. Let $`0\le\rho_X\le1`$ be smooth, supported inside $`\mathcal P`$, equal to one at distance at least $`C X^{-\eta}`$ from the boundary and with derivatives of order $`j`$ bounded by $`O_j(X^{j\eta})`$ in these coordinates. One may convolve the indicator of a slightly smaller polygon with a smooth bump of this scale. Take $`\eta>0`$ sufficiently small depending on $`\delta`$. In the following expectations $`\rho_X`$ denotes its evaluation on the tuple.

For squarefree $`d`$ supported outside $`S=\{2,3,5,7,17\}`$, put $`H_d=\prod_{p\mid d}(\chi_D(p)-m_p)`$ with $`H_1=1`$. For any complex coefficients satisfying $`|c_d|\le A^{1+\omega(d)}/\sqrt d`$ for fixed $`A\ge1`$,
```math
\mathbb E_X\left[\rho_X\sum_{d\le X^\delta} c_d H_d\right]
                                       =c_1+o_{A,\delta}(1).       \tag{4}
```
The proof for real and imaginary parts is identical. We detail the modification to the inverse note.

Take majorant weights $`w`$ there with divisor cutoff $`X^\beta`$, where $`\beta>0`$ is fixed and
```math
8\delta+64\beta+\eta<1.                 \tag{5}
```
Their factor in majorizing each $`T`$ times a prime indicator is still bounded independently of $`X`$. Use the four directions and parameterization by independent $`t_i`$ from §2 there, with smooth probabilities proportional to $`\psi_i(t_i/X)`$. Here $`\psi_3,\psi_4`$ are nonnegative smooth bumps supported in $`[1,2]`$ with positive integral, and $`\psi_1,\psi_2`$ are smooth compactly supported nonnegative functions equal to one on a sufficiently large fixed interval around zero. For each pair in the polygon, $`t_1,t_2`$ are uniquely determined after $`t_3,t_4`$ are chosen, and are in the constant part. Thus the expectation with four prime indicators as there still counts each tuple with a common factor, comparable after the prime normalization to the desired probability average. Use $`\rho_X`$ in place of the polygon indicator in $`W`$.

In the doubled average (5) of the inverse note, there are 16 corners and 32 majorant weights. **Each single coordinate $`t_i^b`$ occurs in only eight corners.** Consequently every expanded periodic summand has a separate period in each coordinate at most $`X^{8\delta+64\beta}`$. This includes the two divisor variables of each weight. The intermediate majorant averages have smaller periods since they have no polynomial variables. There are at most $`X^{16\delta+64\beta}`$ terms with bounded absolute size, by the coefficient estimate and $`|R_d|\le1`$ there.

To see the saving from (5), expand any bounded periodic summand on its product of cyclic groups using those coordinate periods. Its Fourier coefficients are bounded, and there are at most $`X^8`$ of them. The remaining weight is a smooth function of the scaled coordinates on a fixed compact set with derivatives of order $`j`$ bounded by $`O_j(X^{j\eta})`$. Against a nonconstant frequency the normalized sum is $`O_N(X^{-N(1-8\delta-64\beta-\eta)})`$ for every $`N`$, by summation by parts $`N`$ times in a coordinate of nonzero frequency. Indeed its distance to the nearest integer there is at least $`X^{-8\delta-64\beta}`$. The normalization of the smooth probabilities is comparable to $`X`$ per coordinate. Thus replacement by the complete periodic average times the original smooth weight average costs $`O(X^{-1/2})`$ in total, by choosing $`N`$ large enough.

All local estimates (6) of the inverse note and their conditional majorant bounds are unchanged. The complete average still separates by prime even with different coordinate periods, by taking the common multiple if needed upon averaging. The contribution from indices containing a prime above $`Y_0`$ is therefore $`O_{A,\delta}(Y_0^{-1/32}+X^{-1/32})`$ as in (4) there. For fixed $`Y_0`$ the remaining terms are handled by the fixed-modulus prime tuple theorem. Removing the smoothing on these finitely many terms is harmless since the missing boundary has probability
```math
O((X^{-\eta}+X^{-1})T^4),                     \tag{6}
```
by counting all lattice pairs there and using the family size. Sending $`Y_0\to\infty`$ proves (4).

## 3. A vertical bound with the first-moment normalization

The following estimates under twist RH will justify testing a Dirichlet series on its central line. For fixed $`\sigma\ge0,\ y\in\mathbb R`$,
```math
\limsup_{X\to\infty}
      T\,\mathbb E_X[F |L_D(1+(\sigma+iy)/T)|]
             \ll \nu_1(F)(1+\sigma+|y|)^{5/4}.                    \tag{7}
```
Here and below $`L_D(z)=L(E_D,z)`$. The implied constant in (7) is absolute for this family. For each fixed $`F`$ there is also a polynomial bound uniform in $`X`$ sufficiently large and **all** $`y`$,
```math
T\,\mathbb E_X[F |L_D(1+iy/T)|]\ll_F (1+|y|)^A .             \tag{8}
```
At fixed $`y`$ we may insert $`\rho_X`$ on the left of either display or remove it with a difference $`o(1)`$.

Here are the estimates behind these statements. Write $`\tau=y/T`$, initially $`|\tau|\le e^T`$ and $`0\le\sigma/T\le1/4`$. At log cutoff $`V\le L\le T/100`$ take $`v=\max(\sigma/T,1/L)`$. The upper-bound argument in §3 of [`incidence-character-even-moments.md`](incidence-character-even-moments.md), called the moments note, gives
```math
\log |L_D(1+\sigma/T+i\tau)|
                  \le \Re P_0(v+i\tau)+O(T/L).                    \tag{9}
```
Here $`P_0(v+i\tau)`$ is its triangular polynomial evaluated with denominator $`n^{1+v+i\tau}`$. Indeed replace $`\gamma`$ by $`\gamma-\tau`$ in the positive zero sum of that argument. The real part of the gamma derivative costs $`O(1+\log(2+|\tau|))=O(T)`$. In the integrated Perron formula the coefficient of the zero sum divided by $`L`$ is at most $`-1+e^{-vL}/(vL)<0`$. Decreasing the real shift from $`v`$ to $`\sigma/T`$ increases the log modulus by at most $`O(T/L)`$, by integrating the completed log derivative with its nonnegative real part. Zeros on the terminal line cause no problem for the upper estimate.

For the crude estimate, center the first powers in $`\Re P_0`$ at their model means. The deterministic terms, including the squares and the means, are $`O(V)`$, and the centered coefficients have squared sum $`O(V)`$. Higher powers and the fixed primes contribute $`O(1)`$. At $`L=V`$ absolute summation gives the pointwise upper bound $`O(T/V)`$ for the log in (9). Thus for any fixed $`k>0`$,
```math
\mathbb E_X |L_D(1+\sigma/T+i\tau)|^k\ll_k T^{O_k(1)}
                                                                    \tag{10}
```
uniformly in this range. Indeed at threshold $`W\ge K V`$ up to $`O(T/V)`$ take $`L=C T/W`$ with $`C`$ sufficiently large and then $`K`$ large. The centered sum must exceed $`W/2`$, and the even moment of degree $`2\lfloor c T/L\rfloor`$ by (3) of the moments note bounds its probability by $`(C' V/W)^{\lfloor cT/L\rfloor}+O(X^{-1/2})`$. Integrate as in (8) there. This also proves the assertion about removing $`\rho_X`$ at fixed $`y,\sigma`$, by (6) and Cauchy–Schwarz.

For the sharper bound it suffices to consider $`|\tau|+\sigma/T\le c_*`$ with sufficiently small fixed $`c_*>0`$. First take $`F=1`$. Put $`r=|v+i\tau|`$ and let $`b_p`$ be the coefficient of $`\xi(p)-m_p`$ from primes in $`\Re P_0`$,
```math
b_p=(a_p/p)\,p^{-v}\cos(\tau\log p)(1-\log p/L)_+ .
```
Uniformly in the cutoffs in this range for large $`X`$,
```math
\begin{split}
        \nu(\Re P_0)&=-\tfrac32\log(1/r)+O(1),\\
        \sum b_p^2&=\tfrac12\log(1/v)+\tfrac12\log(1/r)+O(1).
 \end{split}                                                       \tag{11}
```
For the mean, the first powers give $`-\log(1/r)+O(1)`$. The prime squares have coefficients $`(a_p^2-2p)/(2p^2)`$ at argument $`2(v+i\tau)`$, giving $`-\frac12\log(1/r)+O(1)`$. For the second line use $`\cos^2 t=(1+\cos(2t))/2`$. In detail, with $`Z,B`$ as in the shift note, the sums with coefficients $`a_p^2/p^2`$ and $`1/p`$ against $`p^{-z}`$ equal the logs of $`Z(1+z)B(1+z)`$ and $`Z(1+z)`$ respectively up to bounded higher-power terms. Both products have a simple pole at $`z=0`$ and no other zero or pole in a sufficiently small disk. Take real parts at the indicated arguments. Removing a triangular weight or its square costs $`O(1)`$ by Chebyshev and $`v L\ge1`$.

The centered model exponential mean is at most $`\exp(\frac12\sum b_p^2+O(1))`$, by the local expansion and summable cubes. Combined with the deterministic mean in (11), the bound is $`O(r^{5/4}v^{-1/4})`$. We explain the passage to actual tuples. Use the blocks of §5 of the moments note with $`\alpha_i=2^{i-1}/V^2,\ L_i=\alpha_i T`$, ending at $`\alpha_J`$ between $`a/2`$ and $`a`$ for small enough fixed $`a>0`$. For each $`j`$ use the coefficients just defined at cutoff $`L_j`$. The squared sum is $`O(V)`$ on block one and $`O(1)`$ thereafter. A bad witness on block $`i`$ is a centered sum there with any cutoff $`L_j,\ j\ge i`$, exceeding $`\alpha_i^{-3/4}`$ in absolute value.

On the good event use (9) and the squared Taylor polynomials with degrees $`2\lceil C_0\alpha_i^{-3/4}\rceil`$ as there. At first bad block $`i\ge2`$ stop at cutoff $`L_{i-1}`$, multiplying the polynomial by the witness moment $`(\alpha_i^{3/4}S_{i,j})^{2\lfloor c_0/\alpha_i\rfloor}`$. As in (10)–(11) there, the support and norm budget holds by taking $`c_0,a`$ small. By independence the first bad witness contributes a factor at most
```math
\exp\left(-c_1\alpha_i^{-1}\log(1/\alpha_i)\right),
```
after absorbing the $`O(T/L_{i-1})`$ cost of (9). At cutoff $`L_j`$ the estimate (11) satisfies
```math
r^{5/4}v^{-1/4}\le
            T^{-1}(1+\sigma+|y|)^{5/4}\alpha_j^{-5/4},
```
so this extra polynomial cost is summable as well, even counting $`J-i+1`$ possible witnesses. The good event has $`\alpha_J\asymp a`$. The first-block failure has probability $`O(e^{-c_2 V^2})`$ by its moment of order $`2\lfloor c_0 V^2\rfloor`$, as in (16) of the shift note. Use (10) and Cauchy–Schwarz on that event. These steps prove the bound of (7) with $`F=1`$ uniformly in this small range.

For a specified fixed sign pattern $`\epsilon`$ through $`Y_0`$, use the conditional nonnegative polynomial bound of the moments note on the later primes, dividing expectations on the pattern by $`\nu(\epsilon)`$. With $`\sigma,y,Y_0`$ fixed the deterministic mean in (11) gains $`N_\epsilon+o(1)`$ where $`N_\epsilon=\sum_{p\le Y_0,\ p\notin S}(a_p/p)(\epsilon_p-m_p)`$. The squared sum loses $`\log\log(2Y_0)+O(1)`$ by (6) of that note. This holds uniformly in the block cutoffs since $`L_1\to\infty`$. The implied constants are absolute once $`X`$ is large enough in terms of the fixed data. The first-block failure is still negligible by (10) even after division by a fixed $`\nu(\epsilon)>0`$. Thus the bound after restoring the pattern probability gains at most
$`\ll \nu(\epsilon)e^{N_\epsilon}(\log(2Y_0))^{-1/2}\ll \nu_1(\epsilon)`$
by (12) of that note. Summing over the patterns proves (7).

Finally for (8) use $`F\le\|F\|_\infty`$. In the range $`c_* T\le |y|\le T e^T`$ use (10). Above it the standard polynomial conductor and height bound from the functional equation and absolute convergence suffices. Indeed a fixed power of $`D\asymp e^{4T}`$ is then bounded by a fixed power of $`|y|`$.

## 4. The first interval of Dirichlet coefficients

Write $`a_n(D)`$ for the Dirichlet coefficients of $`L_D`$. For every $`\varphi\in C_c^\infty((-\infty,1/8))`$ we have
```math
\boxed{\displaystyle
      T\,\mathbb E_X\left[F\sum_{n\ge1}\frac{a_n(D)}n
                                     \varphi(\log n/T)\right]
                             \longrightarrow -K_F\varphi'(0).}   \tag{12}
```
In particular a test supported strictly between $`0`$ and $`1/8`$ has limit zero. We will need cancellation of a full factor $`T`$ to apply (4).

Use the convention $`\widehat\varphi(y)=\int\varphi(u)e^{iyu}\,du`$. At each fixed $`X`$, for real $`b`$,
```math
T\sum_n\frac{a_n(D)}n\varphi(\log n/T)
     =\frac T{2\pi}\int_{\mathbb R}
           \widehat{(e^{bu}\varphi)}(y)\,
                     L_D(1+(b+iy)/T)\,dy .                         \tag{13}
```
First use absolute convergence with $`b>T`$, then shift the complex Mellin line. The newform function is entire, has polynomial growth in any fixed vertical strip for the given $`X`$, and the compact smooth transform decays rapidly on such strips. At $`b=0`$, (6), (8) and (10) justify inserting or removing $`\rho_X`$ in the expectation with $`F`$ at cost $`o(1)`$ by dominated convergence.

Choose $`\delta_0<\delta<1/8`$ positive with $`\operatorname{supp}\varphi\subset(-\infty,\delta_0)`$. On the left of (13) only $`n\le X^{\delta_0}`$ occur. All these coefficients can be evaluated on a sign vector $`\xi`$, using the fixed factors at $`S`$ and the good Euler factors on $`\xi`$, because none of the four twisting primes is in range. Expand the left as $`\sum_d c_d H_d`$. For $`p\notin S`$ and $`\Re z>0`$ let
```math
r_p(z)=\frac{a_p p^{-1-z}}{1+p^{-1-2z}+m_p a_p p^{-1-z}}.
```
This is the coefficient of $`\xi(p)-m_p`$ in the local Euler factor divided by its mean, by adding and subtracting the two values of the factor. It satisfies $`|r_p(z)|\ll p^{-1/2}`$ uniformly since
$`1/p+4/(p-3)<1`$ at all the primes in question.

With $`\psi(u)=e^u\varphi(u)`$ and $`z=(1+iy)/T`$, the coefficients have the exact representation
```math
c_d=\frac T{2\pi}\int_{\mathbb R}
                  \widehat\psi(y) M_1(z)\prod_{p\mid d} r_p(z)\,dy.
                                                                    \tag{14}
```
Indeed at $`\Re z>1/2`$ extract the coefficient in the absolutely convergent Euler product in the centered basis. Equivalently, for fixed $`d`$ take its independent expectation against $`H_d/\nu(H_d^2)`$. The resulting Dirichlet series has the displayed product. It converges absolutely for $`\Re z>0`$ at fixed $`d`$, since outside the finitely many selected primes the mean of each first-power term gains the factor $`m_p=O(p^{-1/2})`$ and the higher powers converge absolutely. Thus Fourier inversion at $`\Re z=1/T`$ gives (14). This calculation involves the independent model, without any interchange of a non-absolutely convergent Euler product on the actual tuples.

For $`\Re z=1/T`$, $`M_1(z)\ll T^{C}`$ uniformly by absolute values on its averaged Euler factors, each $`1+O(p^{-1-1/T})`$ outside $`S`$. More importantly,
```math
M_1(z)=K z+O(|z|^2)                            \tag{15}
```
in a small disk around zero after continuation. To check this, the extraction (6)–(7) of the shift note for $`k=1`$ is
```math
M_1(z)=L_S(1+z)\frac{B(1+2z)}{Z(1+z)B(1+z)}
                       \prod_{p\notin S}\frac{M_{p,1}(z)}{Q_{p,1}(z)} .
```
The residual factors are $`1+O(p^{-3/2+4\varepsilon})`$ on a sufficiently small disk $`|z|<\varepsilon`$, by the same local expansion with $`|p^{-z}|\le p^\varepsilon`$. Shrink it at the finitely many small primes if needed. This proves (15).

In (14), $`T|M_1(z)|\ll1+|y|`$ in the small disk, and outside it the polynomial bound in $`T`$ is absorbed by rapid decay. This proves $`|c_d|\le A^{1+\omega(d)}/\sqrt d`$ for a fixed $`A`$. The support condition $`d\le X^{\delta_0}`$ follows from the original polynomial. Multiplying by $`F`$ preserves these bounds with a larger fixed $`A`$ and support $`\le X^\delta`$ for large $`X`$. Indeed overlapping sign products reduce within the fixed set of primes of $`F`$. Apply (4), then remove $`\rho_X`$ by (13). The limiting expectation is that of the polynomial times $`F`$ under $`\nu`$. Its constant coefficient is calculated as in (14), with the additional multiplier
```math
\nu\left(F\prod_{p\ {\rm tested}}
                          (1+r_p(z)(\xi(p)-m_p))\right).
```
This is bounded and tends to $`\nu_1(F)`$ at zero. Thus (15) and Fourier inversion give
```math
\frac{K_F}{2\pi}\int_{\mathbb R}(1+iy)\widehat\psi(y)\,dy
                   =K_F\big(\psi(0)-\psi'(0)\big)
                   =-K_F\varphi'(0),
```
proving (12).

## 5. The support and its coefficient consequence

The functions $`\Xi_D`$ have nonnegative even coefficients by the paired-zero product. For each fixed $`R_0>0`$ their moduli on $`|z|\le R_0`$ after scaling $`z\mapsto z/T`$ are bounded by $`\Xi_D(R_0/T)`$. Estimate (7) at $`\sigma=R_0,y=0`$ proves local boundedness of $`\mathcal A_X`$. Take any locally uniformly convergent subsequence with limit $`\mathcal A`$. At fixed real $`y`$,
```math
T\,\mathbb E_X[F L_D(1+iy/T)]\ \longrightarrow\
                    e^{-4iy}\mathcal A(iy)
```
along this subsequence. In fact $`\Gamma(1+iy/T) Q_D^{iy/T}=e^{4iy}(1+O_y(1/T))`$ uniformly in $`D`$, so (7) suffices. The limit has modulus $`\ll\nu_1(F)(1+|y|)^{5/4}`$.

Define a tempered distribution $`\rho`$ by
```math
\langle\rho,\varphi\rangle=\frac1{2\pi}
           \int_{\mathbb R} e^{-4iy}\mathcal A(iy)
                                        \widehat\varphi(y)\,dy.
```
For any smooth compactly supported $`\varphi`$, (8) and (13) identify this pairing as the limit along the subsequence of the left side of (12). Thus $`\rho`$ is supported on $`u\ge0`$. Since $`\mathcal A`$ is even, $`\rho`$ is invariant under $`u\mapsto8-u`$. This follows by changing $`y`$ to $`-y`$ in the defining formula. Hence its support lies in $`[0,8]`$. Its transform satisfies
```math
\mathcal A(z)=\langle\rho(u),e^{(4-u)z}\rangle,
```
first on the imaginary axis and then everywhere by compact support and the identity theorem.

By (12) and symmetry,
```math
\rho=K_F(\delta_0'-\delta_8')+\mu,\qquad
                   \operatorname{supp}\mu\subset[1/8,8-1/8].
```
Here $`\langle\delta_a',\varphi\rangle=-\varphi'(a)`$. Pushing $`\mu`$ forward by $`t=4-u`$ gives exactly (1), and the boundary terms in (1) grow at most linearly on the imaginary axis. This proves (2).

For $`m=2n`$, the limit along this subsequence satisfies
```math
\lim \mathbb E_X[F B_{n,D}]
                =K_F+\frac{\langle R(t),t^m\rangle}{2m\,4^{m-1}}.  \tag{16}
```
Put $`r_0=31/8`$. Multiply $`t^m`$ by a smooth cutoff equal to one on a neighborhood of $`[-r_0,r_0]`$ and supported on $`[-r_0-1/m,r_0+1/m]`$, with $`j`$-th derivatives $`O_j(m^j)`$. The $`L^1`$ norm of this test is $`O(r_0^m/m)`$ by integration, and that of its third derivative is $`O(m^2 r_0^m)`$ by the product rule. Its transform is therefore
$`O(r_0^m\min(m^{-1},m^2|y|^{-3}))`$.
Integrating against (2) gives
```math
|\langle R,t^m\rangle|
                             \ll \nu_1(F)m^{5/4}r_0^m.
```
This proves (3) for every subsequential limit, and hence as a limsup by local compactness.

## 6. An explicit formula for the remaining low coefficient

Fix $`0<\delta<1/8`$, and choose a smooth function $`\chi`$ supported in $`(\delta,8-\delta)`$, symmetric about 4 and identically one on a neighborhood of $`[1/8,8-1/8]`$. Take smooth $`b`$ equal to zero on $`(-\infty,1]`$ and one on $`[2,\infty)`$. Define
```math
W_X(u)=\chi(u)(4-u)^2\,b(\sqrt T(4-u)).
```
Then, along the **whole sequence**,
```math
\boxed{\displaystyle
       \mathbb E_X[F B_{1,D}]-K_F
          =\frac T8\mathbb E_X\left[
              F\sum_n\frac{a_n(D)}n W_X(\log n/T)\right]+o_F(1).}  \tag{17}
```
The sum can only involve $`X^\delta<n<X^4 e^{-\sqrt T}`$. It stops below the natural conductor scale $`Q_D\asymp X^4`$. The $`o_F(1)`$ can depend on the fixed cutoffs. At analytic rank two, multiplying by 8 gives the formula for $`\mathbb E_X[F C_D/T]-8K_F`$.

To verify (17), work along any subsequence of §5. For $`\epsilon=T^{-1/2}`$, the $`j`$-th derivative of $`W_X`$ has $`L^1`$ norm $`O_j(\epsilon^{3-j})`$ for $`j\ge3`$. On the transition interval the quadratic factor gives $`\epsilon^2`$ and the width gives another $`\epsilon`$. Thus $`|\widehat W_X(y)|\ll(1+|y|)^{-3}`$. In (13) at $`b=0`$ (the Mellin shift there), the range $`|y|\le c_*T`$ is dominated by the integrable bound $`O_F((1+|y|)^{-3+5/4})`$, by the uniform $`F=1`$ case of §3. For $`|y|>c_* T`$, (8) and $`j`$ integrations by parts give a total bound $`O_{F,j}(\epsilon^{3-j}T^{A+1-j})=o(1)`$ for $`j`$ sufficiently large. Therefore the limit of the sum including its factor $`T`$ is the Fourier pairing of $`\rho`$ with
```math
W(u)=\chi(u)(4-u)_+^2 .
```
This pairing is well defined by the same integrable bound. The sum $`W(u)+W(8-u)=\chi(u)(4-u)^2`$ is smooth. By symmetry each term has the same pairing and their sum pairs to $`\langle R,t^2\rangle`$, since the endpoint derivatives are removed by $`\chi`$. The single pairing is thus $`\langle R,t^2\rangle/2`$. Formula (16) at $`m=2`$ gives $`\langle R,t^2\rangle/16`$ for the discrepancy, proving (17) along every convergent subsequence. Local compactness proves the assertion for the whole sequence.

## 7. Precision needed to extrapolate from high derivatives

For the fixed test define
```math
E_j=\limsup_{X\to\infty}
                     \left|\mathbb E_X[F B_{j,D}]/K_F-1\right|.
```
For integers $`N\ge1,\ M\ge16N`$, we have
```math
\boxed{\displaystyle
     E_1\le C(N/M)^{3/8}
                +(M+1)3^M\max_{N\le j\le M+1}E_j}                \tag{18}
```
with $`C`$ independent of the fixed test. For instance superexponential decay of the $`E_j`$ implies $`E_1=0`$, by taking $`M/N`$ fixed and then arbitrarily large. The geometric bound (3) falls short here.

To prove (18), use $`x=(t/4)^2`$ and the polynomial
```math
P(x)=\sum_{j=0}^M b(j/N)\binom Mj x^j(1-x)^{M-j}
```
with $`0\le b\le1`$ as in §6. Its monomials have degrees at least $`N`$, and the sum of absolute coefficients is at most $`\sum_j\binom Mj 2^{M-j}=3^M`$. Let $`\zeta_0`$ be a fixed smooth function supported inside $`(-4,4)`$ and equal to one near $`[-31/8,31/8]`$. For $`\epsilon=(N/M)^{1/2}`$ put
```math
f(t)=\zeta_0(t)t^2(1-P(x)).
```
We claim $`\|f\|_1\ll\epsilon^3`$, $`\|f'''\|_1\ll1`$. Indeed the $`l`$-th derivative in $`x`$ of $`1-P(x)`$ for $`0\le l\le3`$ is bounded by $`C_l (M/N)^l`$ on $`[0,1]`$. Differentiating the binomial basis gives the falling factorial of $`M`$ times the binomial average of the $`l`$-th forward differences of $`1-b(j/N)`$. These differences are $`O_l(N^{-l})`$ by smoothness and vanish for $`j\ge2N`$. Hence for $`Mx\ge8N`$ there is an additional factor $`O(e^{-c Mx})`$ by the lower binomial tail with $`M-l`$ trials. For example apply Markov's inequality to $`2^{-J}`$ for $`J`$ binomial, using $`\mathbb E 2^{-J}=(1-x/2)^{M-l}`$. In the coordinate $`t=\epsilon v`$ the first three $`v`$-derivatives of $`f(\epsilon v)`$ and the function itself are therefore bounded by $`O(\epsilon^2)`$ times an integrable fixed polynomial times a Gaussian outside a fixed bounded interval, with bound $`O(\epsilon^2)`$ inside. This proves the two norm bounds.

By (2) and $`|\widehat f(y)|\ll\min(\epsilon^3,|y|^{-3})`$, we get
```math
|\langle R,f\rangle|\ll \nu_1(F)\epsilon^{3/4}.
```
On the support of $`R`$, in the sense of functions agreeing on a neighborhood, $`t^2=f(t)+t^2P(x)`$. By (16) each monomial $`t^2x^j`$ has pairing of modulus at most $`16(j+1)K_F E_{j+1}`$. Divide the pairing with $`t^2`$ by $`16 K_F`$, then take the supremum over subsequential limits to get (18).

For comparison the functions of §6 of the jets note permit $`E_n=c^{2n-1}`$ and $`E_1=c`$ while satisfying the support restriction and the vertical bound here whenever $`0<c\le31/32`$, in the corresponding analytic model. The second term $`\pm C z(e^{4cz}-e^{-4cz})`$ has transform supported on the two interior frequencies $`\pm4c`$ and grows only linearly on the imaginary axis. Thus (1)–(3) alone still allow a nonzero interior second moment. The remaining sum in (17) requires control on the actual coefficients of the twists. Even equality of the first mean with $`K_F`$ would require an independent arithmetic comparison before giving the rational leading formula on $`E`$.

The companion [`incidence-character-even-edge-check.py`](../checks/incidence-character-even-edge-check.py) verifies the eight-corner period count, the exact local centered coefficients, the distributional normalizations on finite models and the extrapolation polynomial identities.
