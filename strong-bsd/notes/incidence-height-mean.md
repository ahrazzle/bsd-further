# Height frequencies on the homogeneous incidence family

Use the primitive Euclidean heights of [`incidence-tube.md`](incidence-tube.md) and the residues $`N_f,T_f,R_f`$ of that note and [`affine-residues.md`](affine-residues.md). We work with the original family $`\mathcal H[f]`$, including rational incidence points. This differs from the independent height sums in [`incidence-rational-mean.md`](incidence-rational-mean.md), where angular means were taken before introducing independent height powers.

**Results.** On the homogeneous family the two-frequency mean, and all its coefficients supported at the exceptional primes, have an absolutely convergent representation after extraction of one explicit common factor. The representation continues holomorphically to $`\Re u>0`$. The full coefficients before extraction of that factor continue meromorphically there. The assumptions on the projective coordinates are given below.

Even retaining all those exceptional frequencies can lose the three residues independently. Section 5 gives angular perturbations in the very same family. Every exceptional frequency of each perturbation vanishes. One perturbation changes only $`N_f`$, another only $`T_f`$, and a third only $`R_f`$. The leading constants in the positive-real small-$`u`$ comparison change as well. The obstruction concerns recovery from this restricted frequency family when the angular test varies.

## 1. The coefficients

Take an integral bidegree $`(2,2)`$ model $`\mathscr F`$ with smooth curve and finite projections. Assume that over $`\mathbb Q(i)`$, the two isotropic directions $`(\pm i:1)`$ are unramified for the corresponding projection in each pencil, and that no pair of them is on $`\mathscr F=0`$. Include in $`S`$ the prime 2, the exceptional primes of the tube note and all exceptions to these assumptions on reduction. These exclusions are finite. For primitive integral columns $`v,w`$ modulo separate signs put
```math
n(v)=v_0^2+v_1^2,\quad h_p(v)=v_p(n(v)),\qquad
          n_S(v)=\prod_{p\in S}p^{h_p(v)} .
```
Thus the projective height is $`\sqrt{n(v)}`$. We take $`f`$ smooth on the real angular pair and locally constant on the angular pairs at $`S`$, as in the tube note.

Let $`a_0,b_0>1`$ be fixed real numbers, and take
```math
a=a_0-i\tau,\quad b=b_0-i\sigma,\quad
       s=2+u-a-b,\qquad Z(s)=\zeta^S(s).
```
Write $`L_p(q)=L(q)`$ as in (D2) of [`incidence-diagonal.md`](incidence-diagonal.md), abbreviated D. Initially with $`\Re u`$ sufficiently large, put $`\mathcal L(u)=\prod_{p\notin S}L_p(p^{-2u})`$. For $`h=0,1`$ and positive rational $`S`$-units $`M,N`$, define
```math
\begin{split}
  \mathfrak M_{f,h}(u;M,N)
    ={}& M^{a_0-1/2}N^{b_0-1/2}\operatorname{mean}_{\tau,\sigma}
       M^{-i\tau}N^{-i\sigma}\\
    &\hspace{8mm}\cdot
      \frac{\mathcal H[f](a,b,s)}
                  {(Z(2a)Z(2b))^h\mathcal L(u)} .                  \tag{1}
 \end{split}
```
The mean is over the whole expression to its right on both lines, using normalized averages over $`[-T,T]^2`$ and $`T\to\infty`$. The choice $`h=0`$ keeps the original radial factors. The other choice clears them as in [`incidence-spectral-mean.md`](incidence-spectral-mean.md).

For each prime outside $`S`$ write
```math
\lambda=p^{-1},\quad t=p^{-u},\quad q=t^2,\quad
 A=z^2,\quad B=y^2,\quad C=t/(zy).
```
Let $`H_p^*(z,y;v,w)`$ denote the pencil-normalized weight, and put
```math
B_{p,h}(z,y;v,w)=
      \frac{(1-\lambda z^2)^h(1-\lambda y^2)^h}{L_p(q)}
                         H_p^*(z,y;v,w).
```
Take Laurent coefficients on the two unit circles. Then
```math
\boxed{\displaystyle
   \mathfrak M_{f,h}(u;M,N)
   =\sum_{\substack{v,w\\ n_S(v)=M,\ n_S(w)=N}}
        \frac{f(v,w)}{\sqrt{n(v)n(w)}}
        \prod_{p\notin S}
            [z^{-h_p(v)} y^{-h_p(w)}] B_{p,h}(z,y;v,w).}            \tag{2}
```
In particular a nonintegral $`M`$ or $`N`$ gives zero. The series on the right are independent of $`a_0,b_0`$, converge normally for $`\Re u>0`$ and are absolutely summable over all $`M,N`$ locally uniformly there.

To verify the identity first take $`\Re u>a_0+b_0`$ sufficiently large for absolute coefficient summation in the tube note. On the left the two local spectral variables are $`z=p^{1/2-a_0+i\tau}`$, $`y=p^{1/2-b_0+i\sigma}`$. At these radii the absolutely convergent Euler and height sums can be averaged termwise, by the coefficient estimate (B) at the start of the tube note. The local Laurent coefficients are those on the unit circles. Indeed one can increase the two radii to one, keeping $`|A|,|B|\le1`$, and $`|C|\le p^{a_0+b_0-1-\Re u}`$ small. The diagonal and angular formulas below give normal convergence there.

The archimedean frequencies of the two height powers are $`n(v)^{i\tau}`$, $`n(w)^{i\sigma}`$. By unique factorization a term survives precisely at the indices in (2) and the indicated $`S`$-parts. For example at $`p\notin S`$ the height weight $`p^{-a_0 h_p(v)}`$ combines with $`p^{-(1/2-a_0)h_p(v)}`$ to leave $`p^{-h_p(v)/2}`$. The factors outside the mean in (1) do the same at the exceptional primes. This proves (2) on the starting domain.

## 2. Uniform control on the spectral circles

Fix $`u_0>0`$ and assume $`\Re u\ge u_0`$. We establish estimates independent of the projective pair, even at $`\mathscr F(v,w)=0`$. Use the functions $`W_C,U_v(B,C),U_w(A,C)`$ of [`incidence-four.md`](incidence-four.md), abbreviated F. The defining series extend to the incidence directions whenever $`|C|<1`$ on the spectral torus. Indeed in (8) of [`incidence-recursion.md`](incidence-recursion.md),
```math
(1-\lambda B C^2)G_Q(B,C)
                     =\sum_{k,l\ge0} C^k(\lambda B)^l N_{k,l}.
```
For $`k>l`$ there are at most $`p^l`$ projective directions in the prescribed disk at level $`k`$, and for $`k\le l`$ the quadratic root bound gives $`N_{k,l}\le2p^{k/2}`$, including $`k=0`$. At $`|B|\le1,\ |C|\le c<1`$ these estimates give an absolute sum bounded in terms of $`c`$ alone. The bracket in (F1) is divisible by $`BC`$ as a power series, so after this shift,
```math
|U_v(B,C)|\ll_c p,\qquad |W_C|\ll_c p                   \tag{3}
```
and the analogous bound holds for $`U_w`$ with $`|A|\le1`$. For the $`C`$ shift one may bound at $`(1+c)/2`$. At an incidence direction the coefficientwise identities still hold. The coefficients are locally constant there and agree on the dense complement of the curve. This identifies the values with the original germ in the absolute domain.

If $`\Delta_1(v)=\operatorname{disc}_w\mathscr F(v,w)`$ is a unit, $`U_v`$ is actually constant in $`B,C`$. In an inert fiber $`U_v=-2\gamma`$, $`\gamma=(1+\lambda)^{-1}`$, by §2 of the rational mean note. In a split fiber $`U_v=0`$, also when $`D=v_p(\mathscr F(v,w))>0`$ or $`D=\infty`$. In fact $`N_{k,l}=2`$ for $`1\le k\le l`$, while for $`k>l`$ it is $`\mathbf1_{k-l\le D}`$ by simple lifting. The preceding series then equals
```math
\frac{1+\lambda BC}{(1-\lambda B)(1-\lambda BC)}
                     +\frac{L_C-1}{1-\lambda BC},
            \qquad L_C=\sum_{0\le k\le D} C^k.
```
Substitution in (F1) gives zero. These identities first hold in the convergence domain and give the continuation of the angular function when $`B`$ is made larger. There is a transposed statement for $`U_w`$.

Let $`f_0,a_1,b_1,c_1`$ denote the four scalar entries of (D3) multiplied by $`(1-\lambda z^2)^h(1-\lambda y^2)^h/L_p(q)`$. On the unit circles,
```math
\begin{aligned}
  [z^0 y^0] f_0 &= 1+O_{u_0}(\lambda^2 |t|^2),\\
  a_1-c_1 &=\lambda t z^{-1}y+O_{u_0}(\lambda^2 |t|),\\
  b_1-c_1 &=\lambda t zy^{-1}+O_{u_0}(\lambda^2 |t|),\\
  c_1 &=\lambda t z^{-1}y^{-1}+O_{u_0}(\lambda^2 |t|).
 \end{aligned}                                                     \tag{4}
```
The first line follows by taking constant terms as in §3 of [`incidence-mean-poles.md`](incidence-mean-poles.md). For the last three lines the $`n\ge2`$ tail is $`O_{u_0}(\lambda^2|t|^2)`$, by the bounds of §1 of D with $`|t|\le3^{-u_0}`$. For clarity the $`n=1`$ terms of $`a_1,c_1`$, before the common factor
$`(1-\lambda z^2)^h(1-\lambda y^2)^h/(\mathcal D(z)\mathcal D(y))`$, are
```math
\begin{split}
   &\lambda t\,\frac{1-\lambda q}{F(\lambda q)}
          (z^{-1}-\lambda z)(y+y^{-1}),\\
   &\lambda t\,\frac{1-\lambda^2 q^2}{(1-\lambda^2 q)F(\lambda q)}
          (z^{-1}-\lambda z)(y^{-1}-\lambda y),
 \end{split}
```
where $`F(x)=1-\lambda a_p x+\lambda x^2`$ is the polynomial of D. These use $`F(1)=(1+\lambda)^2\omega`$. The common factor is $`1+O_{u_0}(\lambda)`$. This gives (4).

In (F5) the angular functions multiplying $`a_1-c_1`$ have only nonpositive powers of $`z`$, since $`U_v`$ uses $`B,C`$. Those multiplying $`b_1-c_1`$ have only nonpositive powers of $`y`$. The multiplier $`W_C-\omega`$ of $`c_1`$ has nonpositive powers of both. Thus none of the displayed degree-one main terms in (4) contributes to the double constant term. Applying (3) to the errors gives
```math
[z^0 y^0] B_{p,h}=1+O_{u_0}(\lambda |t|).             \tag{5}
```
In particular the estimate on the incidence curve itself is summable in the prime.

## 3. The height primes

Choose $`0<\delta<\min(1/4,u_0/4)`$ and put $`R=1/2+\delta,\ R'=1/2-\delta`$. At $`p\notin S`$ write $`d=h_p(v), e=h_p(w)`$. We claim for $`d+e>0`$
```math
\left|[z^{-d}y^{-e}] B_{p,h}(z,y;v,w)\right|
                                \ll_{u_0,\delta} p^{-R(d+e)} .     \tag{6}
```
The proof uses that divisibility of the height square forces a primitive column into an isotropic direction modulo $`p`$, so the corresponding discriminant is a unit by the hypotheses of §1.

If $`d,e>0`$, both discriminants are units and the pair is off incidence even modulo $`p`$. Thus $`W_C=0`$ and $`U_v,U_w`$ are constants as in §2. Shrink both radii to $`p^{-R}`$. For $`M(z)=\max(|z|,|z|^{-1})`$, the geometric ratio in (D5) stays bounded by
```math
\lambda |t| M(z)M(y)\le p^{-u_0+2\delta}<1 .
```
The reciprocal products $`1/\mathcal D`$ are uniformly bounded there, since $`\lambda |z|^2\le1/3`$, $`\lambda |q|/|z|^2\le p^{-2u_0+2\delta}`$, and likewise for $`y`$. The bound in §1 of D gives a uniform bound for all four scalar entries and hence (6) by Laurent coefficient estimation. The fact that $`|C|`$ can exceed one in this case causes no problem for the constant angular functions.

If $`d>0,\ e=0`$, change the two radii by
```math
|z|=p^{-R v'},\qquad |y|=p^{R'v'}
                                      \quad(0\le v'\le1).
```
Here $`|C|\le p^{-u_0+2\delta}`$, $`|A|\le1`$, and $`U_v(B,C)`$ is constant by the first discriminant assumption. Thus (3) controls the remaining angular functions. The scalar products converge throughout the deformation since the ratio in (D5) is at most $`p^{-u_0}`$, and $`\lambda |y|^2\le p^{-2\delta}`$ keeps even the uncleared radial factor away from zero.

At the final radii $`a_1,f_0`$ are uniformly bounded and
```math
|b_1|+|c_1|\ll_{u_0,\delta}p^{-1}.
```
Indeed every positive degree term in these last two coordinates contains a factor $`y^{-1}-\lambda y`$ times a degree $`n-1`$ polynomial in $`y`$, as in (3) of the mean poles note. Relative to the bound in §1 of D by a polynomial in $`n`$ times $`M(y)^n`$, this gains $`O(|y|^{-2}+\lambda)=O(p^{-1+2\delta})`$. The terms start at $`n=1`$ with geometric ratio at most $`p^{-u_0}`$, giving the asserted bound. This absorbs the two factors of size $`O(p)`$ in the respective terms of (F5). Cauchy's formula now gives (6). If $`e>0,\ d=0`$ exchange the two coordinates. Each of these contour deformations takes place in a neighborhood of the indicated family of tori on which the corresponding Laurent function is holomorphic. One can thus use successive small changes in the two radii.

## 4. Continuation

For a positive integer $`n`$, write $`n=n_S n'`$ with $`n_S`$ supported on $`S`$ and $`n'`$ prime to $`S`$. The product of the constant factors in (6) over the prime divisors of $`n(v)' n(w)'`$ is bounded by
$`O_{u_0,\delta}((n(v)' n(w)')^{\delta/2})`$, by absorbing the constant into $`p^{\delta/2}`$ except at finitely many primes. All other primes give a bounded product by (5). The right hand side of (2), even in absolute sum over all $`M,N`$, is therefore bounded by a constant times the square of
```math
\sum_{n\ge1}\frac{r_2(n)}
               {n_S^{1/2}(n')^{1+\delta/2}},
```
where $`r_2(n)`$ counts representations by the sum of two squares. The elementary bound $`r_2(n)\le4\tau(n)\ll_\epsilon n^\epsilon`$ follows from factorization in the Gaussian integers and the divisor bound. Taking $`0<\epsilon<\min(1/2,\delta/2)`$, the $`S`$-part sums in finitely many geometric series and the other part converges. This proves normal convergence and the claimed holomorphic continuation of (1).

To restore the common scalar, use (D11) and
```math
\prod_{p\notin S} C_p(p^{-2u})
          =\prod_{j\ge1}
            \frac{Z(4ju)Z(1+2ju)L^S(E,1+2ju)}{Z(2ju)^2}.
```
Here $`E`$ denotes the Jacobian, with the good local traces of the curve. The equality holds initially by the Euler products. The right hand side is meromorphic on $`\Re u>0`$ by the separate continuations of the ordinary zeta and elliptic $`L`$-functions as used in the affine residue note, and by normal convergence of the tails. The product of the local ratios $`L_p/C_p`$ is holomorphic and nonzero there by (D11). Hence $`\mathcal L(u)\mathfrak M_{f,h}(u;M,N)`$ is a meromorphic continuation of the corresponding original mean, including $`h=0`$ without radial clearing.

The argument extracts the frequencies in the region of absolute convergence. It then continues the extracted coefficients. It requires no assertion that the mean of values of a globally continued incidence family exists on any additional vertical plane.

## 5. Which residues are invisible?

Every spectral monomial in $`B_{p,h}`$ has its two exponents of equal parity. This follows from $`A=z^2,\ B=y^2,\ C=t/(zy)`$, first in the germ and then by continuation, or by invariance under $`(z,y)\mapsto(-z,-y)`$. Consequently **all** the frequencies in (1) miss every pair violating
```math
h_p(v)\equiv h_p(w)\pmod2
                                   \qquad(p\notin S).              \tag{7}
```
There is a useful arithmetic constraint even at the exceptional primes. For a primitive vector $`v`$, $`n(v)`$ is not divisible by any prime $`p\equiv3\bmod4`$. Thus (7) requires the square class of $`n(v)/n(w)`$ to lie in the subgroup of $`\mathbb Q^\times/\mathbb Q^{\times2}`$ generated by $`2`$ and the primes in $`S`$ congruent to one modulo four.

### A test for the single mean

For illustration, on the model in §2 of [`incidence-audit.md`](incidence-audit.md) take $`5\in S`$. The first coordinate is $`x=v_0/v_1`$. The test $`\mathbf1_{x=3\bmod5}`$ contributes zero to $`M=N=1`$ in (1), since $`5\mid n(v)`$. The first discriminant $`4x^3-4x+1`$ is $`2\bmod5`$ at $`x=3`$, so no incidence point is detected by this test. By (15), (18) of the tube note and (2) of the affine residue note, adding $`c`$ times this test to one leaves $`N_1,R_1`$ unchanged and multiplies $`T_1`$ by $`1+c/6`$. In particular the quotient of residues is not determined by this mean among variable angular tests.

### An example for all the exceptional frequencies

We next make all three residue functionals independent on the common kernel of (1). We specify the coordinates and the exceptional set, so the construction is an example within the stated hypotheses. Start with
```math
E:\quad y^2+y=x^3-x
```
and the model of the incidence audit, with affine directions $`x`$ and $`w=y/x`$ and equation
$`x^2-xw^2-w-1=0`$. Apply the integral shear $`x'=x+m`$. Take $`m`$ to be the product of the primes in a finite initial set $`S_0`$ containing $`2,37`$, the primes required by the tube note, and all divisors of $`1601\cdot41\cdot34\cdot26`$. The determinant-one shear preserves smoothness and finite projections at the original good primes. In particular any absolute lower prime cutoff can be included before choosing $`m`$.

At $`P_*=(0,-1)`$ on $`E`$ the two directions are $`(m:1)`$ and $`(1:0)`$. The norm-square ratio is $`m^2+1`$, a nonsquare coprime to the primes of $`S_0`$. No prime dividing it needs to be added for the isotropic hypotheses of §1. In fact modulo any such prime the original $`x`$ at the two isotropic $`x'`$ directions is $`0`$ or $`-2m`$, and the second isotropic directions are $`w=\pm m`$ with $`m^2=-1`$. The two discriminants and the incidence value there are
```math
\begin{array}{c|c}
 \text{expression}&\text{possible values}\\ \hline
 4x^3-4x+1 &1,\ 1+40m\\
 w^4+4w+4 &5\pm4m\\
 x^2-xw^2-w-1 &-1\pm m,\ -5-m,\ -5-3m.
 \end{array}
```
Their norms after replacing $`m`$ by $`i`$ divide a product of the indicated excluded integers and 2. Thus they are all units at the primes in question. This also certifies nonvanishing of the analogous values at the isotropic directions over $`\mathbb Q(i)`$ by reduction. Enlarge $`S_0`$ to $`S_1`$ by all remaining finitely many exceptions in §1. Still $`m^2+1`$ is coprime to $`S_1`$.

Choose an arbitrarily large prime $`\ell\notin S_1`$ with
```math
\ell\equiv7\pmod8,\qquad
   \left(\frac p\ell\right)=1\quad(p\in S_1,\ p\equiv1\bmod4),
          \qquad \left(\frac{m^2+1}{\ell}\right)=-1.              \tag{8}
```
Indeed each prime dividing the odd integer $`m^2+1`$ is one modulo four, and at least one has odd valuation. Prescribe a nonresidue at one such prime and a residue at every other one, as well as at the indicated primes of $`S_1`$. Quadratic reciprocity, the Chinese remainder theorem and Dirichlet's theorem on primes in progressions give (8). Set $`S=S_1\cup\{\ell\}`$. This adds no generator to the square-class subgroup in (7). Since 2 is also a square modulo $`\ell`$, all the exceptional frequencies vanish on tests supported on the mask
```math
\mathcal E=\left\{(v,w):
             \left(\frac{n(v)/n(w)}{\ell}\right)=-1\right\}.       \tag{9}
```
Here $`n(v),n(w)`$ are units modulo $`\ell`$ on every projective direction. The test is independent of the chosen representatives.

For each fixed first direction modulo $`\ell`$ there are $`(\ell+1)/2`$ second directions inside the mask. Indeed the norm from $`\mathbb F_{\ell^2}^\times`$ to $`\mathbb F_\ell^\times`$ is onto, and its quadratic character is unchanged on multiplication by rational scalars. Also there exists a first direction $`v_0`$ modulo $`\ell`$ with no point of the incidence curve above it. Otherwise, since at most four directions are branch values, there would be at least $`2(\ell+1)-4`$ points, contradicting Hasse at large $`\ell`$.

Write $`v_*,w_*`$ for the reductions of the directions at $`P_*`$, a pair in (9). Choose $`w_0`$ with $`(v_*,w_0)\in\mathcal E`$ off the incidence curve modulo $`\ell`$, and $`w_1`$ with $`(v_0,w_1)\in\mathcal E`$. These choices exist since at most two second directions are incident to a given first one. For $`I(v',w')`$ the indicator of a residue pair modulo $`\ell`$, define
```math
E_T=I(v_0,w_1),\qquad
   E_N=I(v_*,w_0)-I(v_0,w_1),\qquad
   E_R=I(v_*,w_*)-I(v_*,w_0).
```
All three are supported in (9), so each contributes zero to every coefficient (1) and its continuation, with or without the radial factors.

### Exact effects on the residues

For sufficiently large real $`u`$ the tube and affine residue formulas give
```math
\frac{T_f}{T_1}=P_1P_2 f,\qquad
  \frac{N_f}{N_1}=\frac{\Theta_{P_2 f}(u,0)}{\Theta_1(u,0)},\qquad
  \frac{R_f}{R_1}=\frac{\Theta_f(u/2,u/2)}{\Theta_1(u/2,u/2)} .
                                                                    \tag{10}
```
The $`\Theta`$'s here are the rational incidence point sums in those notes. These identities extend by the separate meromorphic continuations. For the three tests the matrix of relative effects is diagonal. Its diagonal entries are respectively
```math
\frac1{(\ell+1)^2},\qquad
 \frac1{\ell+1}
   \frac{\Theta_{\mathbf1_{v=v_*}}(u,0)}{\Theta_1(u,0)},\qquad
   \frac{\Theta_{I(v_*,w_*)}(u/2,u/2)}
        {\Theta_1(u/2,u/2)}.                                     \tag{11}
```
Indeed $`E_T`$ averages to $`(\ell+1)^{-2}`$ and its first-direction support contains no incidence points. $`E_N`$ has angular mean zero and vanishes on incidence, while its second average distinguishes the first directions $`v_*,v_0`$. Finally $`P_2E_R=0`$ and on incidence $`E_R=I(v_*,w_*)`$. Both numerators in (11) contain $`P_*`$. In particular every diagonal entry is strictly positive.

As a finite check independent of the choice of a large initial cutoff, the companion [`incidence-height-check.py`](../checks/incidence-height-check.py) takes the illustrative shear $`m=2`$, the generators $`2,37,41,1601`$ and the inert prime $`\ell=863`$. For this shear the norms at the two isotropic directions of the first and second discriminants are $`1601,41`$, respectively, and the incidence values there have norms 4 or 16. The program checks the characters, enumerates the $`864^2`$ projective pairs, finds 888 incidence points, and takes the three support pairs $`(5,0),(2,0),(2,\infty)`$ in the sheared coordinates. The matrix of unnormalized finite sums of the three masks, summing respectively on the full grid, after summing over the second coordinate on each curve point, and directly on the curve, is $`\operatorname{diag}(1,2,1)`$. This check concerns only the finite mask construction.

The positive limits of (11) as $`u\downarrow0`$ follow from the same canonical Gaussian calculation as in §3 of the affine residue note, applied to the finitely many cosets of the kernel of reduction in $`E(\mathbb Q)`$. Each coset has the same leading mass. Translation changes lattice coordinates by a fixed vector, and the height errors $`O(1+\sqrt{\widehat h})`$ are negligible after rescaling by $`\sqrt u`$. In rank zero the count on the finite group gives the same conclusion. Thus the two theta ratios tend to the fractions of the reduction image with first direction $`v_*`$ and with the specified pair $`(v_*,w_*)`$, respectively.

Taking the angular test $`1+c_T E_T+c_N E_N+c_R E_R`$ with small real coefficients even preserves strict positivity of the test. All its exceptional frequencies agree with those of the constant test, but its three residue constants vary independently. This proves the loss of information for the stated projection. It leaves open an independent computation for the specific fixed test $`1`$ using further input. Retaining every rational frequency, including arbitrary good-prime frequencies, would recover the original absolutely convergent Fourier series in the initial region by uniqueness. Such recovery by itself would still have to be related to a torsor mass.
