# A single limit over all Selmer coverings

Use the notation of [`incidence-character-covers.md`](incidence-character-covers.md), including the full real period $`\Omega_E`$, the full abscissa regulator $`R_E`$, the rational and analytic ranks $`r,b`$, and $`\mathcal X=\mathrm{Ш}(E/\mathbb Q)`$. We give a single sequence of rational numbers combining the zero and nonzero frequencies of [`incidence-character-dual.md`](incidence-character-dual.md). Unlike (10) of the covering note, this sequence uses the **actual models of all classes** at each new descent level. It requires no uniform bound for the heights of those models, and no choice of Mordell–Weil generators.

For $`m\ge5`$, $`k\ge6`$, put $`h_m=\#\operatorname{Sel}_m(E)`$ and $`K=2^k`$. The estimate will be
```math
\boxed{\displaystyle
           Z_{m,k}=
             \frac{C_E d_E^2}{cR_E}\,
             \frac{K^{r-b}}{\#\mathcal X[m]}
               (1+O_E(K^{-1})) .}                                 \tag{1}
```
The constant is independent of $`m`$ and of the covering models. Although finite, the prescription has no practical size bound asserted here. The open comparison is
```math
\lim_{n\to\infty} Z_{n!,\,k(n)}=\Omega_E,\qquad
         k(n)=\max(6,n+\lceil\log_2 h_{n!}\rceil),\quad n\ge3 .      \tag{2}
```
As explained at the end, (2) is equivalent to all three assertions of strong BSD, including finiteness.

## 1. Rational height boxes

Use a global minimal model for $`E`$ and write $`x_E:E\to\mathbb P^1`$ for its abscissa map, sending $`O`$ to infinity. For each $`\xi\in\operatorname{Sel}_m(E)`$ use a complete degree-$`m`$ embedding $`C_\xi\subset\mathbb P^{m-1}`$ as in the covering note. Retain the covering map $`\pi_\xi:C_\xi\to E`$, given by multiplication by $`m`$ before twisting. It descends since translations by $`m`$-torsion preserve that map. Use
```math
X_\xi=x_E\circ\pi_\xi .
```
For $`X=[u:v]\in\mathbb P^1(\mathbb Q)`$ in coprime coordinates put $`j(X)=\lceil\log_2\max(|u|,|v|)\rceil`$, with $`j(\infty)=0`$. This uses only a bit length. We use the cutoff
```math
J=m^2 K k .                          \tag{3}
```

Choose a finite list of pairs of forms of matching degrees defining $`X_\xi`$ on opens covering $`C_\xi`$. Such a list exists since the morphism is locally a ratio of regular functions, and one can shrink to principal opens in projective coordinate charts and clear denominators. We can take each pair on its entire locus of definition on the curve, by agreement on a dense open. On an ambient rational vector take the first defined pair in list order and assign weight zero if there is none.

Choose an integer $`U\ge1`$ so that all rational points on $`C_\xi`$ with $`j(X_\xi)\le J`$ have primitive representative of sup norm at most $`U`$. The following explicit method for choosing $`U`$ does not need a search for such points. For each coordinate ratio $`Y=v_i/v_j`$, take a nonzero polynomial relation over $`\mathbb Q(X_\xi)`$ since $`X_\xi`$ is nonconstant. Clear denominators, remove the common polynomial factor of the coefficients and homogenize in the two $`X_\xi`$ coordinates to the maximum coefficient degree. Clear constant denominators. The resulting integral coefficient forms have no common projective zero, including at infinity. This relies on the one-variable gcd before homogenization. The relations can also be found by enumerating degrees and solving linear systems in the coordinate ring.

For a relation of coefficient degree $`D`$ and maximum coefficient 1-norm $`L`$, the specialized coefficients have magnitude at most $`L 2^{DJ}`$. The specialized relation is nonzero. At finite $`Y`$ the rational root theorem bounds the multiplicative height of $`Y`$ by $`\max(1,L2^{DJ})`$, removing any power of the variable for a nonzero root. This argument applies wherever $`v_j\ne0`$ by the polynomial identity on that chart. If $`U_0`$ is the maximum of these bounds, take $`U=U_0^{m-1}`$. Indeed normalizing one coordinate to one and clearing the other $`m-1`$ denominators by their product gives this bound.

## 2. The nonzero frequencies

For the chosen model let $`G_i`$ and the excluded prime set $`S`$ be as in §3 of the dual note. In these and the other choices below the data may depend on $`\xi,m,k`$. Put
```math
D_0=\max(1,\max_i\|G_i\|_1 U^{\deg G_i}),\qquad
      L_0=(2U+1)^m.
```
Choose any square-free $`q`$ whose primes lie outside $`S`$ above $`(256m^2)^4`$ and with
```math
q>D_0(K h_m L_0)^4 .                       \tag{4}
```
For definiteness one may use the first prime satisfying the conditions. The bound (4) of the dual note gives a total error at most $`(K h_m)^{-1}`$ in replacing the indicator of the curve by its rational Fourier coefficient $`A_q(v)`$ over the whole box with any weights of modulus at most one. This estimate explains the dependence on the particular model.

Define
```math
\begin{aligned}
   \gamma_k&=4\left(\sum_{i=0}^{K-1}\frac{(-1)^i}{2i+1}\right)
                    \left(\sum_{i=1}^k\frac1{i2^i}\right),\quad
   x=1-\frac{\gamma_k}{m^2 K},\\
   T_{\xi,k}&=\sum_{\substack{v\ {\rm primitive}/\{\pm1\}\\
                    \|v\|_\infty\le U,\ j(X_\xi(v))\le J}}
                                x^{j(X_\xi(v))}A_q(v),\\
   F_{m,k}&=\frac1{h_m}\sum_{\xi\in\operatorname{Sel}_m(E)} T_{\xi,k}^2 .
 \end{aligned}                                                       \tag{5}
```
Only vectors for which the chosen pairs give a value are included. Here $`0<x<1`$ and $`\gamma_k=\pi\log2+O(K^{-1})`$ by the alternating series and the logarithm series. In (5) the square is **inside** the Selmer average. The sign choice has no effect. All the transforms are rational by summation over scalar orbits, or the subspace formulas of the contact note.

## 3. A uniform calculation on the soluble classes

On any class with no rational point we have $`|T_{\xi,k}|\le (K h_m)^{-1}`$ by (4). On a soluble class take a rational origin on $`C_\xi`$ for the proof only. Under this identification $`X_\xi(P)=x_E(mP+R)`$ for some $`R\in E(\mathbb Q)`$. The full canonical height $`H`$ satisfies
```math
j(x_E(Q))=\frac{H(Q)}{\log2}+O_E(1)
                        \quad\text{for every } Q\in E(\mathbb Q).
```
Crucially the argument here is on the **fixed base curve** $`E`$. Use the Gaussian parameter
```math
t_*=-\frac{\pi\log 2}{m^2\log x}=K(1+O(K^{-1})).
```
With this parameter
```math
x^{j(x_E(Q))}=e^{-\pi H(Q)/(m^2 t_*)}
                                    (1+O_E(1/(m^2K))).
```

Let $`\Lambda`$ be the Euclidean Mordell–Weil lattice for $`H`$, of covolume $`\sqrt{R_E}`$. Suppressing torsion, $`H(mP+R)/m^2=\|P+R/m\|^2`$. Uniformly for any translate $`z`$ and $`t\to\infty`$, Poisson summation gives
```math
\begin{aligned}
 \sum_{P\in\Lambda}e^{-\pi\|P+z\|^2/t}
   &=\frac{t^{r/2}}{\sqrt{R_E}}
        \sum_{y\in\Lambda^*}e^{-\pi t\|y\|^2} e^{2\pi i y\cdot z}\\
   &=\frac{t^{r/2}}{\sqrt{R_E}}\left(1+O_E(e^{-c_E t})\right)
 \end{aligned}
```
for some $`c_E>0`$, also in rank zero with no error. The tail discarded by (3) changes the mass by a relative $`O_E(K^{-1})`$. In fact when $`j>J`$, one half of the exponential is at most $`\exp(-(\pi\log2+o(1))k/2+O_E(1/K))=O_E(2^{-k})`$. Sum the other half using the same estimate with $`2t_*`$. This works uniformly even if the chosen origin has very large height.

Counting the $`d_E`$ torsion choices and absorbing the absolute Fourier error gives, on every soluble class,
```math
T_{\xi,k}=\frac{d_E K^{r/2}}{\sqrt{R_E}}
                                  (1+O_E(K^{-1})).
```
By the Kummer sequence the soluble fraction is $`1/\#\mathcal X[m]`$. The contribution to the average of squares from all other classes is at most $`(K h_m)^{-2}`$. Since $`\#\mathcal X[m]\le h_m`$, this gives the uniform relative estimate
```math
F_{m,k}=\frac{d_E^2 K^r}{R_E\,\#\mathcal X[m]}
                                  (1+O_E(K^{-1})).                 \tag{6}
```
The extra factor $`h_m`$ in (4) protects precisely against dilution by a large number of nonsoluble classes.

There is an exact version of the calculation before truncation. Replace each $`T_{\xi,k}`$ by the sum over the rational points of its covering of $`e^{-\pi H(\pi_\xi(P))/(m^2 t)}`$ with any real $`t>0`$. For the resulting average $`F_m^{\rm can}(t)`$,
```math
F_m^{\rm can}(t)=
 \frac{d_E^2 t^r}{R_E\,\#\mathcal X[m]}
 \sum_{\substack{y,z\in\Lambda^*\\ y+z\in m\Lambda^*}}
                         e^{-\pi t(\|y\|^2+\|z\|^2)}.                 \tag{7}
```
Indeed $`R`$ modulo $`mE(\mathbb Q)`$ runs once over the Kummer classes as $`\xi`$ runs over the soluble elements, up to an immaterial overall sign convention. Its free part runs uniformly over $`\Lambda/m\Lambda`$. Orthogonality after squaring the Poisson formula imposes the displayed condition. In particular the exact correction to the zero dual term is nonnegative. This positivity concerns the canonical model of the count. It supplies no upper or lower comparison with the period in (2).

## 4. The origin and the period

Use the zero frequencies on the trivial covering embedded by $`|m[O]|`$ with the monomials of pole orders $`0,2,3,\ldots,m`$ on the minimal model of $`E`$. Explicitly use $`1,x_E^i`$ and $`x_E^i y_E`$ with the indicated pole orders. These give a basis at every good prime, including small characteristics, by the pole orders and Riemann–Roch. Take $`S`$ equal to the set of bad primes in this calculation. Invert $`A_q(0)`$ of the dual note by Dirichlet convolution, and divide the resulting coefficient at $`q`$ by $`q`$, calling it $`b_q`$. By (3) there these are exactly the $`b_q`$ of [`incidence-character-reciprocal.md`](incidence-character-reciprocal.md). In particular they vanish for $`q`$ divisible by a bad prime.

For a rational finite calculation set $`Y=2^{k^2}`$, let $`V_k`$ denote the product of bad projective counts divided by $`p^k`$ at each bad prime as in that note, and use
```math
\begin{aligned}
   w(q)&=Y^{-2}\max\{l\in\mathbb Z_{\ge0}:q l^K\le Y^{2K}\},\\
   B(k)&=\frac1{V_k}\sum_{q\le Y} b_q w(q)(1-q/Y)^{12},
        \qquad Z_{m,k}=B(k)F_{m,k}.
 \end{aligned}                                                       \tag{8}
```
This version uses a cutoff $`2^{k^2}`$ for a spectral increment $`1/K`$. The elementary rounding error is $`O_E(Y^{-1})`$ since $`|b_q|\le2`$ and $`V_k`$ is eventually a positive constant. By the same Mellin integral as in §2 of the reciprocal note, moving to real part $`-1/4`$ gives
```math
B(k)=\frac{L^{(S)}(E,1+1/K)}{V_k}+O_E(Y^{-1/4})
           =\frac{C_E}{c K^b}(1+O_E(K^{-1})).
```
The first error is smaller than $`K^{-b-1}`$ for all sufficiently large $`k`$ since $`E`$ is fixed. The local identity used here is $`V_k=c\prod_{p\in S}(1-a_p(E)/p)`$ eventually. This proves (1) by (6).

With $`m=n!`$ and the $`k(n)`$ from (2), $`K\ge2^n h_m`$. If $`r>b`$, the magnitude in (1) diverges since $`K/\#\mathcal X[m]\ge 2^n`$. If $`r<b`$, the sequence tends to zero. With $`r=b`$ and infinite $`\mathcal X`$, the orders $`\#\mathcal X[n!]`$ increase without bound, again giving zero. For equal ranks and finite $`\mathcal X`$ the order eventually stabilizes and the limit in (2) is
```math
\frac{C_E d_E^2}{c R_E\,\#\mathcal X}.
```
This proves the stated equivalence. The calculation of the limit here used both analytic continuation and the decomposition into soluble and nonsoluble classes. A separate evaluation giving $`\Omega_E`$ remains open.

The companion [`incidence-character-diagonal.py`](../checks/incidence-character-diagonal.py) checks the finite orthogonality behind (7), the height boxes in sample coordinates, and the parameter and rounding inequalities. These are finite checks, independent of the asserted equivalence.
