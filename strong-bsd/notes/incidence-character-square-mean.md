# An integer count for the square of the real rank-two leading term

Let $`A:y^2=x(x-10)(x-17)`$, with full real period $`\Omega`$ for the minimal differential and $`C_A=L''(A,1)/2`$. Assume analytic rank two on $`A`$. We give a single-limit formula for $`(C_A/\Omega)^2`$ from ranks and integer invariants of positive twists. The counted twists all have rank zero. A growing collection of local tests is permitted in the full moment calculation, and the rate below is uniform for each fixed choice of the growth exponent.

The analytic hypotheses are RH for all rational quadratic twists of $`A`$, standard modularity, the completed product, Hasse's bound and the fixed symmetric-square facts in [`incidence-character-mixed.md`](incidence-character-mixed.md), called the mixed note. We use also the classical bound for the reciprocal of the Riemann zeta function on $`\Re s\ge1`$ away from one, for instance $`O(\log(2+|\Im s|))`$ for $`|\Im s|\ge1`$. For the integer interpretation assume the rational rank-zero leading formula, rank equality and finiteness as in [`twists.md`](twists.md). There is no higher-rank leading formula among the inputs.

## 1. The count

Put $`S=\{2,3,5,7,11,17\}`$ and take the family of positive squarefree $`d`$ satisfying
```math
d\equiv1\bmod8,\qquad (d/p)=1
                                    \quad(p\in S,\ p\ne2).
```
Write $`A_d=A^{(d)}`$ and $`\chi_d(p)=(d/p)`$ at odd primes. These twists have positive sign since the discriminant is positive and locally square at the conductor primes. Use $`\Phi\ge0`$ smooth supported in $`(1,2)`$ with integral one. Let $`\mathbb E_X`$ be the normalized average with weights $`\Phi(d/X)`$. As in (14) of the mixed note, the total weight is
```math
c_S X+O_{\Phi,S}(\sqrt X),\qquad
 c_S=\frac18\prod_{p\in S,\ p\ne2}\frac{p-1}{2p}
                     \prod_{p\notin S}(1-p^{-2}).
```
Indeed Möbius inversion on square factors gives $`O(1)`$ error per divisor up to $`\sqrt{2X}`$ in the fixed progression sums, and the remaining density tail costs $`O(\sqrt X)`$.

Fix $`0<\alpha<1`$. For the following growing test use
```math
T=\log X,\quad Y=T^\alpha,\quad L_0=\log Y,\quad
           \theta=L_0^{-1/2},\qquad
           g(u)=2(1-u)_+-(1-2u)_+\quad(u\ge0).
```
Thus $`g=1`$ through $`1/2`$, decreasing linearly to zero at 1. For $`p\notin S`$ let
```math
\begin{split}
       x_p&=p^{-\theta} g(\log p/L_0),\\
       f_p(e)&=1-x_p+\frac{2(p+1)}p x_p\mathbf1_{e=1},\\
       F_Y(\xi)&=\prod_{p\le Y,\ p\notin S} f_p(\xi(p)).
 \end{split}                                                       \tag{1}
```
Under the squarefree law $`\nu_p(0)=1/(p+1),\ \nu_p(\pm1)=p/(2(p+1))`$, the new law is $`(1-x_p)\nu_p+x_p\delta_1`$.

The analytic result is
```math
\boxed{\displaystyle
     \mathbb E_X[F_Y(\chi_d)L(A_d,1)^2]
                =8 T\theta^5 C_A^2(1+O_{\alpha,\Phi}(\theta)).}    \tag{2}
```
Define $`V_X=\lceil T\rceil`$ and form the integer
```math
I_X=\sum_{\substack{d\ {\rm in\ the\ family}\\
                          X<d<2X,\ \operatorname{rank}A_d(\mathbb Q)=0}}
         \left\lfloor V_X\frac Xd\Phi(d/X)F_Y(\chi_d)\right\rfloor
               16^{\omega(d)}\,\#\operatorname{Sha}(A_d/\mathbb Q)^2 .
```
Here $`\omega(d)`$ is the number of prime factors. Under the extra arithmetic hypotheses,
```math
\boxed{\displaystyle
          \frac{I_X}{8c_S X^2 V_X T\theta^5}
                        =(C_A/\Omega)^2(1+O_{\alpha,\Phi}(\theta)).} \tag{3}
```
The only part of the summands involving global arithmetic beyond the selection of rank zero is the square of a finite group order. The regulator and the Tate–Shafarevich group of $`A`$ itself do not enter this count. In particular identifying the limit independently with
$`\operatorname{Reg}(A/\mathbb Q)^2\#\operatorname{Sha}(A/\mathbb Q)^2`$
would establish the rational rank-two leading formula for $`A`$. The result here does not make that identification.

For (3), the torsion order of every twist in the family is exactly four. There are four rational points killed by two, and the reductions at 3 and 11 have orders 4 and 16, respectively, by direct counting and the chosen square classes. Use injectivity on torsion away from the residue characteristic at each prime. The old component product is 16, unchanged by local splitting, and each $`p\mid d`$ contributes four by full rational two-torsion and the split $`I_0^*`$ calculation of §8 of the mixed note. The positive-twist period is $`\Omega/\sqrt d`$ on the explicit minimal models. Thus rank zero gives
```math
L(A_d,1)=\Omega\, 4^{\omega(d)}
                         \#\operatorname{Sha}(A_d/\mathbb Q)/\sqrt d .
```
At higher rank $`L(A_d,1)=0`$. Section 3 also gives the unweighted estimate
$`\sum_{X<d<2X}|L(A_d,1)|^2\ll XT`$
on this family. Consequently rounding the weights costs $`O(X^2 T)`$ in $`I_X`$, a relative $`O(T^{-1}L_0^{5/2})`$ by (2). This proves (3) from (2).

## 2. Controlling the growing local factors

We record the analytic estimate needed for the test. Let $`a_p=a_p(A)`$, $`\lambda(p)=a_p/\sqrt p`$, and let $`L_A^S`$ denote the base function omitting $`S`$. Uniformly on $`0\le\Re z\le1/4,\ |\Im z|\le Y^2`$ we have
```math
\begin{split}
  \Re\sum_{p\le Y,\ p\notin S} \frac{a_p x_p}{p^{1+z}}
        &\ll \log(2L_0)+\log(2+|\Im z|),\\
   \left|\sum_{p\le Y,\ p\notin S} \frac{a_p x_p\log p}{p^{1+z}}\right|
        &\ll L_0^{C}.                                              \tag{4}
 \end{split}
```
At $`z=0`$ the corresponding product satisfies
```math
\prod_{p\le Y,\ p\notin S}(1-a_p x_p/p+x_p^2/p)
              =L_A^S(1+\theta)^{-1}
                               (1+O(e^{-c\sqrt{L_0}})).            \tag{5}
```
Here and below $`c>0`$ is allowed to decrease.

We include a proof to avoid requiring a uniform prime number theorem with large imaginary shifts. Write $`v=\theta+\Re z,\ t=\Im z`$. In the triangular Perron formula for the fixed completed function $`L_A`$, take log cutoff $`L`$ equal to $`L_0`$ and $`L_0/2`$. Its logarithm polynomial satisfies
```math
\sum_{2\le n\le e^L}
      \frac{\Lambda_A(n)}{n^{1+v+it}\log n}(1-\log n/L)
       =\log L_A(1+v+it)-\frac{\ell_A(1+v+it)}L
                                   +O(e^{-c\sqrt{L_0}}),
                                                                    \tag{6}
```
where $`\ell_A=-L_A'/L_A`$ and the branch of the logarithm comes from the right. Indeed the integrated nontrivial zero terms have total modulus at most
```math
\frac{e^{-Lv}}{L^2}\sum_\gamma\frac1{v^2+(t-\gamma)^2}
          \ll_A \frac{e^{-Lv}}{L^2}v^{-2}\log(2+|t|),
```
by RH and the standard unit interval zero count. The trivial zeros cost $`O(e^{-L})`$. This is the same inversion as (8) of [`incidence-character-even-shift.md`](incidence-character-even-shift.md) with the trivial terms retained. Before integration the polynomial without division by $`\log n`$ equals $`\ell_A+\ell_A'/L`$ up to the same exponentially small type of error. Both derivatives here are at most $`L_0^{C}`$ in modulus. For example the completed product gives $`|\ell_A'|\ll_A 1+v^{-2}\log(2+|t|)`$, and one may integrate back from real shift 1 where $`\ell_A`$ is bounded.

Twice (6) at $`L_0`$ minus (6) at $`L_0/2`$ cancels the derivative term, producing precisely the taper $`g`$. The primes in $`S`$ cost $`O(1)`$; the higher powers contribute $`O(\log(2L_0))`$ to the first sum and $`O(L_0^C)`$ to the second by absolute estimates. The polynomial bound for $`L_A`$ proves (4). To see (5), compare this tapered log to the log of the product with $`x_p`$ inserted in every prime power. The first powers agree and a difference at power $`j\ge2`$ is possible only when $`p^j>\sqrt Y`$. It is bounded in total by
```math
\sum_{j\ge2,\ p^j>\sqrt Y}
                  \frac{4}{j}p^{-j(1/2+\theta)}
        \ll e^{-\theta L_0/4}\log(2/\theta).
```
The omitted fixed factors satisfy the same comparison. Exponentiation proves (5).

## 3. A joint upper bound near the central line

We need an estimate **with the growing weight**. Write $`L_d=L(A_d,\cdot)`$, and take $`s_i=u_i+it_i`$ with $`0\le u_i\le1/T`$, $`|t_i|\le Y^2`$. We claim
```math
\begin{split}
   \mathbb E_X[F_Y |L_d(1+s_1)L_d(1+s_2)|]
     &\ll L_0^C T^{1/2}(1+|t_1|+|t_2|)^C
       \frac{(|t_1|+1/T)^{1/4}(|t_2|+1/T)^{1/4}}
       {(|t_1-t_2|+1/T)^{1/2}(|t_1+t_2|+1/T)^{1/2}} .             \tag{7}
 \end{split}
```
For the unweighted version there is no $`L_0^C`$ factor. In particular the unweighted estimate used for (3) follows at $`t_i=u_i=0`$, also with the sharp interval since the proof uses only an upper bound for the number of terms in that interval.

For details start with (10)–(11) of the mixed note. Use the same three-valued model $`\nu^\circ`$ with masses $`1/p,(1-1/p)/2,(1-1/p)/2`$ and then tilt by $`F_Y`$. At each tested prime the new normalizing factor is $`1-x_p/p^2`$ and its sign mean is $`x_p(1-p^{-2})/(1-x_p/p^2)=x_p+O(p^{-2})`$. The total mass is bounded above by one. The transfer upper bound (10) there applies with $`F_Y`$ multiplied into each nonnegative polynomial, since the log support cost is $`O(Y)=o(T)`$ and the log coefficient norm is $`O(Y)`$ as well. Indeed $`\mathbf1_{\xi=1}=(\xi+\xi^2)/2`$.

At log cutoff $`L\le aT`$ for small fixed $`a`$, take $`v=1/L`$, which exceeds both $`u_i`$. In (11) of the mixed note combine the two real prime powers and center using this changed model. Relative to the old model, the gain in the deterministic term from the first powers at $`t=t_i`$ is bounded above by
```math
\Re\sum_{p\le Y,\ p\notin S}
          \frac{a_p x_p}{p^{1+v+it}}(1-\log p/L)+O(1)
                    \ll \log(2L_0)+\log(2+|t|)
```
whenever $`L\ge T^\kappa`$ for any fixed $`\kappa>0`$, by (4). From the squares the change costs $`O(1)`$, since the changed probability of zero is $`O(1/p)`$. The variance contribution at the first powers does not increase by more than $`O(1)`$ in total, since the new variance is at most one and the old variance is $`1-1/p`$. The centered coefficient sums and all cubic bounds of the mixed note remain valid.

Here the two functions belong to the same curve, so the cross term now has a pole. At each single argument $`t`$, the contribution before the test to the log model mean in §3 of the mixed note is bounded by
```math
\tfrac14\log(1+|t|/v)+O(\log(2+|t|)).
```
Near zero this is the calculation there with the simple zeta pole. Away from zero use the symmetric-square upper bound there and the classical reciprocal zeta bound for the term with coefficient $`-1/4`$. For the cross term use $`Z=\zeta^S`$ and $`B=B_A^S`$, the incomplete unitary symmetric square. The contribution up to $`O(1)`$ is
```math
\tfrac12\sum_{\pm}
              \log |Z(1+2v+i(t_1\pm t_2)) B(1+2v+i(t_1\pm t_2))|.
```
Thus the model upper bound is the right side of (7) with $`T`$ replaced there by $`1/v`$. Indeed each of the two single arguments gives the factor $`(1+|t_i|/v)^{1/4}`$.

This bound only grows on replacing $`1/v`$ by $`T`$, since each single-argument factor and each reciprocal factor $`(|t_1\pm t_2|+v)^{-1/2}`$ does so. For the passage to the family choose a fixed $`\beta`$ with $`\alpha<\beta<1`$. Use the block argument of §3 of the mixed note, starting at $`\alpha_1=T^{-\beta}`$ and doubling up to $`\alpha_J\asymp a`$ with $`L_j=\alpha_j T`$. The preceding calculation applies at every cutoff since $`L_1=T^{1-\beta}`$. The first-block squared coefficient sum is $`O(\log T)`$ and its threshold is $`T^{3\beta/4}`$. Every other block has bounded squared sum. The Taylor polynomial budget and the nonnegative witness powers are unchanged, with room for the extra $`O(Y)`$ cost from the weight. For an $`i`$-th bad block with $`i\ge2`$, use the earlier cutoff and pay $`e^{O(1/\alpha_i)}`$ in (11) there. This is absorbed by the bound
$`\exp(-c\alpha_i^{-1}\log(1/\alpha_i))`$
for the witness cost, summing over all witnesses as there. Even the largest multiplier on the absolute error in the polynomial transfer is $`\exp(O(T^\beta+Y+\log T))`$, negligible against $`X^{-1/2}`$.

At the first bad block the unweighted bound using the moment of order $`2\lfloor c' T^\beta\rfloor`$ is $`O(e^{-c T^\beta\log T})`$, since the moment ratio is $`O(T^{-\beta/2}\log T)`$. Use (8) of the mixed note with Hölder and the trivial supremum $`F_Y\le e^{O(Y)}`$ to discard this event. These estimates prove (7). The same proof with no tilt uses no growing factor $`L_0^C`$.

## 4. The shortening error for central values

Put $`Q=\sqrt{19040}/(2\pi)`$, $`H=C_1 Y,\ U=Xe^{-H}`$, with $`C_1`$ a sufficiently large fixed constant to be specified by the estimates of §5. For $`R>0`$ let
```math
A_R(d)=2\sum_{n\ge1} \lambda_A(n)\chi_d(n)n^{-1/2}e^{-n/R}.
```
The even functional equation gives $`L_d(1)=A_{Qd}(d)`$. We will use
```math
\mathbb E_X[F_Y |L_d(1)-A_U(d)|^2]
                                   \ll L_0^C \sqrt{TH}.           \tag{8}
```
Indeed take the difference of the Mellin integrals at $`z=1/T+it`$. Apart from the gamma factor the kernel has modulus at most
```math
2|(Qd)^z-U^z|/|z|\ll \min(H,1/|t|).
```
The full integral is absolutely convergent. Square, take absolute values and use (7). When some $`|t_i|>Y^2`$, use Hölder and the crude unweighted moment bound (8) of the mixed note, together with $`F_Y\le e^{O(Y)}`$. The gamma decay $`e^{-cY^2}`$ suffices there.

On the remaining domain absorb polynomial growth in the gamma decay. The estimate is now $`O(L_0^C\sqrt T)`$ times
```math
\int_{\mathbb R^2}
        \prod_{j=1}^2\left[
             \min(H,1/|t_j|)(|t_j|+1/T)^{1/4}\right]
               |t_1^2-t_2^2|^{-1/2}\,dt_1dt_2 .
```
This is $`O(\sqrt H)`$. Put $`t_j=x_j/H`$ and use $`H/T\le1`$, so the remaining integral is bounded by a constant times that of
$`(1+|x_1|)^{-3/4}(1+|x_2|)^{-3/4}|x_1^2-x_2^2|^{-1/2}`$.
On $`0\le x_2\le x_1/2`$ the last factor is $`O(1/x_1)`$; the inner integral of the other $`x_2`$ factor is $`O(\min(x_1,(1+x_1)^{1/4}))`$. For $`x_1/2\le x_2\le x_1`$ the product before the last factor is $`O((1+x_1)^{-3/2})`$, and the last factor integrates to a bounded constant in $`x_2`$. Symmetry finishes the bound. This proves (8).

At the center (7) gives $`\mathbb E_X[F_Y L_d(1)^2]\ll L_0^C T`$. Cauchy–Schwarz and (8) therefore yield
```math
\mathbb E_X[F_Y L_d(1)^2]
         =\mathbb E_X[F_Y A_U(d)^2]
                           +O\left(L_0^C T(H/T)^{1/4}\right).      \tag{9}
```
This is smaller than $`T\theta^6`$ for large $`X`$ because $`\alpha<1`$.

## 5. Uniformity in the Poisson calculation

Apply §§5–6 of the mixed note with the following changes. Both forms are $`A`$, the discriminant is positive, and $`W(x)`$ there is replaced by $`e^{-x}`$. The overall factor 4 in the product of the two sums is unchanged. The modulus $`R`$ of its (15) is now $`8`$ times the product of the odd primes in $`S`$ or through $`Y`$. We use the letter $`R`$ henceforth for this modulus. Thus $`R\le e^{CY}`$ by Chebyshev. All local restrictions and $`F_Y`$ are still invariant under multiplication by unit squares. In particular the expansion following (17) there involves only quadratic characters, even though their conductors now grow.

For precision we give the bounds on all constants that depended on the formerly fixed test. All estimates in this section concern sums **before** dividing by the family size. In Möbius inversion take the square-divisor variable $`a\le Y_0=e^{C_0Y}`$. The omitted $`a`$'s cost
```math
\ll X T^C e^{CY}Y_0^{-1/2}.
```
Indeed use the proof in §5 there with $`\epsilon=1/2`$, $`\|F_Y\|_\infty\le e^{CY}`$, and the crude bound (8) there. The Mellin kernel $`\Gamma(1+z)/z`$ at $`\Re z=1/T`$ costs at most a fixed power of $`T`$. The same bound suffices for extending the zero-frequency $`a`$-sum. At the primes dividing $`R`$ its absolute-sum bound gains at most
```math
\prod_{p\mid R}(1-p^{-1/2})^{-4}\le e^{CY}.
```
All other local bounds are unchanged. In particular, after extension, the zero frequency is the exact squarefree product average with test $`F_Y`$, including the signs zero at primes dividing $`d`$.

For the nonzero frequencies in (15) there, (18)–(22) there apply with a factor $`e^{CY}`$ allowed in place of constants depending on the modulus and test. To check this, the residue sum is bounded by $`R\|F_Y\|_\infty`$, and there are at most $`R`$ characters in its expansion. In the analogue of (19) there, removing all factors at $`p\mid R`$ costs at most $`e^{CY}`$ by the divisor bound. The primitive discriminants of the dual twists at $`|k|=b^2 k_0`$ with $`k_0`$ squarefree have size $`O(R k_0)`$. For each fixed $`b`$ their multiplicity is at most $`2^{1+\omega(R)}`$, by the ramified primes away from $`2R`$ and the two signs. Thus the crude uniform bound (8) there, allowing all fundamental discriminants up to $`O(R Z_0/b^2)`$ for $`|k|\le Z_0`$, costs at most $`e^{CY}`$ more in its (20), including the logarithms of $`R`$. The fixed-prime divisor sums at the end of its (22) cost at most $`\prod_{p\mid R}(1-p^{-1})^{-4}`$. The Fourier argument of $`\widehat\Phi`$ already incorporates $`R`$ in the scale $`a^2 R M_1M_2/X`$ for dyadic lengths $`M_1,M_2`$. Its linear contribution cancels the $`1/R`$ outside Poisson summation, and its logarithm is absorbed by the same $`T^C`$ and smooth dyadic weights. The estimates of the two Mellin integrals require only fixed orders of differentiation, with no modulus dependence in the smooth functions. We obtain total cost
```math
\ll e^{CY}T^C Y_0^2 U .
```
The constants $`C`$ multiplying $`Y`$ in these exponentials can be chosen independently of $`C_0,C_1`$. Indeed $`\log Y_0`$ and $`\log R`$ are both $`o(T)`$ for any fixed choices, $`U^{1/T}\le\exp(1)`$, and the explicit powers of $`Y_0`$ have been retained. Take $`C_0`$ first and then $`C_1`$ sufficiently large. Both error bounds are $`O(X e^{-Y})`$. This argument controls the growth of the modulus without a prime-counting theorem in varying progressions.

## 6. Evaluating the zero frequency uniformly

Let $`Z=\zeta^S`$, $`B=B_A^S`$, and $`c_Z=\operatorname{Res}_{z=1} Z(z)=\prod_{p\in S}(1-p^{-1})`$. Write
```math
\begin{split}
     \ell_p(z,e)&=(1-e a_p p^{-1-z}+e^2 p^{-1-2z})^{-1},\\
     D_{p,Y}(z_1,z_2)&=\nu_p(f_p(\xi)\ell_p(z_1,\xi)\ell_p(z_2,\xi)),\\
     P(z_1,z_2)&=B(1+2z_1)B(1+2z_2)B(1+z_1+z_2)Z(1+z_1+z_2).
 \end{split}
```
Use $`x_p=0`$, hence $`f_p=1`$, above $`Y`$. Define
```math
D_Y^*(z_1,z_2)=
      L_{A,S}(1+z_1)L_{A,S}(1+z_2)
        \frac{P(z_1,z_2)}{Z(1+z_1+z_2)}
                  \prod_{p\notin S}\frac{D_{p,Y}(z_1,z_2)}{P_p(z_1,z_2)} .
                                                                    \tag{10}
```
Here $`P_p`$ is the local product and $`L_{A,S}`$ includes only $`S`$. At an untested prime the quotient is $`1+O(p^{-2})`$ on $`\Re z_i\ge0`$ by the calculation for (5) of the mixed note. The extra factor $`Z`$ in $`P`$ appears because the two forms coincide.

After division by $`c_S X`$, the extended zero frequency is exactly
```math
\frac4{(2\pi i)^2}\int_{(1/T)}\!\!\int_{(1/T)}
               \Gamma(1+z_1)\Gamma(1+z_2)
              \frac{U^{z_1+z_2}}{z_1 z_2}
              Z(1+z_1+z_2)D_Y^*(z_1,z_2)\,dz_1dz_2.               \tag{11}
```
This follows as in (16) there, now using the Mellin transform of the exponential. At $`\Re z_i=1/T`$ the model sums are absolutely convergent for each $`X`$.

We verify uniform bounds for replacing $`D_Y^*`$ by its value at zero. In the region $`\Re z_i\ge0,\ \Re z_i\le1/4,\ |\Im z_i|\le Y^2`$,
```math
\begin{split}
      |D_Y^*(z_1,z_2)|&\ll L_0^C (1+|\Im z_1|+|\Im z_2|)^C,\\
      D_Y^*(z_1,z_2)&=D_Y^*(0,0)+O(L_0^C T^{-1/2})
                                     \quad (|z_i|\le 2T^{-1/2}).
 \end{split}                                                       \tag{12}
```
In fact at tested large primes the log of the local factor in (10) is
```math
a_p x_p(p^{-1-z_1}+p^{-1-z_2})+O(1/p)
```
with derivative of the error $`O(\log p/p)`$. The first terms sum by (4), the errors by the prime harmonic sum, and the derivative errors by Chebyshev. The untested product has uniformly bounded derivatives near zero by absolutely summable bounds. The finitely many small factors are bounded on the whole region and have bounded derivatives near zero. The symmetric-square products have polynomial growth. These observations prove (12), differentiating only near zero. Outside the indicated imaginary range one may replace $`L_0^C`$ in the first bound by $`e^{CY}`$ by absolute summation, which suffices against gamma decay.

In (11), $`Z(1+z)=c_Z/z+`$ a holomorphic remainder of polynomial growth on the lines in use. Its remainder costs $`O(L_0^C(\log T)^2)`$. In the pole term the region $`\max |\Im z_i|>T^{-1/2}`$ costs $`O(L_0^C\sqrt T\log T)`$. To see the latter, rescale $`z_i=(1+i y_i)/T`$ and absorb the polynomial growth in the gammas. The resulting bound apart from $`O(T L_0^C)`$ is the integral of
```math
\frac1{(1+|y_1|)(1+|y_2|)(1+|y_1+y_2|)}
```
where $`\max|y_i|>\sqrt T`$. Integrating first in $`y_2`$ gives $`O(\log(2+|y_1|)/(1+|y_1|)^2)`$ for the marginal, by splitting near 0 and $`-y_1`$ and their complement. Use also the symmetric bound. The integral on the full plane is bounded. In both estimates the region where an imaginary part of $`z_i`$ exceeds $`Y^2`$ is negligible by exponential decay. These bounds and (12) permit replacing $`D_Y^*`$ by $`D_Y^*(0,0)`$ in the pole term with error $`O(L_0^C\sqrt T\log T)`$.

The integral remaining after removing $`4c_Z D_Y^*(0,0)`$ is
```math
\int_1^\infty e^{-2r/U}\frac{dr}{r}
                                                  =\log U+O(1).
```
Indeed use the integral for $`1/(z_1+z_2)`$ over $`r\ge1`$ and invert each gamma factor. Combining with §§4–5 and the family size gives
```math
\mathbb E_X[F_Y L_d(1)^2]=4c_Z T D_Y^*(0,0)
                              +O\left(L_0^C T(H/T)^{1/4}\right).   \tag{13}
```
Here (12) also bounds the cost of changing $`\log U`$ to $`T`$.

## 7. Cancellation of the mean factors

Let $`D_p^0=\nu_p(\ell_p(0,\xi)^2)`$, and put
```math
U_p(x)=1-x+x\ell_p(0,1)^2/D_p^0,\qquad
      P_p^0(x)=1-a_p x/p+x^2/p .
```
Then $`D_{p,Y}(0,0)=D_p^0 U_p(x_p)`$. Define $`Q_p(x)`$ to be the local product of $`Z`$ and three copies of $`B`$ with argument $`p^{-1}x^2`$ in their unitary Euler factors. Thus $`Q_p(1)=P_p(0,0)`$. We have, uniformly in $`0\le x\le1`$,
```math
R_p(x)=U_p(x)P_p^0(x)^2 Q_p(x)=1+O(p^{-3/2}),\qquad
                        R_p(1)=Q_p(1)/D_p^0 .                     \tag{14}
```
In detail
$`\ell_p(0,1)^2/D_p^0=1+2\lambda(p)/\sqrt p+O(p^{-3/2})`$.
Before multiplication by $`Q_p`$ the coefficient of $`x^2/p`$ is $`2-3\lambda(p)^2`$, exactly opposite to its parameter sum $`1+3(\lambda(p)^2-1)`$. The same expansion after differentiation gives $`R_p'(x)=O(p^{-3/2})`$, by Hasse and the local denominators bounded away from zero for large $`p`$. At the finitely many other primes the positive factors are smooth. As $`1-x_p\ll\theta\log p`$ for large $`Y`$, this proves
```math
\prod_{p\notin S} R_p(x_p)
                   =\left(\prod_{p\notin S}\frac{Q_p(1)}{D_p^0}\right)
                                                           (1+O(\theta)).
```
Also
```math
\prod_{p\notin S} Q_p(x_p)=
       Z(1+2\theta) B(1+2\theta)^3(1+O(e^{-c\sqrt{L_0}})).
```
The taper can change terms only above $`\sqrt Y`$, where absolute summation of $`p^{-1-2\theta}`$ suffices. Apply these two formulas and (5) to (10) at zero. They give
```math
\begin{split}
     D_Y^*(0,0)
       &= L_{A,S}(1)^2 B(1)^3
           \frac{L_A^S(1+\theta)^2}
                     {Z(1+2\theta)B(1+2\theta)^3}
                                                     (1+O(\theta))\\
       &=\frac{2C_A^2}{c_Z}\theta^5(1+O(\theta)).
 \end{split}
```
This proves (2) by (13). The factor 8 includes the factor 4 from the two even functional equations and the factor 2 from the argument $`1+2\theta`$ of the simple pole.

## 8. The original rational lattice in every counted field

There is an exact lattice comparison for this count. Write $`K_d=\mathbb Q(\sqrt d)`$, $`R_A=\operatorname{Reg}(A/\mathbb Q)`$ and $`s_A=\#\operatorname{Sha}(A/\mathbb Q)`$, assuming base finiteness. For every counted $`d>1`$,
```math
\begin{split}
      A(K_d)&=A(\mathbb Q),\qquad
                      \operatorname{Reg}(A/K_d)=4R_A,\\
      \#\operatorname{Sha}(A/K_d)
              &=4^{\omega(d)-3}\,s_A\#\operatorname{Sha}(A_d/\mathbb Q).
 \end{split}                                                       \tag{15}
```
Indeed let $`\sigma`$ be the nonidentity automorphism of $`K_d`$. For any $`P\in A(K_d)`$, $`P-\sigma P`$ corresponds to a rational point of $`A_d`$, hence is killed by two by the rank-zero selection and the torsion calculation in §1. Thus $`2P`$ is rational. At a prime $`p\mid d`$ the curve $`A`$ has good reduction and $`p`$ is odd. All halves of a rational point are defined over an unramified extension locally, by finite étaleness of multiplication by two on the good model. Since $`K_d`$ is ramified there, inertia acts through the full quadratic group, so $`P`$ is rational. This proves the first equality without any comparison of regulators. In the field-degree normalization of full logarithmic $`x`$-heights the pairing on this same group doubles, giving the second equality in rank two.

For the last equality in (15) use the finite quadratic isogeny comparison in §5 of [`incidence-character-overlap.md`](incidence-character-overlap.md). The local norm codimensions sum to $`2\omega(d)`$, since all old bad places and the real place split, and at a ramified odd good prime the norm reduces to doubling with rational two-torsion of order four. The other places have good unramified reduction. Thus
```math
\frac{4R_A\#\operatorname{Sha}(A/K_d)}{16}
           =4^{\omega(d)}
                 \frac{R_A s_A}{16}
                 \frac{\#\operatorname{Sha}(A_d/\mathbb Q)}{16}.
```
Finiteness over $`K_d`$ follows by the sum isogeny from rational finiteness. This proves (15), including the factor from the torsion denominator of the rank-zero partner.

Define $`J_X`$ by the same summation and the same floor weight as $`I_X`$, replacing $`16^{\omega(d)}\#\operatorname{Sha}(A_d/\mathbb Q)^2`$ by $`\#\operatorname{Sha}(A/K_d)^2`$. Then $`16^3 J_X=s_A^2 I_X`$ exactly. Let $`N(T)`$ count all rational points on $`A`$ of full canonical $`x`$-height at most $`T`$. The rank-two lattice estimate gives
```math
N(T)=4\pi T/\sqrt{R_A}+O_A(\sqrt T).
```
For $`\mathcal S_X=8c_S X^2 V_X T\theta^5`$, equations (3) and (15) give
```math
\boxed{\displaystyle
     \frac{I_X^2 N(T)^4}{16^3 J_X\mathcal S_X(4\pi T)^4}
        =\left(\frac{C_A}{\Omega R_A s_A}\right)^2
                                      (1+O_{\alpha,\Phi}(\theta)).} \tag{16}
```
The old component product is 16 and the rational torsion order is four, so a limit of one on the left is equivalent to the strong leading formula on this rational rank-two curve. This is a comparison of integer counts and an explicit scale, using fields in which there are no additional points. The isogeny identity explains why a direct substitution of the field orders still retains the common factor $`s_A`$. The independent arithmetic evaluation of (16) remains open.

The companion [`incidence-character-square-mean-check.py`](../checks/incidence-character-square-mean-check.py) checks the torsion reductions, local factors and the cancellation at the limit, the taper identity, the common weight in the two counts and the powers of two in (15)–(16).
