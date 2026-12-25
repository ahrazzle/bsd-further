# A dyadic difference of arithmetic torsor masses

Let $`E/\mathbb Q`$ have rational and analytic ranks both two. Use a global minimal equation, the full logarithmic canonical abscissa height $`H`$, regulator $`R_E`$, torsion order $`d_E`$, full real period $`\Omega_E`$, component product $`c`$, and $`C_E=L''(E,1)/2`$. Write $`\mathcal X`$ for the Tate–Shafarevich group and set $`1/|\mathcal X|=0`$ if it is infinite.

We express the whole leading-term quotient by a difference of two nonnegative finite sums. The summands use rational points, congruences of those points and counts of torsors. They require no Frobenius trace weights, auxiliary good primes or knowledge of the order of $`\mathcal X`$.

## 1. The arithmetic test

At each finite prime $`p`$, let $`E_j(\mathbb Q_p)`$ denote the depth $`j\ge1`$ formal subgroup. For $`d\ge1`$ write $`P\equiv Q\bmod d`$ when $`P-Q\in E_j(\mathbb Q_p)`$ at every $`p^j\Vert d`$, including equality $`P=Q`$. For $`P\ne Q`$ this says that $`d`$ divides the square root of the reduced denominator of $`x(P-Q)`$.

For integers $`M,d\ge1`$ let $`\mathcal W_{M,d}`$ be the subgroup of $`H^1(\mathbb Q,E)[M]`$ defined by the following conditions.

* Its torsors are locally soluble at every place away from $`d`$, including the real place.
* At $`p^j\Vert d`$ the local class annihilates $`E_j(\mathbb Q_p)`$ under the local Tate pairing between $`H^1(\mathbb Q_p,E)`$ and $`E(\mathbb Q_p)`$.

This is finite, since the locally soluble subgroup $`\mathcal X[M]`$ is finite and each allowed local quotient is finite. There is no restriction to good primes. In particular $`\mathcal W_{M,1}=\mathcal X[M]`$.

Take a nonnegative smooth $`\psi`$ supported in $`(-1,1)`$ with $`\psi(x)=x^2/2`$ near zero. For $`T\to\infty`$ put
```math
t=e^{3T},\qquad h=t(\log t)^2,\qquad
     F=\lceil e^{2T}\rceil!,\qquad M=F^{\,1+\lceil10T\rceil}.
```
For $`a=1,2`$ form
```math
\mathcal U_T(a)=
    \frac{T^2}{(2\pi t)^2}
    \sum_{\substack{P,Q\in E(\mathbb Q)\\ H(P),H(Q)\le h}}
     e^{-(H(P)+H(Q))/(2t)}
    \sum_{\substack{d\ge1\\P\equiv Q\bmod d}}
        \frac{d}{|\mathcal W_{M,d}|}\,
                      \psi\!\left(\frac{\log(d/a)}{T}\right).
```
Only $`d\le2e^T`$ enter. Then
```math
\boxed{\displaystyle
       \lim_{T\to\infty}\left(\frac{\mathcal U_T(2)}2-
                               \mathcal U_T(1)\right)
                 =\frac{C_E d_E^2}{4c R_E|\mathcal X|}.}            \tag{1}
```
Consequently the joint assertion of finiteness and the leading-term formula is equivalent to the value $`\Omega_E/4`$ for this arithmetic limit. In particular the test is available for $`y^2=x(x-10)(x-17)`$, where $`d_E=4,\ c=16`$, using the rank and analytic inputs in [`cassels-full-analytic.md`](cassels-full-analytic.md).

Our proof evaluates (1) in terms of the $`L`$-function. It does not give an independent evaluation by the real period. The cancellation at positive scale and the role of the unknown arithmetic index are made explicit below.

## 2. The local and global quotients

Put
```math
A_d=\prod_{p^j\Vert d} E(\mathbb Q_p)/E_j(\mathbb Q_p),
          \qquad N_d=|A_d|,\qquad
       I_d=|\operatorname{im}(E(\mathbb Q)\to A_d)|.
```
Thus $`I_d`$ is the index of the simultaneous rational reduction kernel. With $`V_p=\int_{E(\mathbb Q_p)}|\omega|_p`$, the formal parameter calculation gives
```math
N_{p^j}=p^j V_p,\qquad V_p=c_p(E)/L_p(E,1).                  \tag{2}
```
The use of the full group at a bad prime includes its component order. By Hasse and the finiteness of the bad set, $`N_d\ll_{E,\epsilon}d^{1+\epsilon}`$ for every $`\epsilon>0`$, since $`V_p=1+O(p^{-1/2})`$ at every good prime. In particular $`N_d\le\lceil e^{2T}\rceil`$ for $`d\le2e^T`$ and all large $`T`$. The integer $`F`$ then annihilates all these $`A_d`$.

For any $`M`$ annihilating $`A_d`$ let $`J_{M,d}`$ be the order of the image of $`\operatorname{Sel}_M(E)`$ in $`A_d`$ under localization and the local Kummer maps. Write $`x_M=|\mathcal X[M]|`$. We have
```math
\boxed{\displaystyle
              |\mathcal W_{M,d}|=x_M\,\frac{N_d}{J_{M,d}}.}          \tag{3}
```
To see this, start with the Kummer local conditions on $`E[M]`$ at all places. They are self-annihilating by the principal polarization and local Tate duality. At $`p^j\Vert d`$ relax the condition to the preimage in $`H^1(\mathbb Q_p,E[M])`$ of the annihilator of $`E_j(\mathbb Q_p)`$ in $`H^1(\mathbb Q_p,E)[M]`$. The local quotient by the original condition is the full dual of $`E(\mathbb Q_p)/E_j(\mathbb Q_p)`$, since $`M`$ kills this finite group. The finite-module Poitou–Tate comparison sequence for the two Selmer structures gives exactness of
```math
0\longrightarrow\operatorname{Sel}_M(E)
  \longrightarrow\operatorname{Sel}^{\rm rel}_{M,d}
  \longrightarrow A_d^\vee
  \longrightarrow\operatorname{Sel}_M(E)^\vee .
```
Here the final map is dual to the indicated localization, and $`{}^\vee`$ denotes the finite character dual. This comparison uses no change at infinity or outside the finite set of primes dividing $`d`$. The two global groups modulo $`E(\mathbb Q)/M E(\mathbb Q)`$ are $`\mathcal X[M]`$ and $`\mathcal W_{M,d}`$ by the Kummer sequence. Taking sizes proves (3).

### Removing the visible part without a finiteness assumption

In general $`J_{M,d}`$ may exceed $`I_d`$. For the choice of $`M`$ in §1, however, either
```math
J_{M,d}=I_d\quad\text{for all }d\le2e^T,
        \qquad\text{or}\qquad x_M\ge 2^{\lceil10T\rceil}.            \tag{4}
```
Indeed multiplication by $`M/F`$ on $`E[M]`$ induces a map of Selmer groups to level $`F`$, acting on rational point quotients by ordinary reduction and on $`\mathcal X[M]`$ by multiplication by $`M/F`$. The same reduction acts on local point quotients. Thus if $`(M/F)\mathcal X[M]=0`$, every image at level $`F`$ is a rational Kummer class, so the two images agree on every $`A_d`$. Otherwise some element of $`\mathcal X[M]`$ has order with an $`\ell`$-primary factor larger than $`\ell^{v_\ell(M/F)}`$ for a prime $`\ell\mid F`$, proving the second alternative.

It follows uniformly for all the tested $`d`$ that
```math
\frac{1}{I_d|\mathcal W_{M,d}|}
             =\frac{1}{x_M N_d}+O\big(2^{-\lceil10T\rceil}\big).      \tag{5}
```
In the first case this is exact by (3). In the other case both nonnegative terms are at most $`1/x_M`$ because $`\mathcal X[M]\subseteq\mathcal W_{M,d}`$. Thus even summing the error with weights $`T^2 d`$ costs only $`O(T^2 e^{2T}2^{-10T})`$. This simultaneous argument avoids changing the order of a limit over torsion levels and a growing family of moduli.

## 3. Rational Gaussian summation

For $`d\le2e^T`$ we have uniformly
```math
\frac{1}{(2\pi t)^2}
    \sum_{\substack{H(P),H(Q)\le h\\P\equiv Q\bmod d}}
       e^{-(H(P)+H(Q))/(2t)}
       =\frac{d_E^2}{R_E I_d}+O_{E,N}(t^{-N})
                                   \qquad(N>0).                    \tag{6}
```
In fact every one of the $`I_d`$ cosets of the reduction kernel has the same main Gaussian mass $`2\pi t d_E/(I_d\sqrt{R_E})`$. The kernel contains $`I_d E(\mathbb Q)`$, so each coset is a union of classes modulo $`I_d E(\mathbb Q)`$. By Poisson summation on the free lattice each of those classes has relative error $`O_E(e^{-c_E t/I_d^2})`$ for some $`c_E>0`$ once $`t/I_d^2\ge1`$. This follows by bounding the nonzero dual terms by their Gaussian absolute values. The torsion choices are equal in the classes and hence in each coset. Here $`I_d\le N_d\ll_E d^{5/4}`$, so $`t/I_d^2\gg_E e^{T/2}`$. Sum the squares of the coset masses, then discard the Gaussian tail beyond $`h`$, of relative size $`O_{E,N}(t^{-N})`$. This proves (6). In particular arbitrary large dependence between reductions at distinct primes is allowed.

Combining (5) and (6) gives, simultaneously for $`a=1,2`$,
```math
\mathcal U_T(a)=
       \frac{d_E^2}{R_E x_M}\,T^2
              \sum_{d\ge1}\frac{d}{N_d}
                         \psi\!\left(\frac{\log(d/a)}T\right)+o(1). \tag{7}
```
The errors are absolute, using $`\sum_{d\le2e^T}d=O(e^{2T})`$. In particular taking the difference in (1) does not require relative estimates for two nearly cancelling quantities.

## 4. The dyadic cancellation

Put $`\beta_p=1/V_p-1`$. By (2) the Dirichlet series of the remaining coefficients is
```math
\sum_{d\ge1}\frac{d}{N_d}d^{-s}=\zeta(s)\mathcal F(s),\qquad
                 \mathcal F(s)=\prod_p(1+\beta_p p^{-s})
                                     \qquad(\Re s>1).               \tag{8}
```
Indeed $`d/N_d=\prod_{p\mid d}(1+\beta_p)`$ with no further dependence on exponents.

We need three analytic facts. The function $`\mathcal F`$ continues holomorphically to $`\Re s>0`$, has polynomial growth in $`1+|s|+1/\Re s`$ for $`0<\Re s\le 2`$, and is holomorphic in a neighborhood of zero with
```math
\mathcal F(s)=\frac{C_E}{c}s^2+O_E(|s|^3).
                                                                      \tag{9}
```
To verify these facts, use the function $`G`$, the set $`S`$ and the constants in §§1–2 of [`incidence-character-pencil-divisor-law.md`](incidence-character-pencil-divisor-law.md). For $`p\notin S`$, writing $`n_p=\#E(\mathbb F_p)`$,
```math
\beta_p=\frac{a_p-1}{n_p}
             =\gamma_p(1-1/n_p),\qquad
          \frac{1+\beta_p}{1+\gamma_p}=a_{p,0}.
```
Thus
```math
\mathcal F(s)= G(s)\prod_{p\in S}(1+\beta_p p^{-s})
        \prod_{p\notin S}
           \frac{1+\beta_p p^{-s}}{1+\gamma_p p^{-s}} .
```
The last product converges normally in a strip slightly to the left of zero and is bounded on $`\Re s\ge0`$, since $`|\beta_p-\gamma_p|\ll_E p^{-3/2}`$ and $`|\gamma_p|<1/4`$ outside $`S`$. The finite product at zero is $`\prod_{p\in S} L_p(E,1)/c_p(E)`$. Now (7) of that note gives (9), including the cancellation of the real-period factor in passing from $`K_0`$ to the finite product. The analytic inputs there are modularity, the classical Rankin–Selberg pole and convergent Euler corrections.

In the dyadic difference of (7) the Mellin multiplier becomes
```math
B(s)=(2^{s-1}-1)\zeta(s)\mathcal F(s).
```
The factor $`2^{s-1}-1`$ removes the simple pole at one. By $`\zeta(0)=-1/2`$,
```math
B(s)=\frac{C_E}{4c}s^2+O_E(|s|^3).
```
In particular both minus signs are essential. For $`\varphi(x)=e^x\psi(x)`$, use $`\widehat\varphi(v)=\int\varphi(x)e^{-ivx}\,dx`$. Fourier inversion on the logarithmic variable gives
```math
\begin{aligned}
     T^2\sum_{d\ge1}\frac{d}{N_d}
       \left(\tfrac12\psi\!\left(\frac{\log(d/2)}T\right)
                            -\psi\!\left(\frac{\log d}T\right)\right)
       =\int_{\mathbb R} T^2 B\big((1-iv)/T\big)
                                       \widehat\varphi(v)\frac{dv}{2\pi}.
 \end{aligned}                                                       \tag{10}
```
First perform the inversion with real part of the Dirichlet variable two, using $`e^{2Tx}\psi(x)`$, so the series converges absolutely. Move the line to $`1/T`$ for each fixed $`T`$, since the only possible pole has been removed. The growth bound for $`\mathcal F`$, a polynomial bound for $`(2^{s-1}-1)\zeta(s)`$ in the strip (also immediate by Euler–Maclaurin), and rapid decay of the test transforms on each vertical strip justify the shift. No conditionally convergent Euler product at zero is used.

For $`|v|\le\epsilon T`$ use the Taylor expansion of $`B`$ to arbitrary fixed degree at zero. For $`|v|>\epsilon T`$ the polynomial bound and rapid decay give $`O_{E,\psi,N}(T^{-N})`$ for all $`N`$, choosing $`\epsilon>0`$ fixed and sufficiently small. The integral of $`(1-iv)^j`$ against $`\widehat\varphi(v)\,dv/(2\pi)`$ equals $`(-1)^j\psi^{(j)}(0)`$, zero except for $`j=2`$ when it is one. Hence (10) equals $`C_E/(4c)+O_{E,\psi,N}(T^{-N})`$. Equations (7) and (10) give
```math
\frac{\mathcal U_T(2)}2-\mathcal U_T(1)=
       \frac{C_E d_E^2}{4c R_E x_M}+O_{E,\psi,N}(T^{-N}) .
```
As $`T`$ increases the levels $`M`$ increase by divisibility and eventually contain every fixed positive integer as a divisor. The groups $`\mathcal X[M]`$ exhaust the torsion group $`\mathcal X`$. This proves (1) in both the finite and infinite cases.

## 5. The remaining arithmetic input

The rational point congruence and the allowed local failures of solubility on torsors use dual local conditions. Their combined finite sizes cancel the reduction index in (5). This cancellation explains both the utility and the limitation of the formula. Evaluating each modulus separately by duality returns the scalar Dirichlet series (8). It supplies no comparison with the real period.

A sufficient independent estimate is
```math
\mathcal U_T(2)=2\mathcal U_T(1)+\Omega_E/2+o(1).
```
The estimate must control the absolute discrepancy after the leading mass cancels. A relative asymptotic for either positive sum may lose that entire discrepancy. Proving the displayed estimate directly from the arithmetic family would also force finiteness by (1). It is not established here.

The companion check verifies (2) and the coefficient expansion in (8) on small composite moduli of the target curve, and tests the rational and larger Selmer images of (3)–(5) in finite abelian group models. It also checks the two signs in the dyadic multiplier on the constant-coefficient model. The checks do not compute the large torsor groups or establish the missing estimate.

The companion calculation is in [`incidence-character-pencil-divisor-duality-check.py`](../checks/incidence-character-pencil-divisor-duality-check.py).
