# Two height variables, flat Poisson error and a rational series with two central orders

Use the ordered basis $`P_1=(1,12),P_2=(8,12)`$ modulo torsion on
```math
E:y^2=x(x-10)(x-17),\qquad N=19040 .
```
Write $`H(P)`$ for the full canonical logarithmic abscissa height, $`H`$ for its positive definite matrix in that basis, $`R_E=\det H`$, and $`\Omega_E`$ for the integral of $`|dx/(2y)|`$ over both real components. Put
```math
C_E=L''(E,1)/2,\qquad
       \mathcal B=C_E/(\Omega_E R_E).
```
We use the rational point and analytic order inputs of the companion notes, including analytic order two, and the identities for the integer $`h`$ in [`incidence-character-pencil-modular-denominators.md`](incidence-character-pencil-modular-denominators.md), called the denominator note. For the explicit nontrivial twist we also use the exact value in [`cassels-period-proof.md`](cassels-period-proof.md) §5. No formula for $`\mathcal B`$ is assumed.

The first result is a two-variable theta calculation. The product with the elliptic $`L`$-function has a complete asymptotic expansion at zero, with a Poisson error smaller than every fixed power. The estimate even works on parts of vertical lines needed to localize a Mellin integral to a growing window of width $`o(T)`$ about a large logarithmic height $`T`$. An elementary simultaneous approximation argument uses both independent generators.

The second result uses an ordinary rational power series with an integer dilation from each of the two points. We give two limits of the **same coefficients**. The trivial character gives $`8\pi^3\mathcal B`$ and a quadratic character gives an explicit nonzero multiple of $`R_E^{-1}`$. The different orders of the two limits matter. We do not infer the value of the first from the second.

## 1. Integer and real weights

For $`P\ne O`$ write $`x(P)=A/B^2`$ in lowest terms with $`B>0`$. Put $`A(O)=1,\ B(O)=0`$. Define
```math
b(P)=\prod_{p\in\{2,5,7,17\}}p^{\chi_p(P)},\qquad
 h(P)=\frac{(A-10B^2)^2+70B^4}{b(P)},\qquad
 a(P)=h(P)e^{-2H(P)} ,
```
where $`\chi_p(P)`$ indicates singular reduction at $`p`$. In particular $`h(O)=1`$. The ordinary primitive projective size is $`M(P)=\max(|A|,B^2)`$. The integer $`h(P)`$ is a **quadratic form in the two primitive coordinates divided by the correction** $`b(P)`$. It is comparable to $`M(P)^2`$, by positive definiteness and $`1\le b(P)\le1190`$. In all series below it is $`h(P)`$ itself, with the correction and without a square root, that gives the integer index. Also $`2H(P)`$ is the real exponent, with a factor two even though $`H`$ already denotes the full abscissa height.

Let $`\omega=\Omega_E/2`$, and write coordinates on $`E(\mathbb R)`$ as $`z/\omega=u+j\tau/2`$, $`u\in\mathbb R/\mathbb Z,\ j=0,1,\ \tau=i y_0`$ in the convention of §3 of the denominator note. The following identities come from that note.
```math
\begin{gathered}
    h(P)\in\mathbb Z_{>0},\qquad
    h(P+S)=h(P)\quad(S\in E(\mathbb Q)_{\rm tors}=E[2]),\\
    a(P)=\frac{1}{\vartheta}\sum_{m\in\mathbb Z}
              e^{-\pi y_0m^2} e^{4\pi i m u(P)},\qquad
    \vartheta=\theta_3(0\mid\tau),\qquad
    \vartheta^2=\frac{\Omega_E\sqrt{17}}{2\pi},\qquad
    (7/17)^{1/4}\le a(P)\le1 .                                      \tag{1}
 \end{gathered}
```
In particular $`\log h(P)=2H(P)+O(1)`$ uniformly. By (4) there, for $`S=(10,0)`$ the product $`a(P)a(Q)`$ is exactly
$`70(\Delta(P,Q)+\Delta(P+S,Q))`$, a sum of two squared determinants. Thus the square of the theta sum below is a weighted sum of these determinants at every finite parameter.

We use either the constant character $`1`$ or $`\chi(n)=(n/101)`$, and write $`\mu_\chi`$ for the mean of $`\chi(h(P))`$ on the free lattice. The latter function is periodic. With the details given in §5 its two means are
```math
\mu_1=1,\qquad \mu_\chi=1/29
                            \quad(\chi=(\,\cdot\,/101)).              \tag{2}
```

## 2. A flat two-dimensional Poisson estimate

For $`\Re s>0`$ put
```math
D_\chi(s)=\sum_{P\in E(\mathbb Q)}\chi(h(P))h(P)e^{-2(1+s)H(P)},
                 \qquad K=\frac{2\pi}{\vartheta\sqrt{R_E}}.
```
If $`V=\Re(1/s)\ge 2`$, then for some $`c>0`$
```math
\boxed{\displaystyle
           D_\chi(s)=\frac{K}{s}\left(
                     \mu_\chi+O\left(e^{-c\log^2 V}\right)\right).}   \tag{3}
```
The constant in the error and $`c`$ may depend on the fixed character. The same conclusion holds for any fixed periodic weight on the free lattice in place of $`\chi(h(P))`$, with its corresponding mean. For positive real $`s`$ and the constant character the error inside the parentheses is nonnegative.

Indeed put $`\alpha=(u(P_1),u(P_2))`$ and $`P(v)=v_1P_1+v_2P_2`$. Expand the periodic weight as
```math
\chi(h(P(v)))=\sum_{\beta} c_\beta e^{2\pi i\beta\cdot v}
```
on a finite set of frequencies in $`(\mathbb Q/\mathbb Z)^2`$, with $`c_0=\mu_\chi`$. All four torsion translates have the same summand by (1). Poisson summation of the Gaussian on $`\mathbb Z^2`$ gives the exact identity
```math
\frac{sD_\chi(s)}K =
       \sum_\beta c_\beta\sum_{m\in\mathbb Z} e^{-\pi y_0m^2}
       \sum_{\ell\in\mathbb Z^2}
          \exp\left(-\frac{\pi^2}{2s}
                  H^{-1}[\ell-2m\alpha-\beta]\right),              \tag{4}
```
where $`M[x]=x^{\mathsf t}Mx`$. The square root of the determinant of $`2sH`$ on the right half-plane is $`2s\sqrt{R_E}`$. This, together with the torsion multiplicity four, gives $`K`$. The exact expression also proves positivity for the constant character and real $`s>0`$.

Here is the simultaneous estimate. For $`l\ge1`$ let $`k\in\mathbb Z^2`$ be a nearest integer vector to $`l\alpha`$, and $`\varepsilon=\|l\alpha-k\|`$. By comparing the residues of $`v\cdot k\bmod l`$ on the square of side $`\lfloor\sqrt l\rfloor+1`$ of lattice points in each coordinate, there is a nonzero difference $`v`$ of norm $`O(\sqrt l)`$ with $`v\cdot k=0\bmod l`$. Then
```math
\operatorname{dist}(2P(v),O)\ll\varepsilon/\sqrt l,\qquad
                      H(2P(v))\ll_E l .
```
The distance is measured on the identity circle, which contains the double. Independence makes $`2P(v)\ne O`$. The pole of $`x`$ at the origin and the bounded difference of naive and canonical logarithmic heights give
$`\operatorname{dist}(T,O)\gg_E \exp(-H(T)/2)`$ on this circle off $`O`$. Consequently
```math
\operatorname{dist}(l\alpha,\mathbb Z^2)
                                            \gg_E e^{-C_E' l}.     \tag{5}
```
To handle $`\beta`$, multiply by a fixed common denominator $`B_0`$ and use (5) at $`l=2|m|B_0`$. For all $`m\ne0`$ the distance of $`2m\alpha+\beta`$ from $`\mathbb Z^2`$ is $`\gg e^{-C|m|}`$.

The term $`m=\beta=\ell=0`$ in (4) gives the main term. The remaining terms with $`m=0`$ are $`O(e^{-c'V})`$. For any center $`x`$, the absolute Gaussian lattice sum with scale $`V\ge2`$ is
$`\ll\exp(-c' V\operatorname{dist}(x,\mathbb Z^2)^2)`$, by using half the exponent for a uniform lattice bound. Thus for $`0<|m|\le(\log V)/(4C)`$ its contribution before the factor $`e^{-\pi y_0m^2}`$ is $`O(\exp(-c''\sqrt V))`$. For larger $`|m|`$ the tail of that factor alone suffices. This proves (3) without a lower bound theorem for an individual elliptic logarithm.

In particular for real $`s\downarrow0`$, to every fixed power of $`s`$, we have
```math
L(E\otimes\chi,1+s)D_\chi(s)^2
         =\frac{K^2\mu_\chi^2}{s^2} L(E\otimes\chi,1+s)
                            +O_A(s^A) \qquad(A>0).                  \tag{6}
```
For $`\chi=1`$ the limit is $`8\pi^3\mathcal B/\sqrt{17}`$. This is an asymptotic expansion from the right. Equation (3) gives no meromorphic continuation of $`D_\chi`$ across the imaginary axis.

## 3. Logarithmic height windows of sublinear width

Let $`a_n(f)`$ denote the integral coefficients of the normalized newform of $`E`$, and use
```math
F_\chi(z)=\sum_{n\ge1}\frac{\chi(n)a_n(f)}n\,e^{2\pi i n z},
 \qquad
 U_\chi(t)=\sum_{P,Q\in E(\mathbb Q)}
       \chi(h(P)h(Q))a(P)a(Q)\,
         F_\chi(i e^{2H(P)+2H(Q)-t}).
```
The $`a(P)a(Q)`$ weights can equally be replaced by the determinants in §1. Take $`\rho\in C_c^\infty(\mathbb R)`$ with $`\int\rho=1`$, $`1/2<\kappa<1,\ W=T^\kappa`$, and
$`\widetilde\rho(z)=\int\rho(u)e^{uz}\,du`$. As $`T\to\infty`$, for every $`A>0`$,
```math
\boxed{\begin{aligned}
   \int \rho(u)U_\chi(T+Wu)\,du
    &= K^2\mu_\chi^2\underset{s=0}{\operatorname{Res}}
      \frac{\Gamma(s)e^{Ts}\widetilde\rho(Ws)}
           {(2\pi)^s s^2}\, L(E\otimes\chi,1+s)
         +O_{\rho,\kappa,A}(T^{-A}).                               \tag{7}
 \end{aligned}}
```
For $`\chi=1`$ the residue after multiplication by $`K^2`$ is the constant $`8\pi^3\mathcal B/\sqrt{17}`$. For $`\chi=(\,\cdot\,/101)`$ it is a polynomial in $`T,W`$ with leading term $`K^2\mu_\chi^2 L(E\otimes\chi,1)T^2/2`$ on this scale. This latter statement uses the nonzero value specified below.

To prove (7), Mellin inversion on $`\Re s=2`$ gives the integral on that line, divided by $`2\pi i`$, of
```math
\Gamma(s)(2\pi)^{-s}L(E\otimes\chi,1+s)
                       e^{Ts}\widetilde\rho(Ws) D_\chi(s)^2.
```
There is absolute convergence of the sums and of the integral on this line. Use the standard modular continuation and polynomial vertical-strip bound for the fixed twists of the weight-two form, and the exponential decay of $`\Gamma`$. Move to $`\Re s=1/T`$. In the intervening strip $`|D_\chi(s)|\ll T`$ by the original Gaussian sum. On the new line
```math
|\widetilde\rho(Ws)|\ll_{\rho,j}
                          (1+W|\Im s|)^{-j}
```
for every $`j`$, by integration by parts, since $`W/T\le1`$. Fix $`1/2<\delta<\kappa`$. Outside $`|\Im s|\le T^{-\delta}`$ this bound with sufficiently large $`j`$ makes the integral $`O_A(T^{-A})`$, also for the substitution $`D_\chi(s)=K\mu_\chi/s`$. Inside this range $`V\gg T^{2\delta-1}`$, so (3) justifies that substitution to the same accuracy.

Move only the substituted integral to $`\Re s=-1/4`$. On the new line the factor $`e^{Ts}\widetilde\rho(Ws)`$ is bounded by $`O_\rho(\exp(-T/4+O_\rho(W)))`$, and all other factors are integrable by the same vertical estimates. The residue at zero gives (7). This argument does not address pointwise convergence on windows of bounded width.

## 4. One power series with rational coefficients

Here we replace the real scales by the exact integers $`h(P)`$. We also replace the real weights by a different bounded continuous test whose period is elementary. On the two components put
```math
w(P)=
    \begin{cases}
     10|y|/((x-5)^2+25) & 0\le x\le10,\\
     2|y|/((x-17)^2+1) & x\ge17,\\
     0 & P=O .
    \end{cases}
```
The value at the origin is the continuous extension because $`y=O(x^{3/2})`$ there. The two branches of the bounded component contribute
$`10\int_0^{10} dx/((x-5)^2+25)=\pi`$
after multiplication by $`|dx/(2y)|`$. Likewise the other component contributes
$`2\int_{17}^\infty dx/((x-17)^2+1)=\pi`$. Thus
```math
\int_{E(\mathbb R)}w\,\frac{|\omega_E|}{\Omega_E}
                           =\frac{2\pi}{\Omega_E},\qquad
                            \omega_E=dx/(2y).                       \tag{8}
```
Each rational point has a rational value of $`w`$.

Define a power series by
```math
\begin{aligned}
      F(q)&=\sum_{m\ge1}\frac{a_m(f)}m q^m,\\
      G(q)&=\sum_{P,Q\in E(\mathbb Q)} w(P)\,
                        F(q^{h(P)h(Q)})=\sum_{n\ge1}c_n q^n .
 \end{aligned}
```
There are finitely many contributions to each $`c_n`$, since
```math
c_n=\sum_{h(P)h(Q)m=n} w(P)\frac{a_m(f)}m,\qquad
       \#\{P:h(P)\le X\}=O(1+\log X).
```
The latter bound follows from (1) and ordinary rank-two lattice counting. The series is absolutely convergent on $`|q|<1`$. In particular the $`c_n`$ are rational and can be computed in principle by enumerating primitive integer coordinates, using the positive definite form and $`b(P)\le1190`$ to bound their size. This construction needs no canonical heights as input.

Write $`J_n=\sum_{k=1}^n1/k`$ and use integral $`X\to\infty`$. With $`\chi=(\,\cdot\,/101)`$,
```math
\boxed{\begin{aligned}
   \lim_X \frac{1}{J_X^2}\sum_{n\le X} c_n(J_X-J_n)^2
        &=8\pi^3\mathcal B,\\
   \lim_X \frac{1}{J_X^4}\sum_{n\le X} \chi(n)c_n(J_X-J_n)^2
        &=\frac{32\pi^3}{3\cdot29^2\sqrt{101}\,R_E}.
 \end{aligned}}                                                       \tag{9}
```
The second line uses
```math
\sqrt{101}\,L(E\otimes\chi,1)=16\Omega_E
```
from [`cassels-period-proof.md`](cassels-period-proof.md) §5. It is the full real period in this formula. The proof works before that substitution for each of the two characters as follows.

First, the sum with $`J_X-J_n`$ replaced by $`\log(X/n)`$ changes by $`O(1+\log X)`$ before division. Indeed $`|J_X-J_n-\log(X/n)|\ll1/n`$, and
```math
\sum_n\frac{|c_n|}{n}
       \le \|w\|_\infty\left(\sum_P h(P)^{-1}\right)^2
                                 \sum_m\frac{|a_m(f)|}{m^2}<\infty
```
by (1) and the Hecke bound. Also $`J_X/\log X\to1`$.

For $`\xi=1`$ or $`\chi`$ define the summatory function at logarithmic height $`t\ge0`$
```math
M_\xi(t)=\sum_{\log(h(P)h(Q))\le t}
                         w(P)\xi(h(P)h(Q)).
```
The leading term is
```math
M_\xi(t)=A_\xi t^2+o(t^2),\qquad
                  A_\xi=\frac{4\pi^3\mu_\xi^2}{\Omega_E R_E}.           \tag{10}
```
To see this, $`\log h(P)`$ differs by a uniformly bounded amount from $`2H(P)`$. In a fixed residue class of the free lattice modulo a fixed integer, the count of points of $`2H(P)\le t`$ has its ordinary area asymptotic with error $`O(1+\sqrt t)`$. Its distribution on the specified real component is uniform after also fixing the parity of the lattice coordinates and the torsion translate. Indeed a nonzero real character on that component is nontrivial on the subgroup generated by the corresponding even multiple of $`P_1`$, since that multiple is nontorsion. Translating the lattice points by its vector changes only $`O(1+\sqrt t)`$ terms, so each nonconstant Fourier mode has mean tending to zero. The same asymptotics hold with $`\log h(P)`$ by the bounded shift and boundedness of the tests. Summing over the residue classes and four translates, the one-point counts have coefficients
```math
\frac{2\pi\mu_\xi}{\sqrt{R_E}}
    \quad\text{for }\xi(h(P)),\qquad
  \frac{2\pi\mu_\xi}{\sqrt{R_E}}\,\frac{2\pi}{\Omega_E}
    \quad\text{for }w(P)\xi(h(P))
```
in front of $`t`$. Here the conditional means of $`w`$ are equal on both components by (8). Convolving the one-point asymptotics gives half their coefficient product in (10). For instance, scale the measures to $`[0,1]`$ and divide by $`t`$, then the limits are the indicated constant multiples of Lebesgue measure. Their total variations are uniformly bounded, and an $`\varepsilon`$-strip about the boundary of the triangle has limiting upper mass $`O(\varepsilon)`$ for the product of the variation measures by the unsigned count. This also justifies the triangle restriction for signed weights.

Put $`L_\xi(z)=L(E\otimes\xi,z)`$. For every $`Y\ge1`$
```math
\sum_{m\le Y}\frac{\xi(m)a_m(f)}m\log^2(Y/m)
      =L_\xi(1)\log^2Y+2L_\xi'(1)\log Y+L_\xi''(1)
                                                 +O(Y^{-\eta})         \tag{11}
```
with some $`\eta>0`$. Use the Mellin kernel $`2Y^s/s^3`$ multiplied by $`L_\xi(1+s)`$, initially on $`\Re s=2`$. On moving to $`-\eta`$, for example $`\eta=1/8`$, the integrals converge by the standard weight-two convexity bound $`L_\xi(1-\eta+iv)\ll_\epsilon(1+|v|)^{1/2+\eta+\epsilon}`$ and the analogous bound throughout the strip. This follows by the functional equation, absolute convergence and interpolation for a fixed conductor. The only pole is the kernel pole, giving (11).

Set $`T=\log X`$. For each pair apply (11) with $`Y=X/(h(P)h(Q))`$ when $`Y\ge1`$. The error summed over the pairs is $`o(T^2)`$. Indeed the unsigned count at $`T`$ is $`O(T^2)`$, the final strip of width $`\sqrt T`$ has $`o(T^2)`$ points by its area asymptotic, and the earlier errors are exponentially small in $`\sqrt T`$. For the trivial character only the constant term $`L''(E,1)`$ remains. By (10) the first limit in (9) is $`A_1 L''(E,1)`$, as asserted. For the other character only the quadratic term contributes at order $`T^4`$, since
```math
\int_{[0,T]}(T-v)^2\,dM_\chi(v)
          =2\int_0^T (T-v) M_\chi(v)\,dv
          = A_\chi T^4/6+o(T^4).
```
Substitution gives the second line of (9).

## 5. The finite character table

For $`P=iP_1+jP_2`$, the signature calculation in the denominator note §2 gives $`b(P)=2^{j\bmod 2}`$. For each odd good prime $`q`$ let
```math
Z_q(P)=
 \begin{cases}
     (x(\overline P)-10)^2+70 & \overline P\ne O,\\
     1 & \overline P=O ,
 \end{cases}
 \qquad
 \left(\frac{h(P)}q\right)
      =\left(\frac{2^{j\bmod2} Z_q(P)}q\right).                     \tag{12}
```
Indeed $`B^4`$ in the first case and $`A^2`$ in the second are nonzero squares modulo $`q`$. In the quadratic character the reciprocal of $`b(P)`$ has the same value as $`b(P)`$. It suffices to calculate on the free lattice since $`h`$ is torsion invariant. In particular this calculation does not require periodicity of the individual projective coordinates in lowest terms.

The finite replay checks the following rectangular periods $`m,n`$ in $`i,j`$ and the three character counts in that rectangle. It verifies that the multiples by the two periods reduce to the origin and that $`n`$ is even.

| $`q`$ | $`m,n`$ | count $`+1`$ | count $`-1`$ | count $`0`$ | mean |
|---|---|---:|---:|---:|---:|
| 3 | $`2,2`$ | 4 | 0 | 0 | 1 |
| 31 | $`6,18`$ | 36 | 72 | 0 | $`-1/3`$ |
| 101 | $`29,58`$ | 870 | 812 | 0 | $`1/29`$ |

This proves (2). It also gives $`h(P)\equiv1\bmod3`$ for every rational $`P`$. The quadratic character modulo 93 has mean $`-1/3`$ on these indices by multiplication of the first two character values, since the first one is constant. Only the period at 101 is needed in (9).

Run the companion script with standard Python.

```sh
python3 -B marked-59-poisson.py
```

In addition to the tables it checks the integer form of (5) of the denominator note, all four torsion translates and the character formula on 100 small rational inputs. It verifies the two finite convolutions of (9) restricted to this sample through $`X=384`$. This is a check on the summands and their normalizations. The limits use the arguments above.

## 6. Relation to the reciprocal series

Let $`\mathcal Z(s)`$ be the Dirichlet series of the logarithmic determinants of rational torsion norms in [`marked-59-euler.md`](marked-59-euler.md) §5. Equations (6) and (9) isolate the same scalar in a direct calculation and a reciprocal one. With $`U`$ the first limit of (9) and $`Z_2=\lim_{s\to0}s^2\mathcal Z(s)`$, the exact relations are
```math
U=\sqrt{17}\lim_{s\downarrow0} L(E,1+s)D_1(s)^2,\qquad
    Z_2\, U=-4\pi^3/\Omega_E .
```
Thus $`Z_2=-1/(2\Omega_E)`$ is equivalent to $`U=8\pi^3`$. In (9) the summands for this last comparison are all rational. The product relation itself uses $`Z_2=-R_E/L''(E,1)`$ from the reciprocal calculation. Neither that product nor the verified twisted calibration determines $`U`$ independently. In particular the nontrivial character has a main term two logarithmic powers larger. No equality between these two leading terms follows from taking the character of the same coefficient sequence.

The companion calculation is in [`marked-59-poisson.py`](../checks/marked-59-poisson.py).
