# A common-squareclass pair and a rank-two comparison with a rank-zero twist

Use the curve and binary quartic
```math
E:\ y^2=x(x-10)(x-17),\qquad
 F(x,y)=xy(x-10y)(x-17y),\qquad S=\{2,5,7,17\}.
```
An ordinary rational direction with $`F>0`$ lifts to a rational point on exactly one positive squarefree twist of $`E`$. We compare **pairs** of directions by asking that they define the same unramified squareclass at good primes up to a cutoff. At $`S`$ only the **first** direction is tested. A single numerator is used throughout, with one test at $`S`$ for the twist to be measured.

The local series here is fixed by formally balancing the two unramified volumes, with a common normalization. The arithmetic and volume limits of its ratio for the twists $`1,10`$ recover the missing strong BSD quotient of $`E`$, subject to the low-rank formula on the twist by 10. The two limits genuinely differ for the twists $`17,10`$. The difference there can be proved from small central-value enclosures alone. No Euler product on the critical line, Riemann hypothesis or conjectural rank statement is needed for the limit identities.

## 1. Twists and limits

Let $`D`$ range over the 16 positive squarefree integers supported on $`S`$. Use the equations
```math
y^2=D x(x-10)(x-17),\qquad
       E_D:\ Y^2=X(X-10D)(X-17D),
                  \quad X=Dx,\quad Y=Dy .
```
Write $`r_D,b_D`$ for the rational and analytic ranks, $`d_D`$ for the order of rational torsion, $`R_D`$ for the regulator using the full canonical abscissa height (one in rank zero), $`c_D`$ for the product of the rational component orders, and $`\Omega_D`$ for the full real minimal period. Put
```math
C_D=\frac{L^{(b_D)}(E_D,1)}{b_D!},\qquad
  D_S(D)=\prod_{p\in S} L_p(E_D,1)^{-1},\qquad
  A_D=\frac{C_D D_S(D)d_D^2}{4 R_D},\qquad
  V_D=\Omega_D c_D D_S(D).
                                                                    \tag{1}
```
All bad primes of these twists are in $`S`$.

For integral $`t\ge3`$ put $`X_t=2^{t^2}`$. For real $`T\ge1`$, §2 defines a finite real sum $`Z_D(T,t)`$ and its ratio
$`\mathcal R_{D,D'}(T,t)=Z_D(T,t)/Z_{D'}(T,t)`$.
Here $`t`$ controls the spectral shift and prime cutoff, and $`T`$ is the Gaussian height scale. We will prove
```math
\boxed{\begin{aligned}
    Z_D(T,t)&= A_D\,T^{r_D} t^{-b_D}(1+O(t^{-1}))
                    &&(t\to\infty,\quad T/t\text{ in a compact subset of }(0,\infty)),\\
    \lim_{T\to\infty}\mathcal R_{D,D'}(T,t)&=\frac{V_D}{V_{D'}}
                    &&(\text{each sufficiently large fixed }t).
 \end{aligned}}                                                     \tag{2}
```
In particular the second limit is independent of $`t`$. Its value also holds on the path $`T=\exp(X_t^2),\ t\to\infty`$.

Suppose $`r_D=b_D,\ r_{D'}=b_{D'}`$. One explicit choice of independent variables is excess height $`H\ge1`$ and spectral scale $`t`$, with $`T=t+H`$. Then
```math
\boxed{\begin{aligned}
   \lim_{H\to\infty}\lim_{t\to\infty}\mathcal R_{D,D'}(t+H,t)
               &= A_D/A_{D'},\\
   \lim_{t\to\infty}\lim_{H\to\infty}\mathcal R_{D,D'}(t+H,t)
               &= V_D/V_{D'}.
 \end{aligned}}                                                     \tag{3}
```
Their quotient equals
```math
\frac{C_D d_D^2}{\Omega_D c_D R_D}
                 \bigg/\frac{C_{D'} d_{D'}^2}{\Omega_{D'} c_{D'} R_{D'}} .
                                                                    \tag{4}
```
Thus a comparison by the ratio of the two Tate–Shafarevich orders would give the relative leading formula. Section 6 explains why the order and height scale in (3) matter.

## 2. The finite sum, including all rational branch points

Use primitive $`v=(x,y)\in\mathbb Z^2`$ once up to sign and put $`h(v)=\log\|v\|_\infty`$. Ordinary directions have $`F(v)>0`$. For each of the four branch directions $`0,10,17,\infty`$, take one marked copy for each of the 16 possible labels $`D_0`$. This is a finite set of additional entries. On the two kinds of entries use the following data.
```math
\begin{array}{c|cc}
      &\text{ordinary}&\text{marked branch of label }D_0\\ \hline
   \delta(v)&F(v)&D_0\\
   j(v)&1&1/2\\
   W_X(v)&\displaystyle F(v)^{-1/2}
                  \prod_{p\le X}p^{v_p(F(v))/2}&1
 \end{array}
```
In particular $`0<W_X\le1`$. At every prime use the class of $`\delta(v)`$ in $`\mathbb Q_p^\times/\mathbb Q_p^{\times2}`$. For $`p\notin S`$, an unramified class means either the trivial or the nonsquare unit class, so it has even valuation. Write $`\chi_v(p)\in\{1,-1\}`$ on these classes for the Legendre symbol of its unit part.

Take all ordered pairs $`v,w`$ of the above entries with $`h(v),h(w)\le T^{3/2}`$. Retain just the following pairs.
* For each $`p\in S`$ the class of $`\delta(v)`$ equals the class of $`D`$.
* For each $`p\le X=X_t,\ p\notin S`$, the two classes are unramified and equal.

On the retained pairs put $`\chi(p)=\chi_v(p)=\chi_w(p)`$ at the latter primes and extend multiplicatively to positive integers through $`X`$ prime to $`S`$. Let $`a_n`$ be the Fourier coefficients of the normalized newform of $`E`$. Define
```math
\begin{aligned}
      K_{X,t}(v,w)&=\sum_{\substack{n\le X\\ (n,\prod_{p\in S}p)=1}}
                         \frac{a_n\chi(n)}{n^{1+1/t}},\\
      Z_D(T,t)&=\sum_{v,w\ {\rm retained}}
           j(v)j(w)W_X(v)W_X(w)e^{-\pi(h(v)+h(w))/T} K_{X,t}(v,w).
 \end{aligned}                                                       \tag{5}
```
No point coordinates or regulators on the twists are needed to form (5). The factor $`1/2`$ at a branch is half the rational fiber size, consistent with weight one on a split ordinary direction.

### The local normalization

For $`p\notin S`$, write $`\lambda=1/p,\ u=a_p/p,\ B=1+\lambda`$ and
```math
P_\pm(q)=1\mp u q+\lambda q^2 .
```
On one primitive column, use the projective integral of $`|F|_p^{-1/2}`$ on $`(x,1)`$, $`x\in\mathbb Z_p`$, and $`(1,y)`$, $`y\in p\mathbb Z_p`$, with additive Haar measure giving the integers mass one. On the two unramified classes the integrals equal $`P_\pm(1)/2`$, by (16) of [`incidence-character-pencil-weight.md`](incidence-character-pencil-weight.md). They are exactly balanced by the multipliers $`1/P_\pm(1)`$. For the whole spectral family impose the formal requirement
```math
P_+(q)K_+(q)=P_-(q)K_-(q)=1 .
```
This determines $`K_\pm`$ uniquely, and their Taylor coefficients are $`a_{p^j}(\pm1)^j/p^j`$. The total integer cutoff on these series, with $`q=p^{-1/t}`$, is precisely (5). The formal identity at every $`q`$ is an explicit additional choice. Equal integrals across locally soluble pencils alone do not require it. In particular the balancing concerns a single column. The common squareclass of a pair carries only one copy of $`K_\pm`$.

## 3. The rational-point calculation

If $`T/t`$ stays in a compact subinterval of $`(0,\infty)`$, every nonzero quartic value in the sum is at most $`O(\exp(4T^{3/2}))<X_t`$ for large $`t`$. Thus $`W_{X_t}=1`$ throughout the retained sum. The valuation conditions imply that the positive squarefree parts of both entries belong to the 16 labels, the first one being $`D`$ by the tests at $`S`$. Any two distinct labels are separated by the sign of their unit class at some odd prime outside $`S`$, by the prime number theorem in progressions for their nonprincipal quotient character. In fact the finite check in §7 separates them all by primes through $`512`$. Hence the second label is also $`D`$. Conversely any two entries with those squarefree parts pass all the tests.

It follows that every coefficient sum $`K_{X_t,t}`$ is now the same, namely the integer cutoff for $`L^S(E_D,1+1/t)`$. Uniformly on this finite list of twists its error is
```math
O\big(X_t^{-1/t}(1+t+\log X_t)^2\big).
```
Indeed the weight-two cusp bound and geometric kernel estimate in §4 of [`incidence-character-pencil-nonsplit.md`](incidence-character-pencil-nonsplit.md) give partial sums $`O(x\log(2x))`$ of the Fourier coefficients before omission of $`S`$. Partial summation after division by the index and convolution with the finite bad and omitted Euler polynomials give $`O((1+\log x)^2)`$ for the resulting partial sums. A second partial summation proves the error. Thus
```math
K_{X_t,t}= C_D D_S(D)t^{-b_D}(1+O(t^{-1})).                 \tag{6}
```

The remaining sum is the square of
```math
\frac12\sum_{\substack{P\in E_D(\mathbb Q)\\
                  h(x(P))\le T^{3/2}}}
                         \exp(-\pi h(x(P))/T),                     \tag{7}
```
where $`x(P)`$ is the direction of the first equation in §1, with infinity at $`O`$. In particular each branch point appears once on the point side. The difference between $`h(x(P))`$ and the full canonical abscissa height is bounded, since the model and twist are fixed. Replacing the height in the exponential gives a relative $`O(1/T)`$ error. Extending to the whole lattice has relative error $`O(\exp(-c\sqrt T))`$ for some $`c>0`$, by bounding the tail by a Gaussian at twice the scale times the supremum of the other half. Poisson summation on the free lattice of covolume $`\sqrt{R_D}`$ now gives
```math
\frac{d_D}{2\sqrt{R_D}}T^{r_D/2}
                                          (1+O(1/T)).
```
The same formula holds in rank zero with $`R_D=1`$, including the case of only rational branch points. This proves the first part of (2).

## 4. The volume calculation

Write $`I_p(D)`$ for the projective integral of $`|F|_p^{-1/2}`$ on the class of $`D`$, and $`J_p`$ for the full projective integral without a class restriction. For every $`p\in S`$ these are finite, since the branch points over the local field are simple. Write
```math
I_\infty=\int_{F(x,1)>0}\frac{dx}{\sqrt{F(x,1)}} .
```
It is the real period for $`dx/(2y)`$ in the first equation with $`D=1`$. For the minimal differential $`\omega_D`$ on $`E_D`$ put $`dx/(2y)=\alpha_D\omega_D`$ in that first equation. The scalar $`\alpha_D\in\mathbb Q^\times`$ is a unit outside $`S`$ by good reduction and the displayed model change. Integrate over the two sheets of the real and local double covers. This gives
```math
\begin{aligned}
      I_\infty&=\sqrt D\,|\alpha_D|_\infty\,\Omega_D,\\
      I_p(D)&=\frac{|2|_p}{2}|D|_p^{1/2}|\alpha_D|_p
                       \,c_p(E_D)L_p(E_D,1)^{-1},\\
      I_\infty\prod_{p\in S}I_p(D)&=2^{-|S|-1} V_D .
 \end{aligned}                                                       \tag{8}
```
For the local integral one can use the entire affine line by the inversion substitution at infinity. The volume for a minimal differential is $`c_p(E_D)L_p(E_D,1)^{-1}`$ by reduction on the smooth identity component. Each of the two sheets contributes the absolute factor $`|2|_p^{-1}|D|_p^{-1/2}`$ relative to the integral defining $`I_p(D)`$, and the branch points have measure zero. The last equality follows by the product formula and $`2\in S`$.

For each prime outside $`S`$, the pair at the common unramified sign has projected weight
```math
\begin{aligned}
    J_{p,{\rm pair}}(q)
      &=\frac14\left(\frac{(B-u)^2}{P_+(q)}
                           +\frac{(B+u)^2}{P_-(q)}\right),\\
    J_{p,{\rm pair}}(0)&=(B^2+u^2)/2,\\
    \mathscr A_p(q)
      &=\frac{J_{p,{\rm pair}}(q)}{J_{p,{\rm pair}}(0)}
        =\frac{1+\lambda q^2-2Bu^2 q/(B^2+u^2)}
                   {(1+\lambda q^2)^2-u^2q^2}.
 \end{aligned}                                                       \tag{9}
```
The two squares in the first line come from the two independent primitive directions before the common-class test. At $`p\in S`$ the analogous factor is $`I_p(D)J_p`$, since only the first direction is tested.

Let $`\mathcal A_X(t)`$ be the sum through integer index $`X`$ of the multiplicative coefficients of $`\mathscr A_p(q)`$ outside $`S`$, evaluated at $`q=p^{-1/t}`$ prime by prime. Set the coefficients at positive powers of $`S`$ to zero. The lattice calculation of §5 gives
```math
\begin{aligned}
   \frac{Z_D(T,t)}{T^2}
      &= V_D\, B_X\,\mathcal A_X(t)+o(1),\\
   B_X&=\frac{2^{-|S|-1} I_\infty}{\pi^2}
        \prod_{p\in S}(1-p^{-1})^2J_p\,
        \prod_{\substack{p\le X\\p\notin S}}
                     (1-p^{-1})^2 J_{p,{\rm pair}}(0)
        \prod_{p>X}(1-p^{-2})^2 .
 \end{aligned}                                                       \tag{10}
```
Here $`X=X_t`$, and $`o(1)`$ holds as $`T\to\infty`$ at fixed $`t`$. On $`T=\exp(X^2)`$ it is $`O(\exp(-cX^2))`$.

The common factor in (10) is nonzero for large $`t`$. In the norm of absolute Taylor coefficients, $`\|\mathscr A_p-1\|_1\ll1/p`$ for all sufficiently large primes by (9) and Hasse. Indeed the denominator differs from one by $`O(1/p)`$ in that norm and the numerator has the same bound. At each of the finitely many smaller primes the denominators have roots of modulus $`\sqrt p>1`$, and $`\mathscr A_p`$ is positive on $`[0,1]`$ by the first expression in (9). Put $`z=1/t`$. For some constant $`C>0`$,
```math
\begin{aligned}
      \prod_{p\notin S}\mathscr A_p(p^{-z})&\gg t^{-C},\\
   \left|\mathcal A_X(t)-
      \prod_{p\notin S}\mathscr A_p(p^{-z})\right|
                      &\ll X^{-z/2}t^C .
  \end{aligned}                                                     \tag{11}
```
For the first bound take logarithms, using $`\sum_p p^{-1-z}\le\log\zeta(1+z)`$. For the second, bound the tail by $`X^{-z/2}`$ times the absolute series at $`z/2`$, controlled by the same prime sum. Since $`X=2^{t^2}`$, the error is negligible. Moreover $`B_X\ge \exp(-C'X)`$ by (9) and (10). These bounds give the claimed ratio also on the explicit path of (10).

## 5. The singular lattice average

We supply details for (10), in particular for the valuations that enter the local signs. Fix $`X`$ and regard an ordinary direction as giving at each $`p\le X`$ its squareclass in $`\mathbb Q_p^\times/\mathbb Q_p^{\times2}`$. On this finite product of sets form the measure obtained by giving each direction in the height cutoff mass
```math
T^{-1}e^{-\pi h(v)/T} W_X(v).
```
As $`T\to\infty`$ the measure tends in total variation to
```math
\frac{I_\infty}{\pi}\prod_{p>X}(1-p^{-2})
             \ \bigotimes_{p\le X} (1-p^{-1})\,\mu_p,              \tag{12}
```
where $`\mu_p`$ is the projective measure of $`|F|_p^{-1/2}`$ pushed to squareclasses. The error is $`O(e^{-cX^2})`$ for $`T=\exp(X^2)`$. The marked branches give additional mass $`O(1/T)`$ and hence do not affect this limit.

For a proof adapt the determinant bound of §5 of [`incidence-character-pencil-weight.md`](incidence-character-pencil-weight.md). We give the changes explicitly. At infinity put $`R_v=\|v\|_\infty`$ and
```math
a_\infty=\log(R_v/\min_i |L_i(v)|),\qquad
     a_p=\max_i v_p(L_i(v))\log p,\qquad
     a=a_\infty+\sum_{p\le X}a_p,
```
where $`L_i`$ run over $`x,y,x-10y,x-17y`$. Here $`a_p`$ denotes the concentration at $`p`$ only within this proof. The three real factors other than the smallest have size comparable to $`R_v`$, since the lines are distinct. At a finite place all except a maximizer of $`v_p(L_i)`$ have valuation bounded by the maximum valuation of a nonzero two-row determinant of the forms, by primitivity. These extra bounds vanish outside $`S`$. Thus
```math
a\le4\log R_v+O(1),\qquad
                     W_X(v)\ll R_v^{-2} e^{a/2}.
```
At each place record one maximizing form, taking the smallest in absolute value over the reals. For two vectors with identical recorded choices, the real determinant bound and the common finite divisibility give
```math
1\le C R_v R_w
                   \exp\!\left(-\sum_\nu\min(a_\nu(v),a_\nu(w))\right)
```
unless the directions coincide. This is (12) of the bounded weight note, with an absolute constant depending only on the forms.

Write $`j=1+\pi(X)`$. The number with $`a>(9/4)\log R_v`$ and $`h(v)\le T^{3/2}`$ is $`O((Cj)^j(1+\log(2+T)))`$. Indeed group $`\log R_v`$ into intervals $`[L,(1+1/32)L)`$ starting above a fixed constant. Match the recorded forms and bins of length $`1/(16j)`$ for all $`a_\nu/L`$. Then two different directions in one group would have the sum of minima at least $`(9/4-1/16)L`$, contradicting the determinant bound. Each such direction has $`W_X\le1`$.

On the remaining part of a dyadic shell $`R\le R_v<2R`$, fix the recorded forms and the integer parts of $`a_\nu`$, with sum $`b`$. The number of directions is $`O(1+R^2 e^{-b})`$, by the projective angle interval and the separation given by the finite divisibility of the determinant. Thus the mass before division by $`T`$ and before the Gaussian is
```math
\ll e^{j/2}(e^{-b/2}+R^{-2} e^{b/2})
                      \ll e^{j/2}e^{-b/6},
```
since $`b\le(9/4)\log(2R)`$. Summing over the integer parts gives $`O(C^j)`$ per shell and $`O(C^j e^{-K/12})`$ where any $`a_\nu>K`$. The integral tails have the same bound from local integrability with the additional factor $`e^{a/12}`$. In summing over shells the Gaussian contributes $`O(T)`$, by its geometric decrease in the shell index.

On the truncated region $`a_\nu\le K`$, the squareclasses are determined modulo
```math
M=\prod_{p\le X}p^{3+\lfloor K/\log p\rfloor+c_p'},
```
where $`c_p'`$ is any upper bound on the sum of the three nondominant valuations just discussed, taken zero off $`S`$. One needs three unit bits at two and only the unit residue at odd primes. Thus $`\log M=O(j(K+\log X))`$. A function of the squareclasses bounded by one times the truncated finite factors is periodic with absolute value $`\ll e^{jK/2}`$. On rescaling the real shell to radii one and two, the truncated real factor after removing $`R^{-2}`$ has size and piecewise Lipschitz bounds $`O(\exp(CK))`$. This includes the Gaussian and a possible partial shell. The boundary consists of a bounded number of line segments.

For each residue class use Möbius inversion for primitivity away from $`M`$. At divisor $`d\le2R`$ prime to $`M`$ the rescaled grid has spacing $`dM/R`$, with Riemann error $`O(\exp(CK)(1+R/(dM)))`$ in the unnormalized sum by the boundary squares and Lipschitz bound. Restoring $`R^{-2}`$, summing over classes and divisors, and extending the main term with $`\mu(d)/d^2`$ to infinity gives total shell error
$`O(\exp(CjK) M^2(1+\log(2R))/R)`$.
The main term is the product of the finite integrals on primitive pairs times the real integral. At infinity the factor from integrating in log radius is
```math
T^{-1}\int_0^{T^{3/2}} e^{-\pi r/T}dr
                                    =\frac{1-e^{-\pi\sqrt T}}{\pi}.
```
The projective factor $`I_\infty`$ uses the substitution $`x=uy`$, with the two signs of $`y`$ canceled by division by two.

For fixed $`X,K`$ the sum of the shell errors is bounded independently of $`T`$. Divide by $`T`$, use the preceding exceptional count and then let $`K\to\infty`$. For $`T=\exp(X^2)`$, take $`K=X^2`$. The shells with $`\log R\le X^5`$ and the exceptional set cost
$`O(T^{-1}((1+X^5)C^j+(Cj)^j(1+\log(2+T))))`$
after normalization, exponentially small in $`X^2`$. The remaining shell errors and the discarded integral tails are exponentially small as well. The bounds are uniform over all testing functions of the squareclasses of absolute value at most one. This proves (12).

Finally take two copies of this measure. The mass in (12) is at most $`\exp(C X)`$ by the local integrals. The test imposing the class conditions and $`K_{X,t}`$ has absolute value at most $`2X`$, since $`|a_n|\le 2n`$. Thus the total variation estimates pass to the pair, even on the joint path. Integration of the one-column factors at $`S`$ and the two-column factors (9) outside $`S`$ then gives (10) by the finite coefficient cutoff and (8).

## 6. Which comparisons could commute?

First, with $`T`$ fixed and $`t\to\infty`$, the retained sum is exactly a fixed point count squared times the cutoff of the single $`L`$-function, once the outside primes are exhausted for this finite set of directions. Thus if $`b_D>b_{D'}`$, the ratio tends to zero for each such $`T`$, since the branch at infinity keeps the point count positive. This gives zero also after $`T\to\infty`$. The other order has a positive limit by (8). In particular (3) has the specified additive height $`t+H`$. It cannot be replaced by the two independent variables $`t,T`$ without changing the claim.

Second, even for $`T,t`$ comparable the relative scale matters. Under rank equality, if $`T/t\to a>0`$, the first answer of (3) becomes $`a^{r_D-r_{D'}} A_D/A_{D'}`$. The choice $`a=1`$ and the $`\pi`$ in the Gaussian give the lattice covolume with no extra rank-dependent constant. A uniform exchange over all positive $`a`$ would be impossible for a rank-two and rank-zero pair.

Third, replacing the single-column test at $`S`$ by tests on both columns changes the volume answer to $`(V_D/V_{D'})^2`$ while preserving the rational-point calculation. This follows from (10) with $`I_p(D)^2`$ in place of $`I_p(D)J_p`$. The square on the arithmetic side already comes from the common-class condition over the growing set of outside primes.

Finally, in the rank-zero examples below the branch contribution is the entire rational-point count. Deleting the branches leaves zero denominator at the rational-point scale for those twists, despite preserving the volume calculation. The branch terms are therefore essential even though they are negligible in (12).

## 7. The examples $`1,10,17`$

The companion [`incidence-character-pencil-pair-check.py`](../checks/incidence-character-pencil-pair-check.py) uses PARI via `cypari2` for the exact local reductions, local traces, root numbers and torsion orders. The changes to minimal equations have unit scaling one. All three have root number $`+1`$ and $`d_D=4`$. The traces in the table are ordered by $`2,5,7,17`$.

| $`D`$ | conductor | $`c_D`$ | traces at $`S`$ | $`D_S(D)`$ |
| ---: | ---: | ---: | --- | ---: |
| 1 | 19040 | 16 | $`0,-1,-1,-1`$ | $`864/595`$ |
| 10 | 190400 | 64 | $`0,0,1,1`$ | $`96/119`$ |
| 17 | 323680 | 32 | $`0,1,1,0`$ | $`24/35`$ |

For $`D=10,17`$ compute the central values from the usual split Mellin integral for the weight-two form with sign $`+1`$. At conductor $`N_D`$ put $`u=\exp(-2\pi/\sqrt{N_D})`$. Then
```math
L(E_D,1)=2\sum_{n=1}^{2800}\frac{a_n(E_D)}n u^n
                         +\mathcal E,\qquad
             |\mathcal E|\le\frac{4u^{2801}}{1-u}.
```
The error uses $`|a_n(E_D)|\le 2n`$ from the Euler roots and the divisor bound $`d(n)\le2\sqrt n`$. The script counts at good primes directly and uses the Hecke recurrence. It bounds $`\pi`$ by Machin's formula with alternating series, square roots by integer square roots, and $`u`$ by the alternating exponential series. Rounding every power and summand outwards at scale $`10^{24}`$ gives
```math
\begin{aligned}
       2.3770463733&<L(E_{10},1)<2.3770463735,\\
       3.6462226904&<L(E_{17},1)<3.6462226906 .
 \end{aligned}
```
Both curves have rational rank zero by the established analytic-rank-zero theorem for modular elliptic curves. Their rational points are the origin and the three rational points of order two. The arithmetic branch contribution to (7) is exactly
```math
1+\tfrac12(e^{-\pi\log(10)/T}+e^{-\pi\log(17)/T})
```
once both finite positive log heights are included. Thus for the pair $`17,10`$ the first limit in (3) lies strictly in
```math
(1.3038,1.3039),\qquad
       \text{and the second is }\quad
           \frac{V_{17}}{V_{10}}=\frac{\sqrt{170}}{40}.
                                                                    \tag{13}
```
This strict discrepancy uses neither a leading formula nor a finiteness assumption on the Tate–Shafarevich group.

For the arithmetic interpretation, the period integral for the split cubic gives
```math
\Omega_D=\frac{2\pi}
               {\operatorname{AGM}(\sqrt{17D},\sqrt{7D})}
                   =\frac{\Omega_1}{\sqrt D}
                      \qquad (D=1,10,17).
```
Indeed the integral on the component through the origin is the classical complete elliptic integral $`\pi/\operatorname{AGM}(\sqrt{17D},\sqrt{7D})`$, and translation gives an equal second component. The script encloses the arithmetic and geometric iterates to bound the full periods. It verifies that $`16 L(E_D,1)/(c_D\Omega_D)`$ is within $`10^{-9}`$ of one for $`D=10`$ and four for $`D=17`$. If one uses the October 7 low-corank formula in [the sources](../SOURCES.md) as in [`incidence-character-law.md`](incidence-character-law.md), these are the exact orders of the Tate–Shafarevich groups by integrality. The multiplier in (13) is then exactly four.

For the rational and analytic rank-two calculations at $`D=1`$ use §5 of [`cassels-full-two.md`](cassels-full-two.md) and the rational-field part of [`cassels-full-analytic.md`](cassels-full-analytic.md). The second limit of (3) for $`1,10`$ is $`9\sqrt{10}/20`$. Using only the low-rank formula for $`D=10`$, one now has
```math
\boxed{\displaystyle
   \frac{20}{9\sqrt{10}}\lim_{t\to\infty}\mathcal R_{1,10}(t,t)
                      =\frac{C_1}{\Omega_1 R_1}.}                   \tag{14}
```
Determining the right side as $`\#\operatorname{Sha}(E/\mathbb Q)`$ still requires an independent comparison. The two calculations in (3) give separate evaluations of the limits.

The script also verifies (9) through degree eight at eight primes, distinguishes all 16 labels by the primes through $`512`$, and checks the branch and sign bookkeeping on the directions of height at most $`\log 10`$ together with all 64 branch labels. These are finite checks of the constants and the example. No estimate identifying the multiplier in (14) with an integer is used.

## 8. Which changes of normalization survive the ratio?

Suppose the local balancing requirement of §2 is relaxed to
```math
P_+(q)K_+(q)=P_-(q)K_-(q)=H_p(q)
```
at each $`p\notin S`$. Assume $`H_p(0)=1`$, strict positivity on $`[0,1]`$ and $`\|H_p-1\|_1\le C/p`$ in the norm of absolute Taylor coefficients. Both limiting ratios of (3) are unchanged. In particular (18) of the bounded weight note, applied as a common multiplier, cannot produce the discrepancy (13).

Indeed let $`H(z)=\prod_{p\notin S}H_p(p^{-z})`$. At $`z=1/t`$ this is positive, bounded above and below by fixed powers of $`t`$ with constant factors, by the proof of (11). Its Dirichlet coefficients have sum of absolute values through $`x`$ bounded by $`\prod_{p\le x}(1+C/p)\ll (1+\log x)^{C'}`$. Convolution with the partial-sum bound in §3 gives a bound by a fixed power of $`1+\log x`$ for the partial sums of the new series $`H(z)L^S(E_D,1+z)`$ in $`z`$. The cutoff error by partial summation is still smaller than every fixed negative power of $`t`$. Consequently the common multiplier cancels in the first ratio. In (9) the new normalized local factor is $`H_p\mathscr A_p`$. It satisfies the hypotheses of (11) and the volume ratio is unchanged. The absolute bound on the finite coefficient test in §5 changes by at most a fixed power of $`1+\log X`$, so the explicit volume path is preserved too.

There is a limitation to requiring only endpoint balance. Fix one supported label $`D_*`$ and a real $`\alpha`$. At all sufficiently large primes replace $`K_\chi`$ by
```math
\frac{1}{P_\chi(q)}
 \left(1+\frac{\alpha}{p}\chi
          \left(\frac{D_*}{p}\right)
                 F_0(q^{\lfloor\log p\rfloor})\right),\qquad
 F_0(q)=q\exp\!\left(-\frac{1}{\sqrt{1-q}}\right).
                                                                    \tag{15}
```
As proved in §8 of the bounded weight note, $`F_0`$ has summable Taylor coefficients and is flat at one. Thus both multipliers still agree after multiplication by $`P_\chi`$ to every order at one and through Taylor degree $`\lfloor\log p\rfloor-1`$ at zero. Their new normalized pair factor in (9) still differs from one by $`O(1/p)`$ in the coefficient norm, since the two reciprocals $`1/P_\chi`$ have bounded norms for large primes. It is positive on the real interval when the starting prime is large enough. The volume ratio remains unchanged by (10) and (11).

In the rational-point calculation of §3, however, the additional sign is now the quadratic character of $`DD_*`$. On the selected twist $`D=D_*`$, (19) of the bounded weight note multiplies $`A_D`$ by
```math
\exp\left(\frac{\alpha}{2}
                            \int_0^\infty F_0(e^{-u})\frac{du}{u}\right).
```
On every other supported twist the multiplier tends to one. Indeed for a nonprincipal fixed character $`\psi`$, the series $`\sum_p\psi(p)/p`$ converges by the prime number theorem in progressions, and
$`F_0(\exp(-\lfloor\log p\rfloor\log p/t))`$
tends to zero at each prime with uniformly bounded total variation in prime order. This follows from the integrability of the derivative of $`u\mapsto F_0(e^{-u})`$. Partial summation bounds the weighted tail by a constant times the largest unweighted tail, and the higher logarithmic terms tend to zero by absolute domination. The cutoff argument for $`H`$ applies separately to each twist here. Therefore arbitrary positive changes of an individual answer are compatible with complete endpoint agreement. The full formal two-class balance rules out (15) for nonzero $`\alpha`$.
