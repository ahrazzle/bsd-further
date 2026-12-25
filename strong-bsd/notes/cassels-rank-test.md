# A single twist limit testing both ranks, finiteness and the leading term

Proof attempt. Let $`A/\mathbb Q`$ be any elliptic curve. This version of [`cassels-same-twist.md`](cassels-same-twist.md) assumes **neither equality of ranks nor finiteness of Sha on the original curve**. A signed test on the family variable in odd sign removes the derivative correction. The rate in the same average distinguishes the two possible directions of rank discrepancy. There is no uniformity hypothesis for higher Cassels–Tate pairings. The analytic hypotheses are the progression and symmetric-square inputs of [`cassels-divisors.md`](cassels-divisors.md) §§2–3. For arithmetic masses on twists the additional inputs are the exact low analytic rank formulas on those twists as specified in §2 below. These hypotheses and the calculation here await review.

## 1. Fixing a divisor

Take $`H=24N_A`$ with $`N_A`$ the conductor. Use $`u=\#A(\mathbb Q)[2]`$ and
```math
k(n)=\sum_{p\mid n}\dim A(\mathbb F_p)[2],\qquad
       K_n=\mathbb Q(\sqrt n),\qquad
       \bar S_N(E/F)=\#\operatorname{Sel}_N(E/F)/\# E(F)[N].
```
Fix any squarefree $`D>1,\ D\equiv1\bmod H`$ passing the single test
```math
\bar S_2(A/K_D)=2^{k(D)}/u^2 .                      \tag{1}
```
Such $`D`$ exist. Indeed for each nonzero class of the original two-Selmer group choose a different good prime away from $`H`$ at which the class is nonzero. This is possible by the translation argument of [`cassels-same-twist.md`](cassels-same-twist.md) §4, for every mod-two image. Complete their product to $`1\bmod H`$ with one more prime by Dirichlet's theorem. At the chosen primes the old and twisted local conditions are transverse. Hence $`U_1(D)=0`$, which implies (1) by the count of that note. Conversely (1) forces $`U_1(D)=0`$ since the extra factor in the count is $`|U_1|\,|C_1|`$. Thus a search for $`D`$ needs no list of the original Selmer classes.

For every squarefree $`n\equiv1\bmod H`$ divisible by $`D`$ one has $`U_1(n)\subset U_1(D)`$. This follows from the same transversality at primes of $`D`$ and equality of old and $`D`$-twisted conditions elsewhere. Consequently for every $`N\ge1`$
```math
b_N(n):=\frac{\bar S_2(A/K_n)\bar S_N(A_n)}{\bar S_{2N}(A/K_n)}
        =\frac{1}{N^\rho H_N},\qquad
 \rho=\operatorname{rank}A(\mathbb Q),\quad H_N=\#\mathrm{Ш}(A)[N].        \tag{2}
```
Only the expression before the equality is used to define the test. One can substitute $`2^{k(n)}/u^2`$ for the first factor.

## 2. The sum

Put $`e=0`$ for positive root number of $`A`$, $`e=1`$ for negative. Fix $`0<\gamma<1/14`$ and $`T=\gamma\log Y`$. Take a nonnegative smooth $`\Phi`$ of integral one supported in $`(1,2)`$, and set
```math
\Phi_0(u)=\Phi(u),\qquad \Phi_1(u)=-\frac{d}{du}(u\Phi(u)).
```
The odd-sign test is signed. Take nonnegative smooth $`\eta`$ supported in $`(-1,1)`$, equal to one near zero, and use $`w(x)=e^{-x}\eta(x)`$.

Use the full period $`\Omega_E`$, Tamagawa product $`P_E`$, full logarithmic canonical $`x`$-height $`h`$, corresponding regulator $`R_E`$, and torsion order $`t_E`$. The sum uses positive squarefree $`n\equiv1\bmod H,\ D\mid n`$. Give $`n`$ mass
```math
v_Y(n)=\frac{H\Phi_e(n/Y)}{2Y}
 \frac{P_{A_n}R_{A_n}\#\mathrm{Ш}(A_n)}{t_{A_n}^2\sqrt n}
```
if $`A_n`$ has analytic rank $`e`$ and zero mass otherwise. We assume on this low analytic rank set the rank, finiteness and leading term assertions on $`A_n`$. As in the divisors note this is exactly the mass with the last fraction replaced by $`L^{(e)}(A_n,1)/\Omega_A`$. With that analytic definition the low-rank assumptions are unnecessary. The displayed arithmetic version still uses an analytic rank selector. A purely arithmetic selector by rank $`e`$ and finite Sha requires the additional corresponding converse on these twists.

Let $`b_p=1-1/p`$,
```math
W(D)=\prod_{p\mid D}\frac{p L_p(A,1)}{b_p},
     \qquad L_p(A,1)=p/\#A(\mathbb F_p).
```
Use multiplicative $`f_{n,D}(l)`$ with local polynomial 1 at $`p\mid HD`$, and elsewhere
```math
1+\frac{\chi_n(p)}{b_p}y+
          \left(\frac{\chi_n(p)^2}{b_p}-1\right)y^2,
                       \qquad \chi_n=(n/\cdot).
```
Set
```math
B_N(Y)=\frac{W(D)}{P_A}
 \sum_n v_Y(n)b_N(n)\sum_l f_{n,D}(l)
       \sum_{P,Q\in A(\mathbb Q)}
       w\!\left(\frac{\log l+\pi h(P)/N^2+\pi h(Q)}{T}\right).      \tag{3}
```
All sums are finite. They use no value of either original rank, its leading coefficient, regulator or Sha order as a scalar input. Counting the rational points in practice can of course require the Mordell–Weil group.

For large $`Y`$ take $`N(Y)`$ to be the largest factorial at most $`(\log\log Y)^{1/8}`$. Under the inputs specified above,
```math
\boxed{\displaystyle
    \lim_{Y\to\infty} B_{N(Y)}(Y)=1
       \ \Longleftrightarrow\
    \text{rank equality, finite Sha and the exact BSD leading term for } A .
       }                                                          \tag{4}
```
The slow level in (4) is needed in the proof for arbitrary rank discrepancy. Under equal ranks any nested sequence exhausting all divisibility levels suffices.

## 3. The expansion before varying the Selmer level

Write $`m=\operatorname{ord}_{s=1} L(A,s)`$, $`C=L^{(m)}(A,1)/m!`$ and $`k=\rho-m`$. Here $`m`$ is analytic order, independent of the usage for binary dimension in other notes. Put
```math
I_j=\begin{cases}
      1 & j\le0,\\
      \displaystyle\int_0^\infty\frac{x^{j-1}}{(j-1)!}w(x)\,dx & j\ge1 ,
 \end{cases}\qquad
 \mathcal C=\frac{C t_A^2}{\Omega_A R_A P_A}.
```
Uniformly in $`N`$, for **all** integer discrepancies $`k`$ of the fixed curve,
```math
\boxed{\displaystyle H_N B_N(Y)=
             \mathcal C I_k T^k\left(1+O(1/T)\right).}             \tag{5}
```
Here $`I_k>0`$ for every $`k`$. The positive moments come from the integral, the others from the derivatives of $`w`$ at zero.

The reason for $`\Phi_1`$ is the identity
```math
\int_0^\infty \Phi_e(u)u^s\,du
                  =s^e\int_0^\infty \Phi(u)u^s\,du .
```
Indeed (3) of [`cassels-divisors.md`](cassels-divisors.md) works for the fixed squarefree $`D`$ prime to $`H`$, with signed smooth progression test and no Frobenius condition. In our normalization the Mellin factor $`s^e`$ cancels the extra pole **before the residue is taken**. Explicitly, with $`M_D`$ defined using the original $`\Phi`$ and $`a_D`$ as there, the model for $`\sum_n v_Y(n) f_{n,D}(l)`$ is
```math
\frac1{\Omega_A}\operatorname{Res}_{s=0}
            \frac{Y^s s^e M_D(s)a_D(s,l)}{s^{1+e}}
       =\frac{M_D(0)a_D(0,l)}{\Omega_A}.
```
This is why there is no division by $`(\log Y)^e`$ in the mass. The local factors are unchanged. By (2) the error in $`H_N B_N(Y)`$ is
```math
O_\epsilon(T^\rho Y^{-1/6+\epsilon}e^{(7/3+\epsilon)T})
```
by the uniform bound on the number of point pairs after dividing by $`N^\rho`$. This saves a power for the indicated width.

In the notation of (4) of the divisors note, $`G_D(0,z)=L(A,1+z)J_D(0,z)`$ with $`J_D(0,0)=1`$. This uses no rank condition. Likewise the theta estimate of [`cassels-double-mean.md`](cassels-double-mean.md) (3) uses only the lattice rank $`\rho`$. Use the shift, tail and Poisson bounds of the divisors note §4. For $`H_N B_N(Y)`$ they leave the Laurent expansion at $`z=v/T`$ of
```math
\frac{t_A^2}{\Omega_A R_A P_A}
                      \frac{G_D(0,z)}{z^\rho}
```
integrated against $`\widetilde w(v)\,dv/(2\pi i)`$ on $`\Re v=1`$ with $`\widetilde w(v)=\int_{\mathbb R}w(x)e^{vx}dx`$. For any fixed precision $`O_J(T^{-J})`$, truncate first at $`|v|\le T^{1/4}`$, expand to sufficient order in the fixed disc and extend each term back to the full line by rapid decay. Each $`z^{-j}`$ for $`j>0`$ gives $`T^j I_j`$ by inversion, using the Laplace representation of $`v^{-j}`$. For $`j\le0`$ it gives $`T^j(-1)^{-j} w^{(-j)}(0)=T^j`$. The Laurent series begins with $`\mathcal C z^{-k}`$, which proves (5).

In the equal rank case one can instead take $`w=\eta`$. Then all strictly positive powers of $`z`$ have zero moment and (5) has error $`O_J(T^{-J})`$ for every $`J`$. The exponential in the main choice retains the signal when $`m>\rho`$.

## 4. Why Sha growth cannot hide a rank discrepancy

The elementary upper bound needed here is
```math
\log H_N \ll_A N^4(\log(2N))^2.                      \tag{6}
```
For $`N>1`$ take $`L=\mathbb Q(A[N])`$, of degree $`d\le N^4`$, containing $`\mu_N`$. Let $`S`$ consist of infinity and the primes dividing $`N N_A`$. The extension and Selmer cocycles are unramified off $`S`$ by good reduction. Inflation–restriction bounds the kernel of restriction by $`N^{2d}`$ by counting functions on the Galois group. Over $`L`$ the coefficients identify with two copies of $`\mu_N`$. A Kummer class unramified off $`S_L`$ has valuations divisible by $`N`$ there, so there are at most $`h_L N^{O(d(1+|S|))}`$ possibilities per copy by the class group and the $`S_L`$-unit theorem.

For completeness, the local different bound $`v_p(\operatorname{disc} L)\le d(1+v_p(d))`$ uses Galoisness. Over the maximal unramified subfield of a completion take an Eisenstein generator of ramification degree $`e_p`$. In its polynomial derivative the nonzero terms have distinct valuations modulo $`e_p`$, and the leading term has valuation $`e_p-1+e_p v_p(e_p)`$ in the uniformizer normalization. Sum the bound over primes above $`p`$, using $`e_p\mid d`$. Hence $`\log|\operatorname{disc} L|\ll_A d\log(2N)`$. Minkowski supplies class representatives of norm at most $`2^d|\operatorname{disc} L|^{1/2}`$, and counting ideals by $`\zeta_L(2)\le\zeta(2)^d`$ gives $`\log h_L\ll_A d\log(2N)`$. These estimates and the Selmer surjection to $`\mathrm{Ш}[N]`$ give (6).

For the factorial level in (4), (6) gives $`H_N=T^{o(1)}`$. Thus if $`k>0`$ the magnitude in (5) diverges even after division by $`H_N`$, and if $`k<0`$ the result tends to zero. For $`k=0`$ the limit is zero for infinite Sha by exhaustion, or $`\mathcal C/\#\mathrm{Ш}(A)`$ for finite Sha. This proves (4).

## 5. Distinguishing analytic excess from infinite Sha

Use the exponential choice in §2. Even with no bound on the level $`N=N(Y)`$, compare two family sizes at the **same** level. Then
```math
\frac{B_N(Y^2)}{B_N(Y)}
                    =2^{\rho-m}(1+O(1/\log Y)).                    \tag{7}
```
This follows from (5) and cancellation of $`H_N`$. In particular the denominator is eventually nonzero uniformly in $`N`$. The test (7) determines the signed discrepancy even when the original Sha is infinite. After determining $`k`$, the limit of $`T^{-k}B_N(Y)`$ on any nested cofinal levels is nonzero exactly for finite Sha. Its value then equals $`\mathcal C I_k/\#\mathrm{Ш}(A)`$. Thus (7) and this rescaling separate the assertions in (4), even though a zero in (4) alone need not distinguish their failures.

The independent arithmetic evaluation of (3) remains open. In particular (2) shows exactly why replacing the quadratic-field counts by their isogeny calculation reproduces the unknown normalization. The estimate (6) controls the possible growth of that normalization without evaluating it.
