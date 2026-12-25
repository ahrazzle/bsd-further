# One finite Fourier table for points and the reciprocal Euler factor

Let $`C`$ have genus one and a complete embedding of degree $`m\ge5`$. At a good prime use $`n,a_p,\lambda,\sigma,\tau,\eta,V,T,B,N,I,J`$ and the Fourier convention of [`incidence-character-contact.md`](incidence-character-contact.md). Write $`a=m-2`$. We construct a rational function $`h_p`$ on the finite vector space $`V`$ of sections, constant on nonzero scalar multiples, with
```math
\boxed{\displaystyle
 A_p(v):=\widehat h_p(v)=
 \begin{cases}
    -a_p & v=0,\\
     1 & v\ne0,\ [v]\in C(\mathbb F_p),\\
     O_m(p^{-1/2}) & v\ne0,\ [v]\notin C(\mathbb F_p).
 \end{cases}}                                                      \tag{1}
```
The values on the first two rows are exact, including at small good primes. For $`p>16m^4`$ the last bound holds with constant $`256m^2`$. The table is calculated on *sections*, without an input list of exceptional Fourier directions.

## 1. Centering and normalization

For a rational $`P`$ put
```math
g_P=\#\{Y:aP+2Y=T\},\qquad \bar g=J/n .
```
Equivalently $`g_P`$ counts the double members of the residual pencil. It lies between zero and four. Define $`\eta_g`$ to be zero where $`\eta=0`$ and $`g_P`$ at a nonzero section with contact at $`P`$. Put
```math
\begin{aligned}
     F&=\lambda-\frac{\eta_g}{p}+\frac{\bar g\,\eta}{p(p+1)},\\
     K&=a_p^2-1+\frac{p(n-1)\bar g}{p+1},\\
     h_p(s)&=\frac{F(s)+K(\mathbf1_{s=0}-p^{-m})}{(p-1)n}.
 \end{aligned}                                                      \tag{2}
```
The counts $`n`$ and $`a_p`$ here can themselves be read from the zero-frequency table (3) of the contact note. The additional term with $`K`$ has sum zero on $`V`$ and shifts every nonzero coefficient by the same amount before division.

Indeed $`\widehat{\eta_g}(v)=p^2\sum_{P:v|_{S_P}=0}g_P-J`$. The last two terms of $`F`$ have sum $`-(p-1)J`$, canceling the sum of $`\tau`$ in $`\lambda=\sigma+\tau`$. This gives $`A_p(0)=-a_p`$.

For evaluation at $`R`$ put $`b_R=\#\{P:aP=T-2R\}`$, $`\delta_R=\mathbf1_{mR=T}`$. Then $`I(v)=g_R+b_R-\delta_R`$. Using (2) and (4) of the contact note gives
```math
\begin{aligned}
 \widehat\lambda(v)
    &=p(3n-2+g_R)-p^2-n(n-1)-J,\\
 \widehat F(v)
    &=p^2-(p-1)a_p-a_p^2+\frac{p(1-n)\bar g}{p+1}.
 \end{aligned}
```
All dependence on $`R`$ has canceled. Adding $`K`$ gives $`(p-1)n`$, as claimed.

For clarity, here are generous numerical bounds for the remaining case $`p>16m^4`$. Let $`H_v`$ be the integral horizontal curve of the contact note. From normalization, Hasse–Weil and the genus bound there,
```math
|\#H_v(\mathbb F_p)-n|
     \le 2(2+am)\sqrt p+2(1+am).
```
Writing $`N(v)=B(v)n+\#H_v(\mathbb F_p)-e`$ with $`0\le e\le2B(v)`$, we have
```math
\widehat\sigma(v)=p(\#H_v(\mathbb F_p)-n)
                 +n a_p+pB(v)(1-a_p)-pe.
```
Since $`B(v)\le a(a+1)`$, $`n\le4p`$ and $`|a_p|\le2\sqrt p`$, its magnitude is at most $`20m^2p^{3/2}`$. Also $`|\widehat\tau(v)|\le 2amp+16p`$ and $`|K|\le 21p`$. The two corrections in $`F`$ have transforms bounded in sum by $`8m^2p+32`$, using $`g_P,\bar g\le4`$ and (2) of the contact note. As $`(p-1)n\ge p^2/4`$, these estimates prove the explicit bound in (1).

## 2. A series on the integral dual

Return to $`C/\mathbb Q`$, with integral coordinates for the chosen embedding. Take a finite set of primes $`S`$ outside which these data and the complete system reduce well. Write $`E`$ for the Jacobian. Use
```math
A_{p^2}(v)=p\,\mathbf1_{p^2\mid v},\qquad
      A_{p^e}(v)=0\quad(e\ge3)
```
for $`p\notin S`$, with divisibility in all coordinates. The first of these is the transform of the constant $`p^{1-2m}`$ on sections modulo $`p^2`$. Set the coefficients to zero at integers divisible by primes in $`S`$, and extend multiplicatively with $`A_1=1`$. The product agrees with the Fourier transform modulo $`q`$ of the product of the corresponding functions on sections under the Chinese remainder theorem. The unit factors in the additive characters have no effect since the local functions are scalar invariant.

For $`\Re s>3/2`$ set $`D(v,s)=\sum_{q\ge1}A_q(v)q^{-s}`$. Superscripts $`(S)`$ delete Euler factors. Then
```math
\begin{aligned}
                 D(0,s)&=L^{(S)}(E,s)^{-1},\\
                 D(v,s)&=\frac{\zeta^{(S)}(s)}{\zeta^{(S)}(2s)}
                 &&\text{for primitive }v,\ [v]\in C(\mathbb Q).
 \end{aligned}                                                       \tag{3}
```
For every other primitive $`v`$ the series converges absolutely in $`\Re s>1/2`$. These statements follow by multiplying the factors $`1-a_pp^{-s}+p^{1-2s}`$ at zero and $`1+p^{-s}`$ on the curve. Off the curve a nonzero integral value of a defining equation excludes membership at all but finitely many primes, so (1) applies. Equations can be taken integral with good reductions outside $`S`$ by enlarging it. At the origin the continuation in (3) is meromorphic. This calculation uses no zero-location hypothesis.

Thus the *same* series gives the inverse elliptic function at the origin and has a simple pole at $`s=1`$ with constant positive residue at exactly the projective rational points among primitive directions. We obtain the latter conclusion without classifying number fields varying with the direction.

## 3. A finite estimate

Let $`G_1,\ldots,G_d`$ be integral homogeneous equations cutting out $`C`$, vanishing on its good fibers outside $`S`$. For integral $`v`$ set
```math
M(v)=\max(1,|G_1(v)|,\ldots,|G_d(v)|).
```
For a square-free $`q`$ with every prime factor outside $`S`$ and above $`(256m^2)^4`$, one has for **every primitive vector**
```math
\left|A_q(v)-\mathbf1_{[v]\in C(\mathbb Q)}\right|
                                  \le \left(\frac{M(v)}q\right)^{1/4}.     \tag{4}
```
In fact on the curve the error is zero. Otherwise take an equation with $`G_i(v)\ne0`$. At primes not dividing this value, (1) gives $`|A_p(v)|\le p^{-1/4}`$. At primes dividing it one still has $`|A_p(v)|\le1`$, proving (4) by multiplication. No implicit constant depends on the model. The estimate also applies to a single prime.

For fixed $`C,m,S`$ there is a shorter average if constants depending on the model are allowed. For $`X`$ large let $`Q_S(X)`$ count square-free integers through $`X`$ prime to $`S`$. Then for any $`\epsilon>0`$
```math
\frac{\sum_{q\le X}A_q(v)}{Q_S(X)}
       =\mathbf1_{[v]\in C(\mathbb Q)}
                        +O_{C,m,S,\epsilon}(X^{-1/2+\epsilon}
                                              M(v)^\epsilon)          \tag{5}
```
uniformly on primitive vectors. Indeed $`Q_S(X)\gg_S X`$ by square-free inclusion-exclusion. Off the curve estimate the absolute series at $`1/2+\epsilon`$. Outside the primes dividing the chosen nonzero $`G_i(v)`$, (1) gives a bounded Euler product after a fixed finite set is removed. The remaining factors at large primes are at most $`1+p^{-1/2-\epsilon}`$, whose product over primes dividing $`G_i(v)`$ is $`O_\epsilon(M(v)^\epsilon)`$. Multiplying by $`X^{1/2+\epsilon}`$ proves (5).

The checks in [`incidence-character-dual.py`](../checks/incidence-character-dual.py) verify the normalization and the products. The application of (4) to all Selmer classes at varying levels is in [`incidence-character-diagonal.md`](incidence-character-diagonal.md). The pole calculation (3) alone supplies no comparison of the leading coefficient with a group order.
