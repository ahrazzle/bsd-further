# The first mixed angular coefficient and increasing finite norms

Continue [`incidence-reflected-limit.md`](incidence-reflected-limit.md), called the reflected limit. Use the same model, good odd primes and finite omitted set $`S`$. Let $`K_u`$ be the reflected density of (1) there, normalized to have angular integral one, and $`K_{1,u},K_{2,u}`$ its two marginal densities. All $`L^2`$ statements below use product angular probability.

**Results.** The genuine two-column contribution has a sharp order of vanishing,
```math
K_u-K_{1,u}-K_{2,u}+1=u^2\,\mathcal C+o_{L^2}(u^2)
                      \quad (u\downarrow0),\qquad \mathcal C\ne0.    \tag{1}
```
The limiting kernel is specified in (9) below. It is obtained from the incidence probabilities by separate angular multipliers in the two directions. In particular the nonnegative square of one quarter of the left side has ambient integral asymptotic to $`u^4\|\mathcal C\|_2^2/16`$. On every rational pair with $`F\Delta_1\Delta_2\ne0`$ the same square tends to the indicator that both fibers split, by §8 of the reflected limit.

From $`\mathcal C`$ alone one obtains strictly increasing finite squared norms at each ordinary prime, with limit $`L_p(E,1)`$. Three consecutive levels already determine that limit exactly by (14). The associated Euler products have a three-order shift at the first level, and for every level from the second onward they have the exact analytic rank. Their ratios of leading coefficients to the true coefficient increase to one. These statements refer to continuation from absolute convergence. The remaining arithmetic comparison is specified in §6.

## 1. Reflected scalar formulas

Use [`incidence-height-law.md`](incidence-height-law.md), called the height law, and retain $`t=p^{-u}`$, $`q=t^2`$, $`\lambda=1/p`$, $`\gamma=1/(1+\lambda)`$,
```math
F_p(X)=1-\lambda a_p X+\lambda X^2,\qquad
           \omega=\gamma^2 F_p(1).
```
The parameters of the reflected density are
```math
A'=B'=t^2/\lambda,\qquad C'=\lambda/t,\qquad z=w'=t/\sqrt\lambda .
```
Write $`(f',a',a',c')`$ for the reflected four-vector, and $`f_0`$ for the original double angular mean at $`A=B=\lambda,\ C=t/\lambda`$. In the notation (2)–(3) of the height law put $`Q=Q_n=q^n`$,
```math
B_n=Q_n(1+\lambda)^2/(1+\lambda Q_n)^2,\qquad
       M=f'/f_0,\qquad \xi=c'/f',\qquad \eta=(a'-c')/f'.
```
Use its expectation $`\mathbb E`$ and scalar recursion $`e_n`$. Then
```math
\begin{split}
 M&=\mathbb E\left[B_n+2(1-B_n)e_n+
                         (1-B_n)^2 e_n^2/B_n\right],\\
 \omega M\xi&=\mathbb E\left[(1-B_n)e_n^2/B_n\right],\\
 \omega M\eta&=\mathbb E\left[(1-B_n)e_n(1-e_n)\right].
 \end{split}                                                       \tag{2}
```
Indeed use (3) of [`incidence-diagonal.md`](incidence-diagonal.md). The common radial denominators are unchanged since
$`\mathcal D(\sqrt\lambda)=\mathcal D(t/\sqrt\lambda)=(\lambda^2,q;q)_\infty`$. If $`P_n`$ denotes the symmetric polynomial there and $`\beta_n=B_n^{-1/2}`$, the ratio at the two arguments is
```math
\frac{P_n(t/\sqrt\lambda)}{P_n(\sqrt\lambda)}
 =\frac{P_n(\sqrt\lambda/t)}{P_n(\sqrt\lambda)}
 =\beta_n^{-1}+(\beta_n-\beta_n^{-1})e_n
```
by the calculation of $`r_n`$ preceding (3) of the height law. Thus the reflected $`H_n`$ of the diagonal note divided by $`P_n(\sqrt\lambda)`$ is $`-(\beta_n^2-1)e_n`$. Substitution gives (2) including the initial $`n=0`$ term, which contributes only to $`M`$.

## 2. Two limits at a prime

For $`0<u\le u_0\le1/16`$, put $`\varepsilon=1-t`$. The following estimates are uniform in the ordinary prime,
```math
0\le\eta\ll\lambda t\varepsilon,\qquad
          0\le\xi\ll\lambda^2\varepsilon^2/t .                      \tag{3}
```
For a fixed prime the limits are
```math
\frac{\eta}{\varepsilon}\longrightarrow
        \frac{2\lambda(1+\lambda)}{(1-\lambda)F_p(1)},\qquad
  \frac{\xi}{\varepsilon^2}\longrightarrow
        \frac{4\lambda^2}{(1-\lambda)^2 F_p(1)} .                   \tag{4}
```

To prove these assertions use $`\mu=\mathbb E Q`$ and reweight the probability by $`Q/\mu`$, denoting the new expectation by $`\mathbb E_*`$. Put $`\psi_n=e_n/(\varepsilon Q_n)`$. At $`P=Q_{n-1},Q=Q_n`$ the recursion becomes
```math
\psi_n=
   \frac{\lambda(1+\lambda)(1+t)}{q(1-\lambda^2 Q)(1+\lambda P)}
  +\frac{\lambda(1+\lambda Q)(1-P)}{q(1-\lambda^2 Q)(1+\lambda P)}
                                                       \psi_{n-1}.
```
The coefficient of $`\psi_{n-1}`$ is bounded by
$`\lambda/(q(1-\lambda^2))\le\lambda^{7/8}/(1-\lambda^2)<1/2`$
at $`\lambda\le1/3`$, since $`q\ge\lambda^{1/8}`$. Thus $`\psi_n\ll\lambda/q`$. Also $`M\ge\mu`$ by (2) and $`B_n\ge Q`$. Equation (7) of the height law, or its shifted-weight recursion, gives
```math
\mathbb E[(1-Q)Q]=tq\mathbb E[Q\mathcal A(Q)]\ll tq\mu.
```
Here $`\mathcal A`$ is the rational function in (2) there, bounded uniformly by Hasse's bound. Use $`1-B_n\le1-Q`$ and the estimate for $`\psi_n`$ in the last two lines of (2) to obtain (3).

At fixed $`p`$, (12) of the height law gives $`\mathbb E_*Q=O_p(\varepsilon)`$, so $`Q\to0`$ in probability for the reweighted law. In particular $`n\to\infty`$ in that probability. For any fixed number of steps backwards, all the corresponding $`Q_{n-j}`$ tend to zero in probability as well. The uniform contraction in the recursion and then arbitrarily many fixed steps give
```math
\psi_n\longrightarrow \frac{2\lambda(1+\lambda)}{1-\lambda}
```
in the reweighted probability and in every finite moment. Dividing the first line of (2) by $`\mu`$ now gives $`M/\mu\to(1+\lambda)^2`$. After dividing the last lines by $`\mu\varepsilon^2,\mu\varepsilon`$, respectively, their right sides tend to $`4\lambda^2/(1-\lambda)^2`$ and $`2\lambda(1+\lambda)/(1-\lambda)`$. This proves (4).

## 3. Projecting the incidence probability

At one prime let $`\Delta_r`$ be the orthogonal difference of angular averages at depths $`r,r-1`$ for $`r\ge1`$, and $`\Delta_0`$ the constant projection. Use $`\Delta_{rs}`$ for their tensor product. For $`m\ge\max(1,r,s)`$ write
```math
J_{rs}=p^m\Delta_{rs}\mathbf1_{v_p(F)\ge m},\qquad
 \Pi_{p,rs}=J_{rs}/\omega .
```
They are independent of $`m`$ by smooth lifting. The latter functions are the projections of the incidence probability, since the probability of the indicated tube is $`\omega p^{-m}`$. Define multipliers
```math
h_{p,r}=\frac{2p^{-r}\log p}{1-p^{-2}}\quad(r\ge1).
```
For $`K_{p,u}`$ of (1) of the reflected limit, (3)–(6) of [`incidence-four.md`](incidence-four.md) give, for $`r\ge s`$ and $`r\ge1`$,
```math
\Delta_{rs}K_{p,u}
     =(\lambda^2/t)^{r-1}
             \bigl(\xi+\eta d_{rs}(B')\bigr) J_{rs}.              \tag{5}
```
Here set $`d_{rr}=0`$, $`d_{10}=1`$, and use
```math
\begin{split}
 d_{r0}(B')&=\gamma\left(1+(1-\lambda)
                   \sum_{j=1}^{r-2}(B')^j+(B')^{r-1}\right)
                                                   \qquad(r\ge2),\\
 d_{rs}(B')&=\gamma(1-t^2)\sum_{j=0}^{r-s-1}(B')^j
                                                   \qquad(r>s>0).
 \end{split}
```
For $`s>r`$ exchange the directions. The diagonal series is convergent here by its geometric ratio $`t^3<1`$, since $`t/\sqrt\lambda>1`$. The reflected kernel is continuous at incidence by the level estimate in §2 of the reflected limit.

In (5), $`d_{r0}(1/\lambda)=\lambda^{1-r}`$. For $`r>s>0`$ use
```math
\lim_{t\uparrow1}\frac{d_{rs}(B')}{1-t}
    =\frac{2\gamma\lambda}{1-\lambda}
                               \bigl(\lambda^{-(r-s)}-1\bigr).
```
Consequently the two constants in (4) combine exactly to give
```math
\begin{split}
     u^{-1}\Delta_{r0}K_{p,u}&\longrightarrow h_{p,r}\Pi_{p,r0},\\
     u^{-1}\Delta_{0s}K_{p,u}&\longrightarrow h_{p,s}\Pi_{p,0s},\\
     u^{-2}\Delta_{rs}K_{p,u}&\longrightarrow
                                   h_{p,r}h_{p,s}\Pi_{p,rs}
                                      \qquad(r,s\ge1).
 \end{split}                                                       \tag{6}
```
For example for $`r\ge s\ge1`$, the limiting coefficient of $`J_{rs}`$ after division by $`\varepsilon^2`$ is
$`4\lambda^{r+s}/((1-\lambda)^2F_p(1))`$.
Multiplication by $`\omega`$ and the limit of $`\varepsilon^2/u^2`$ give the last multiplier in (6).

These limits hold in the squared sum of the respective $`L^2`$ norms over all primes and all the indicated levels. To verify the domination, (3) and the geometric sums in (5) bound the coefficients of $`J_{rs}`$ by
```math
\begin{cases}
 O(\varepsilon(\lambda t)^r),&r\ge1,\ s=0,\\
 O(\varepsilon^2\lambda^{r+s}t^{\,r-2s}),&r\ge s\ge1 .
 \end{cases}
```
In the second inequality use $`(\lambda/t^2)^{r-s}\le1`$ for the $`\xi`$ term. Since $`t^{\,r-2s}\le\lambda^{-s/16}`$, the bound is uniform after this replacement. By contraction of projections
$`\|J_{rs}\|_2^2\le\omega p^{\max(r,s)}`$ at nonconstant levels. At $`(1,0)`$ and $`(0,1)`$ one has the stronger absolute bound $`O(1)`$ since there are at most two points per fiber modulo $`p`$. Hence, writing $`A_{p,u},B_{p,u},C_{p,u}`$ for the nonconstant first marginal, nonconstant second marginal and mixed part respectively,
```math
\begin{split}
 K_{p,u}&=1+A_{p,u}+B_{p,u}+C_{p,u},\\
 \|A_{p,u}\|_2^2+\|B_{p,u}\|_2^2&\ll\varepsilon^2 p^{-2},\qquad
 \|C_{p,u}\|_2^2\ll\varepsilon^4 p^{-23/8}.                         \tag{7}
 \end{split}
```
Use $`\varepsilon\le u\log p`$ to conclude.

## 4. The mixed limit over all primes

Define the local limits by
```math
\mathcal A_p=\sum_{r\ge1}h_{p,r}\Pi_{p,r0},\qquad
 \mathcal B_p=\sum_{s\ge1}h_{p,s}\Pi_{p,0s},\qquad
 \mathcal C_p=\sum_{r,s\ge1}h_{p,r}h_{p,s}\Pi_{p,rs}.              \tag{8}
```
The limiting density kernel of (1) is
```math
\boxed{\displaystyle
 \mathcal C=\sum_{p\notin S}\mathcal C_p
         +\sum_{\substack{p,l\notin S\\p\ne l}}\mathcal A_p\mathcal B_l ,
 \qquad
 \|\mathcal C\|_2^2=\sum_{p\notin S}\|\mathcal C_p\|_2^2+
           \sum_{\substack{p,l\notin S\\p\ne l}}
                          \|\mathcal A_p\|_2^2\|\mathcal B_l\|_2^2 .} \tag{9}
```
Products of functions at distinct primes refer to their pullbacks to the full angular space. Indeed expanding the independent finite products of (7) gives mutually orthogonal terms indexed by the choices of the local subspace at each prime. The two marginal subtractions remove the choices not involving both columns. Assign degrees one to $`A_{p,u},B_{p,u}`$ and two to $`C_{p,u}`$. The squared norm at degrees at least three is $`O(u^6)`$ by (7). For example it is bounded by the terms of degree at least three evaluated at $`x=u^2`$ in a convergent positive product
```math
\prod_p\bigl(1+C x p^{-2}\log^2p+C x^2 p^{-23/8}\log^4p\bigr)
```
with a sufficiently large fixed $`C`$. The terms of degree two converge after scaling by (6)–(7), giving (9) and proving (1). The same reasoning gives exact monotonicity of the finite-product mixed squared norm under inclusion of primes for every such fixed $`u`$.

The local first mixed level never vanishes. Otherwise the incidence matrix over $`\mathbb F_p`$ would be a sum of a row function and a column function. For a matrix of zeros and ones this forces identical rows or identical columns. Indeed if two rows differ their difference is a nonzero constant, making both rows constant and hence all rows constant. This contradicts the existence of at least one incident pair and at most two entries equal to one in any row or column, since $`p+1>2`$. This also proves $`\mathcal C\ne0`$.

## 5. Increasing finite norms recover each Euler factor

Consider the part of $`\mathcal C`$ depending on just the two columns at $`p`$, obtained by averaging all other primes. It is $`\mathcal C_p`$ of (9). For $`m\ge1`$ define
```math
L_{p,m}=
    \frac{p^{-m}}{(1+p^{-1})^2}
        \sum_{r,s=1}^{m}
        \frac{\|\Delta_{rs}\mathcal C_p\|_2^2}{h_{p,r}^2 h_{p,s}^2}.
                                                                    \tag{10}
```
This uses squared $`L^2`$ norms of finite kernels, equivalently squared Hilbert–Schmidt norms with the specified probability convention. Both $`h_{p,r}`$ and the outside prefactor are independent of the curve.

Write $`k_m=(p+1)p^{m-1}`$ for the number of directions modulo $`p^m`$ and $`n_m=n_1p^{m-1}`$ for the number of incident pairs there. Put $`b=n_1/k_1`$. Let $`U_m,V_m`$ be the sums of squared row and column counts in the incidence matrix modulo $`p^m`$. The normalized incidence density on the finite product is $`k_m^2/n_m`$ times that matrix and has squared norm $`k_m^2/n_m`$. Its first marginal has squared norm $`k_m U_m/n_m^2`$ and its second $`k_m V_m/n_m^2`$. Subtract both and add the squared constant term one. By (6)–(10),
```math
\boxed{\displaystyle
 L_{p,m}=L_p(E,1)\,B_m,\qquad
 B_m=1-\frac{U_m+V_m}{n_m k_m}+\frac{n_m}{k_m^2}.}                  \tag{11}
```
The normalization here follows from
$`p^{-m}k_m^2/((1+p^{-1})^2 n_m)=p/n_1=L_p(E,1)`$.

**Strict monotonicity.** Each incidence pair has $`p`$ lifts one level higher. The squared row count sum therefore satisfies $`U_{m+1}\le p^2 U_m`$, since the $`p`$ child rows of each row have total count $`p`$ times its count. If the row is unramified in the first pencil modulo $`p`$ and has any points, it has exactly two entries, and each child row again has two by simple lifting. For such rows the sum of squares is multiplied by $`p`$, saving $`p(p-1)`$ times the previous sum. Let $`n_{m,1}`$ count incident pairs unramified in that pencil on reduction, and use $`n_{m,2}`$ for the other pencil. Thus
```math
p^2(U_m+V_m)-(U_{m+1}+V_{m+1})
       \ge 2p(p-1)(n_{m,1}+n_{m,2})\ge 2p(p-1)n_m.
```
The last inequality uses smoothness, which excludes simultaneous ramification. Substitution into (11) gives
```math
B_{m+1}-B_m\ \ge\
            \frac{1-1/p}{k_m}(2-b)>0.                              \tag{12}
```
Here $`b<2`$ by Hasse. Also $`B_1>0`$ by the nonvanishing in §4.

**Exact collision count.** Let $`d_1,d_2`$ be the numbers of rational ramification points over $`\mathbb F_p`$ of the two pencils. The nonbranch part of $`U_m`$ is $`2(n_1-d_1)p^{m-1}`$. At a branch point one can choose coordinates so the projection on its residue disk has the form $`z\mapsto x_0+c z^2`$, $`c`$ a unit. Indeed choose affine charts at the point and its image, with unit leading coefficient for the quadratic in the second variable, and complete the square. The equation is then $`z^2=\Delta(x)`$ after a unit coordinate change, with a simple root of the discriminant. The change from $`x`$ to $`\Delta(x)`$ is bijective on the target disk and on every finite quotient by simple lifting. This suffices for the displayed local model and for equality of images.

The contribution of this disk to $`U_m`$ is the number of pairs with $`z^2=(z')^2`$ modulo $`p^m`$, $`z,z'\in p\mathbb Z/p^m\mathbb Z`$. Because $`p`$ is odd the variables $`z-z',z+z'`$ range freely over the same two disks. Their product must vanish. For a nonzero first variable of valuation $`j=1,\ldots,m-1`$ the count is $`(p-1)p^{m-j-1}p^j`$, and for zero it is $`p^{m-1}`$. Thus
```math
\begin{split}
 U_m&=p^{m-1}\bigl(2n_1+d_1((m-1)(p-1)-1)\bigr),\\
 V_m&=p^{m-1}\bigl(2n_1+d_2((m-1)(p-1)-1)\bigr),\\
 1-B_m&=\frac{1}{k_m}\left(4-b+
            \frac{d_1+d_2}{n_1}\big((m-1)(p-1)-1\big)\right).
 \end{split}                                                       \tag{13}
```
In particular $`1-B_m\ll m p^{-m}`$ uniformly by Hasse and $`d_i\le4`$. The defect is affine in $`m`$ times $`p^{1-m}`$. Therefore (10) recovers the complete local Euler factor by the exact relation
```math
\boxed{\displaystyle
     L_{p,m+2}-2p^{-1}L_{p,m+1}+p^{-2}L_{p,m}
                   =(1-p^{-1})^2 L_p(E,1).}                       \tag{14}
```

## 6. The first level and the full continued product

For a complex shift $`s`$, write $`z=p^{-s}`$. Define from the finite norms
```math
\mathcal L_m(s)=
       \prod_{p\in S}L_p(E,1+s)
       \prod_{p\notin S}\frac1{z/L_{p,m}+(1-z)(1-\lambda z)}.        \tag{15}
```
This uses the identity $`F_p(z)=zF_p(1)+(1-z)(1-\lambda z)`$. Start where $`\Re s`$ is sufficiently large. The ratio of its ordinary local factor to $`L_p(E,1+s)`$ is
```math
R_{p,m}(s)=
        \left(1+\frac{z F_p(1)}{F_p(z)}(B_m^{-1}-1)\right)^{-1}.
```
On the nonnegative real axis it lies between $`B_m`$ and one, increases strictly with $`m`$, and equals $`B_m`$ at zero.

For $`m\ge2`$, (13) gives a normally convergent product of these ratios near $`s=0`$, holomorphic and nonvanishing there. More precisely for $`\Re s\ge-1/8`$ the estimate for large primes is
```math
R_{p,m}(s)=1+O(m p^{-m+1/8})
```
since $`F_p(z)=1+O(p^{-3/8})`$. Finitely many factors are meromorphic and regular nonzero at zero. Thus (15) continues by $`L(E,1+s)\prod R_{p,m}(s)`$, with exact analytic rank $`r_a`$ at $`s=0`$ and first nonzero coefficient
```math
C_E\prod_{p\notin S} B_m(p).              \tag{16}
```
The ratio to $`C_E`$ is positive and strictly increasing to one by (12)–(13). This is uniform relative control of the local truncation, with no interchange of raw Euler products at the center.

For $`m=1`$, (13) gives $`1-B_1=3/p+O(p^{-3/2})`$. For large primes on $`\Re s\ge-1/8`$ expansion of the ratio yields
```math
R_{p,1}(s)/(1-\lambda z)^3=1+O(p^{-5/4}).
```
Indeed the error in replacing $`F_p(1)/F_p(z)`$ by one is $`O(p^{-3/8})`$ there and $`|\lambda z|\le p^{-7/8}`$. Consequently
```math
\mathcal L_1(s)=
     \frac{L(E,1+s)}{\zeta^S(1+s)^3}
             \prod_{p\notin S}\frac{R_{p,1}(s)}{(1-p^{-1-s})^3}
```
has order $`r_a+3`$ at zero. Its first nonzero coefficient is
$`C_E\kappa_S^{-3}\prod_{p\notin S}\bigl(B_1(p)/(1-1/p)^3\bigr)`$, with $`\kappa_S=\prod_{p\in S}(1-1/p)`$. In particular the first level has a different order even though the finite norms increase to the exact factors.

The construction identifies $`L_p(E,1)`$ and its shifted product from the mixed limiting kernel. It also explains why mere positivity and monotonicity of these norms do not supply an absolute value for the continued leading term. Formula (16) has a known local correction multiplying the unknown $`C_E`$. Its independent identification with the Mordell–Weil regulator, local volume and torsor count in (20) of the height law remains open.

## Finite checks

The local calculation and the finite norm identities use only the good smooth model with finite degree-two projections. The translation by a rational half in the reflected limit is used for the global assertion about rational directions. The companion script [`incidence-second-order-check.py`](../checks/incidence-second-order-check.py) tests the more general local calculation on
```math
F((a:b),(c:d))=a^2d^2-abc^2-b^2d(c+d).
```
It enumerates incident edges and computes both marginal and mixed projection energies by exact fractions at the seven primes from 3 to 19, using depth four through 7 and depth three thereafter. All 24 levels satisfy (11)–(13), with the recurrence (14) wherever three levels were enumerated. For twelve synthetic prime-trace pairs the relative errors of both scalar limits in (4) were below 0.023 at $`t=0.999`$ in the floating-point truncation. Those scalar tests are numerical checks only.
