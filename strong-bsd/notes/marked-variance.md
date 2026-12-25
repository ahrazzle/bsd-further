# Transporting the divisor variance between two lengths

Fix $`n,D>0`$ with $`3\nmid D`$. Put $`\chi=(\frac{-3}{\cdot})`$, $`r(t)=\sum_{d\mid t}\chi(d)`$ for positive integers, zero otherwise. In the application $`D`$ is one of the finitely many fixed dilates in [`marked-dispersion.md`](marked-dispersion.md).

We need an estimate for **arbitrary coefficients on a short factor**, including when that factor does not itself occur as a theta coefficient. The key is to compare its second moment at two different lengths of the other variable. The coefficient of the linear term is the same at both lengths. One can bound the variance at a sufficiently long auxiliary length by [`marked-dispersion.md`](marked-dispersion.md) and transport the bound back. The proof uses the elementary large-divisor estimate of that note, the classical weight-one hexagonal theta series and the ordinary Weil bound. No uniform bound on a varying Laplace spectrum is used.

## 1. Statement

Take $`X`$ large, $`L=\log X`$, and fixed exponents $`B,B_1>0`$. Write $`Y=L^{B_1}`$. For integer $`z>n`$ define
```math
\begin{aligned}
       R(z)&=r((z-n)/D),\\
       P(z)&=2\sum_{\substack{k\ge0\\3^k\le L^B}}
        \mathbf1_{z\equiv n+D3^k\bmod D3^{k+1}}
           \sum_{\substack{d\le Y\\ Dd\mid z-n}}\chi(d),
                         \qquad T(z)=R(z)-P(z).
 \end{aligned}                                                       \tag{1}
```
Use zero for all three functions when $`z\le n`$. In particular $`P`$ uses the low-divisor half of the hyperbola formula. Its upper limits stay fixed during transport. We have $`|R(z)|+|P(z)|\ll\tau(z-n)`$ for $`z>n`$.

**Proposition.** Let $`0<\delta<1/3,\ A,C_0>0`$ be fixed. Suppose $`MV\asymp X`$, $`M,V\ge1`$, and
```math
L^C\le V\le X^{1/3-\delta}.
```
For arbitrary coefficients
$`|\alpha_m|\le L^{C_0}\tau(m)^{C_0}`$ and
$`|\beta_v|\le L^{C_0}\tau(v)^{C_0}`$ one has
```math
\sum_{M\le m\le2M}\sum_{V\le v\le2V}
                     \alpha_m\beta_v T(mv)
                         \ll X L^{-A}.                              \tag{2}
```
Choose $`B`$ sufficiently large, then $`B_1`$ sufficiently large in terms of $`B`$, then $`C`$ sufficiently large in terms of the preceding exponents. All fixed data including $`D,n`$ may enter the bounds. Increasing any exponent is allowed with the later choices adjusted. The estimate is uniform in the coefficients.

Use the positive weight $`W(t)=\int_1^2 e^{-4\pi y t}dy`$. Put
```math
\mathcal V(U)=\sum_{m\ge1}W(m/U)
                     \left|\sum_{V\le v\le2V}\beta_v T(mv)\right|^2 .
```
For any fixed $`A'>0`$ we will show
```math
\mathcal V(M)/M
                 = \mathcal V(X^{10})/X^{10}+O(V^2 L^{-A'}),\qquad
             \mathcal V(X^{10})\ll X^{10}V^2 L^{-A'}.              \tag{3}
```
This suffices by Cauchy–Schwarz and the positive minimum of $`W`$ on $`[1,2]`$. The exponent $`A'`$ is chosen in terms of $`A,C_0`$.

## 2. The long-length estimate

Write $`U=X^{10}`$ for now. We can restrict $`m`$ to
$`U L^{-C_1}\le m\le U L^{C_1}`$
with an acceptable error for $`C_1`$ sufficiently large in terms of $`A',C_0`$. Indeed
```math
\sum_{m\le Z,\ v\asymp V}
           \tau(v)^{O(1)}\tau(mv-n)^{O(1)}
                       \ll ZV(\log(2ZV))^{O(1)}
```
by grouping at $`mv`$ and using divisor moments, for $`v>n`$. Use Cauchy–Schwarz on the short sum over $`v`$, and the exponential decay of $`W`$ at the upper end.

In each dyadic $`m`$-interval of this range the part with $`3^{v_3(mv-n)}>L^B`$ can be discarded with a logarithmic saving as large as desired by choosing $`B`$. In fact the same grouping and Cauchy–Schwarz apply to an exceptional progression of relative density $`O(L^{-B})`$, and $`B`$ is chosen after $`C_1`$. On the other terms use the smooth hyperbola formula in [`marked-dispersion.md`](marked-dispersion.md) §1. For $`d\le Y`$ the smooth cutoff is identically one, so (1) leaves precisely the dyadic blocks of large divisors $`d>Y`$.

For clarity, apply (5) of [`marked-dispersion.md`](marked-dispersion.md) with its long length $`H`$ the current $`m`$-scale and its short length $`J=V`$. That second-moment proof applies to arbitrary integer $`m`$, before any prime restriction. No unit condition on its residue $`b\bmod D3^{k+1}`$ is needed. Indeed the only requirements are the unit condition on $`c_j`$ at 3 and the divisibility $`(3j,c_j)\mid n`$, both valid for every compatible residue. There is no change in the nonzero determinant (3) of that note. The proof uses the weight bound $`|\beta_j|\ll\tau(j)`$ only for fixed divisor moments and small powers, so $`\tau(j)^{C_0}L^{C_0}`$ costs just another fixed power of $`L`$. For a large-divisor block $`R_0<d\le 2R_0`$ the variance per class and per common-divisor choice is therefore at most
```math
\ll L^{O(1)}
        \left(HV+\frac{HV^2}{R_0}
                  +H^\epsilon R_0^{3/2} V^{5/2}\right).
```
The last term has a power saving relative to $`HV^2`$, since $`R_0\ll\sqrt{HV}`$ and $`H\ge X^{10}L^{-C_1}`$. There are only $`L^{O_B(1)}`$ blocks and classes, with exponent independent of $`B_1,C`$. Applying the triangle inequality in the weighted $`L^2`$ space and using $`R_0\gg L^{B_1}`$, $`V\ge L^C`$, proves the second assertion of (3).

## 3. The two-slope theta correlation

We now use either $`U=M`$ or $`U=X^{10}`$. In the double sum over slopes $`v_1,v_2\asymp V`$, we may discard the diagonal and pairs with $`d=(v_1,v_2)>L^{C_2}`$. Their number is $`O(V+V^2 L^{-C_2})`$, by summing over common divisors. Apply Cauchy–Schwarz over $`m,v_1,v_2`$ with measure $`W(m/U)`$. The sum of fourth powers of the individual weighted entries over these three variables is $`O(U V^2 L^{O(1)})`$ by the same grouping as in §2. Thus the omitted contribution is $`O(U V^2 L^{-A'})`$ for $`C_2`$ large and then $`C>C_2`$ sufficiently large.

For any remaining pair write
```math
v_1=d u,\qquad v_2=d v,\qquad (u,v)=1,\qquad
                    k=n(u-v)\ne0 .
```
Increasing $`C`$ ensures $`u,v>n`$. In the next few sections $`v`$ is this reduced slope. We will prove
```math
\begin{aligned}
 &\sum_{m\ge1}W(m/U) R(mv_1)R(mv_2)
     =U\,\mathfrak C(v_1,v_2)\\
 &\hspace{12mm}{}+O_\epsilon\left(
        d^{O(1)}(UV)^\epsilon
          \big(U^{1/2}V+U^{3/4}V^{1/2}\big)\right) .                \tag{4}
 \end{aligned}
```
The same $`\mathfrak C`$ occurs at both lengths. This is the only property of its value needed here.

Let
```math
\Theta(z)=\frac16\sum_{x\in\mathbb Z[\zeta_3]}
                                   \mathrm e(D\,\mathrm N(x)z),
             \qquad \mathrm e(z)=e^{2\pi i z}.
```
It has weight one, level $`3D`$, and character $`\chi`$. The coefficient at $`j>0`$ is $`r(j/D)`$. Define
```math
\Theta_d(z)=\frac1d\sum_{a\bmod d}
                             \mathrm e(an/d)\Theta(z+a/d),
                  \qquad L_d=3D d^2 .
```
This retains the frequencies $`j\equiv-n\bmod d`$. It is invariant under the weight-one slash by $`\Gamma_1(L_d)`$. Conjugating an element by the translation $`a/d`$ gives an integral matrix at level $`3D`$ with bottom-right entry one modulo three. The translates have holomorphic expansions at all cusps.

The weight-zero function
```math
F(z)=y\Theta_d(vz)\overline{\Theta_d(uz)},\qquad z=x+iy ,
```
is invariant under
$`\mathcal G=\Gamma_0(L_d u v)\cap\Gamma_1(L_d)`$.
We can adjoin the sign for weight zero. The $`k`$-th Fourier mode is
```math
F_k(y)= y e^{2\pi n(u+v)y}
              \sum_{m\ge1} R(mv_1)R(mv_2)e^{-4\pi d u v m y}.       \tag{5}
```
Indeed the two Fourier indices $`a,b`$ satisfy $`v(a+n)=u(b+n)`$. Thus $`a+n=u j,\ b+n=v j`$ for an integer $`j`$, and the two class conditions give $`d\mid j`$ by $`(u,v)=1`$. Neither zero index occurs as $`u,v>n`$. This proves (5).

## 4. Removing the linear growth with a uniform norm

For $`\sigma\in\operatorname{SL}_2(\mathbb Z)`$, let $`C_\sigma`$ be the coefficient of the linear term in $`F(\sigma z)`$ at infinity. Put
```math
E(z)=\sum_{\gamma\in\Gamma_\infty\backslash
                                    \operatorname{SL}_2(\mathbb Z)}
          C_{\gamma^{-1}}\Im(\gamma z)
                           \mathbf1_{\Im(\gamma z)>1},
```
where $`\Gamma_\infty`$ includes the sign and all integral translations. The coefficient $`C_{\gamma^{-1}}`$ is well defined on this coset, and the function is $`\mathcal G`$-invariant. At most one term is nonzero. On a translate $`\sigma z`$ of the standard level-one domain, this removes $`C_\sigma y`$ for $`y>1`$, up to sides of measure zero.

The needed norm bound is
```math
\|F-E\|_{L^2(\mathcal G\backslash\mathbb H)}
                      \ll_\epsilon d^{O(1)}(uv)^\epsilon.            \tag{6}
```
Use the unnormalized area $`dx\,dy/y^2`$. For any translate $`A=\Theta_d|_1\sigma'`$, let $`c_A`$ denote its constant. With $`\mathcal E_s,\mathcal E_s^*`$ as in [`marked-shifts.md`](marked-shifts.md) §1, for fixed $`s>1`$ we have
```math
\begin{aligned}
  y(|A(z)|^2+|c_A|^2)&\ll_s d^{O(1)}\mathcal E_s(z),\\
             y|A(z)-c_A|^2&\ll_s d^{O(1)}\mathcal E_s^*(z).
 \end{aligned}
```
For the first bound use the level-$`3D`$ majorant for $`\Theta`$ and
$`\mathcal E_s(z+a/d)\le d^{2s}\mathcal E_s(z)`$, followed by modular invariance of the majorant. On the line $`y=1/2`$ this bounds all translates by a fixed power of $`d`$. Each has period dividing $`L_d`$. Its Fourier expansion on $`y\ge1`$ therefore bounds $`|c_A|`$ by the same power and the difference by a polynomial in $`d`$ times $`e^{-\pi y/L_d}`$. The lower bounds for the majorants in [`marked-shifts.md`](marked-shifts.md) §1 finish the verification on both $`y`$-ranges.

For each of the dilates $`a=u,v`$, write
```math
\operatorname{diag}(a,1)\sigma
             =\sigma_a
                 \begin{pmatrix}g_a&b_a\\0&a/g_a\end{pmatrix},
       \qquad g_a=(a,c),\quad 0\le b_a<a/g_a ,
```
where $`c`$ is the lower-left entry of $`\sigma`$. Let $`z_a`$ be the point given by the upper triangular matrix and $`A_a=\Theta_d|_1\sigma_a`$. Then
```math
\begin{aligned}
        F(\sigma z)&=y\frac{g_u g_v}{uv}
                      A_v(z_v)\overline{A_u(z_u)},\\
        C_\sigma&=\frac{g_u g_v}{uv}
                      c_{A_v}\overline{c_{A_u}} .                    \tag{7}
 \end{aligned}
```
The multiplicity of any given pair of triangular representatives over $`\mathcal G\backslash\operatorname{SL}_2(\mathbb Z)`$ is $`O(d^{O(1)})`$. Equality of the representatives for two matrices forces their quotient into $`\Gamma_0(u)\cap\Gamma_0(v)=\Gamma_0(uv)`$, and the index of $`\mathcal G`$ there is at most a fixed power of $`L_d`$.

For $`y>1`$ expand the difference of the product and the product of constants into two terms, each with one subtracted factor. The squared magnitude is bounded by a constant times $`d^{O(1)}/(uv)`$ times the sum of the two products
$`\mathcal E_s^*(z_u)\mathcal E_t(z_v)`$ and
$`\mathcal E_s^*(z_v)\mathcal E_t(z_u)`$, with $`s>t>1`$. Here $`\Im z_a=g_a^2 y/a`$. Sum over the representatives using the Hecke identity of [`marked-shifts.md`](marked-shifts.md) §1 on each coordinate, enlarging to all pairs by positivity. After division by $`uv`$ the cost is at most $`O_{s,t}(d^{O(1)}(uv)^{s-1})`$ times $`\mathcal E_s^*(z)\mathcal E_t(z)`$. This has growth $`O(y^{1-s+t})`$ and is integrable at infinity since $`s>t`$. On the compact remainder use the two full majorants. Taking $`s,t`$ sufficiently close to one proves (6).

## 5. The coefficient of the removed part

For $`c>0`$ set
```math
\mathcal R_c=
        \sum_{b\bmod c}^{*}
          C_{\left(\begin{smallmatrix}b&*\\-c&*\end{smallmatrix}\right)}
                          \mathrm e(k b/c).
```
The first column suffices, as the second column only chooses a translation at infinity. For fixed $`c`$ the coefficient depends on $`b\bmod L_d`$, by (7). Indeed the first column of each $`\sigma_a`$ is
$`(ab/g_a,-c/g_a)^t`$ in this notation. For two determinant-one matrices with identical first columns modulo $`L_d`$, the second columns agree modulo $`L_d`$ after a right translation. The remaining left factor lies in $`\Gamma(L_d)`$. Also the coefficient is periodic in $`b\bmod c`$ since $`F`$ is invariant under translation by one. Consequently on the units modulo $`c`$ it is a function of $`b\bmod(c,L_d)`$, by the Chinese remainder theorem. Expand this function in additive characters, extending it by zero on any unused classes. The usual Ramanujan sum bound gives
```math
|\mathcal R_c|\ll d^{O(1)}
                           \frac{(uv,c)}{uv}\,(c,k).
```
Here each character replaces $`k`$ by $`k+jc/(c,L_d)`$, and the gcd can increase by at most $`L_d`$. Since $`(uv,k)\mid n`$, the product $`(uv,c)(c,k)`$ is at most $`n(uvk,c)`$.

For $`0<y<1`$, horizontal integration in the definition of $`E`$ gives
```math
E_k(y)=\sum_{c<y^{-1/2}}\frac{\mathcal R_c}{c^2}
              \int_{|t|<\sqrt{1/(c^2 y)-1}}
                             \frac{\mathrm e(-k y t)}{1+t^2}\,dt .
```
The lost tails in the integral are $`O(c\sqrt y)`$, and the full integral differs from $`\pi`$ by $`O(|k|y)`$ using the Fourier transform of $`1/(1+t^2)`$. The elementary bounds
```math
\sum_{c\le Z}\frac{(c,m)}c\ll \tau(|m|)\log(2Z),\qquad
   \sum_{c>Z}\frac{(c,m)}{c^2}\ll \tau(|m|)/Z\quad(m\ne0)
```
follow by summing over common divisors. Thus
```math
\begin{aligned}
       E_k(y)&=\mathfrak m+
            O\left(\frac{d^{O(1)}\tau(|uvk|)}{uv}
                     \big(\sqrt y\log(2/y)+|k|y\big)\right),\\
       \mathfrak m&=\pi\sum_{c\ge1}\frac{\mathcal R_c}{c^2},
             \qquad |\mathfrak m|
                       \ll \frac{d^{O(1)}\tau(|uvk|)}{uv}.           \tag{8}
 \end{aligned}
```
The series is absolutely convergent and independent of the averaging length $`U`$.

## 6. Estimating the remainder and finishing (4)

For a vertical test bounded by one on $`[Y_0,2Y_0]`$ use the weight-zero Poincaré series of frequency $`k`$ on $`\mathcal G`$, with sign adjoined. The squared norm is
```math
\ll_\epsilon d^{O(1)}(UV)^\epsilon
                \left(Y_0^{-1}+\frac{Y_0^{-3/2}}{uv}\right)
       \quad\text{at }Y_0=1/(d u v U).
```
Here is the dependence on the frequency. The proof of (4) of [`marked-shifts.md`](marked-shifts.md) applies with lower-left entries $`c`$ divisible by $`L_d u v`$ and lower-right units restricted to $`1`$ or $`-1\bmod L_d`$. Indeed the condition on the top-left entry follows by the determinant relation. Expand this restriction in additive characters. The Weil bound uses a gcd at most $`(c,k)`$, as the inverse index remains $`k`$. For $`c=uv r`$ one has $`(c,k)\le n(r,k)`$. The sum over $`c\ll1/Y_0`$ of $`c^{-1/2}\tau(c)(c,k)^{1/2}`$ on these multiples is $`O_\epsilon((UV)^\epsilon Y_0^{-1/2}/(uv))`$, using the same divisor estimate as in §5. This proves the bound with no power of $`|k|`$ lost.

By (5) the sum on the left of (4) is
```math
\int_{Y_0}^{2Y_0}
                 F_k(y)e^{-2\pi n(u+v)y}\frac{y}{Y_0}\,
                                                     \frac{dy}{y^2}.
```
For $`F-E`$, unfolding a vertical test bounded by two and applying (6) and the preceding norm estimate gives the error asserted in (4). For $`E`$, the constant in (8) contributes $`\mathfrak m\log(2)/Y_0`$ upon replacing the exponential by one. The cost of that replacement and the error of (8) are bounded by the same error in (4), since $`u,v\asymp V/d`$ and $`|k|\ll V`$. Thus (4) holds with
$`\mathfrak C(v_1,v_2)=d u v\,\mathfrak m\log2`$.
The formula for this constant is independent of $`U`$.

## 7. Transport of the small-divisor terms

To pass from $`R`$ to $`T`$ in (4), the $`P P`$ and $`R P`$ terms need their own main terms independent of the length after division by $`U`$. Each $`P(mv_i)`$ is a sum of $`L^{O_{B,B_1}(1)}`$ bounded multiples of congruence indicators on $`m`$, with moduli bounded by the same kind of power of $`L`$. Two such indicators combine into one class or the empty set. Summing $`W(m/U)`$ on a class gives $`U`$ times its density times $`\int_0^\infty W(t)\,dt`$, with error $`O(1)`$. This handles $`P P`$.

For a single class $`m\equiv a\bmod q`$ and a slope $`v_i`$, use the hexagonal norm again. The relevant sum of $`R(mv_i)`$ with the weight $`W`$ counts, divided by six,
```math
x\in\mathcal O=\mathbb Z[\zeta_3],\qquad D\,\mathrm N(x)+n\equiv a v_i\bmod q v_i,
                  \qquad W\left(\frac{D\,\mathrm N(x)+n}{Uv_i}\right).
```
The congruence enforces that $`m=(D\,\mathrm N(x)+n)/v_i`$ is an integer of the indicated class. The zero vector does not occur since $`v_i>n`$. Replacing $`W`$ by $`W(D\,\mathrm N(x)/(Uv_i))`$ costs $`O_n(1)`$ even without the congruence, by the exponential bound for the derivative and the disk count. For each residue class of $`x\bmod qv_i`$, the scaled lattice sum is the plane integral divided by the covolume of that class with error
$`O(1+\sqrt{Uv_i}/(qv_i))`$. This follows by counting lattice points in disks via boundary squares, then partial summation.

There are $`O_{D,\epsilon}((qv_i)^{1+\epsilon})`$ compatible residue classes of $`x`$. After removing the fixed common factor with $`D`$, one needs the bound on a fiber of the norm modulo a prime power $`l^a`$. In the split case the equation is a product of two coordinates and gives at most $`(a+1)l^a`$ solutions. At an inert prime, separate the valuation of $`x`$ and use that the norm on units modulo $`l^b`$ is onto, with kernel of order $`(l+1)l^{b-1}`$. The zero norm condition means $`x`$ is a multiple of $`l^{\lceil a/2\rceil}`$. At the ramified prime 3 use a uniformizer of norm three, with $`3^a\mathcal O=\mathfrak p^{2a}`$. The unit norm image contains the rational squares, of index two. For norm valuation $`t<a`$, the number of allowed units modulo $`\mathfrak p^{2a-t}`$ is at most a constant times $`3^{2a-t}/3^{a-t}=3^a`$, and the zero norm condition gives the same bound. These local bounds prove the claim by multiplication.

The plane integral scales exactly with $`Uv_i`$. Thus the mixed term has a main term linear in $`U`$ with the same coefficient at both lengths, with error
```math
O_\epsilon\left(L^{O_{B,B_1}(1)}(UV)^\epsilon
                                      (V+\sqrt{UV})\right).
```
This is enough for transport.

Divide (4) and these additional estimates by $`U`$. For the retained pairs, $`d\le L^{C_2}`$. The two principal relative errors of (4) are
$`V/\sqrt U`$ and $`V^{1/2}/U^{1/4}`$ up to small powers. At $`U=M`$ both save a fixed power since $`V\le X^{1/3-\delta}`$ and $`MV\asymp X`$. At $`U=X^{10}`$ the saving is larger. The mixed and periodic errors also save powers. The sum of the absolute coefficient weights on pairs is bounded by $`V^2 L^{O(1)}`$, so after subtraction of the two lengths all the remaining errors are $`O(V^2L^{-A'})`$. This proves (3) and the proposition.

The upper cutoff $`X^{1/3-\delta}`$ matters. Replacing it by the whole interval around $`X^{1/3}`$ would lose both displayed savings. The argument also requires the residual $`T`$ in (1). A general short-factor sequence need not have zero low-divisor mean.
