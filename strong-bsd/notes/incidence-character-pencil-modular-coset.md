# The conserved integer is a denominator on one Kummer coset

Use $`E:y^2=x(x-10)(x-17)`$, $`\mathcal T=E(\mathbb Q)_{\rm tors}=E[2]`$, and the coordinates of [`incidence-character-pencil-modular-denominators.md`](incidence-character-pencil-modular-denominators.md). Thus $`x(P)=A(P)/B(P)^2`$ in lowest terms and $`(A(O),B(O))=(1,0)`$. Put $`S=(10,0)`$ and $`C=S+2E(\mathbb Q)`$.

The integer $`h(P)`$ in the determinant conservation law satisfies
```math
\boxed{\displaystyle h(P)=B(2P+S).}               \tag{1}
```
In particular its prime factors lie in a fixed splitting set. The correspondence also converts the congruence sums in the torsor test into sums of ordinary denominators on $`C`$. We give the lift factors at all moduli, including composite and even ones.

## 1. Four exact duplication identities

Write $`T_r=(r,0)`$ for $`r=0,10,17`$ and $`D_r=(r-r')(r-r'')`$ with the other two roots $`r',r''`$. Thus $`D_0=170,\ D_{10}=-70,\ D_{17}=119`$. Let $`b(P)=\prod_{p=2,5,7,17} p^{\chi_p(P)}`$ as in the modular-denominators note. For $`P\ne O`$ put $`y(P)=Y/B^3`$ with $`B=B(P),\ A=A(P)`$. Then
```math
\begin{aligned}
        B(2P)&=\frac{2B|Y|}{b(P)},\\
        B(2P+T_r)&=
         \frac{|(A-rB^2)^2-D_rB^4|}{b(P)}\qquad (r=0,10,17).
 \end{aligned}                                                       \tag{2}
```
For the proof first take $`P`$ nontorsion. The duplication forms in §6 of [`incidence-character-mahler.md`](incidence-character-mahler.md) have common factor $`b(P)^2`$ exactly. The second form is $`4B^2Y^2`$. This proves the first line, and
```math
x(2P)-r=\frac{\big((A-rB^2)^2-D_rB^4\big)^2}{4B^2Y^2}
```
shows that the second right side in (2) is the positive numerator root of $`x(2P)-r`$ in lowest terms. No prime dividing $`D_r`$ can divide this numerator root. Otherwise $`2P`$ would have reduced abscissa $`r`$ at such a prime, the singular point, whereas every double has smooth reduction there. Now use $`x(2P+T_r)=r+D_r/(x(2P)-r)`$ to prove (2). For a nonzero torsion point the first line gives zero and the other three give one by substitution. At $`O`$ the second line also gives one. Taking $`r=10`$ proves (1).

For every nontorsion $`R`$ we further have
```math
\boxed{\displaystyle
                  B(2R)=2\prod_{T\in\mathcal T} B(R+T).}           \tag{3}
```
At odd $`p`$, including bad reduction, multiplication by two is an automorphism of the formal kernel $`E_1(\mathbb Q_p)`$ preserving depth. If $`2R`$ reduces to zero modulo this kernel, there is a unique local two-torsion translate of $`R`$ in the kernel. All local two-torsion is rational. Thus the valuation on the left is the sum on the right without the initial factor. At two the full quotient $`E(\mathbb Q_2)/E_1(\mathbb Q_2)`$ has size four by the minimal model, type III and component order two. The four rational torsion points inject into this quotient since none of the nonzero torsion points is formal. Therefore exactly one translate of any $`R`$ is formal at two. Its depth rises by exactly one on doubling, since the series in the minimal parameter is $`2w+O(w^3)`$ over $`\mathbb Z_2`$ for this equation. This gives the factor two in (3).

## 2. Exclusions and splitting

At $`2,5,7`$ the point $`2P+S`$ always has singular reduction by the component bits. At $`17`$ the full quotient $`E(\mathbb Q_{17})/E_1(\mathbb Q_{17})`$ has order $`2(17+1)=36`$ by nonsplit multiplicative reduction and component order two. Its two-primary subgroup is already the image of the four rational two-torsion points. Thus $`S`$ cannot be a double in this quotient. In particular
```math
(h(P),1190)=1 .
```

For all remaining primes $`p`$, if $`p\mid h(P)`$, then $`\bar S`$ is divisible by two in $`E(\mathbb F_p)`$. Equivalently
```math
(10/p)=(-7/p)=1 .                       \tag{4}
```
Indeed the two-descent entries for $`S`$ in the coordinates $`x,x-10`$ are $`10,-70`$. One may check necessity directly in the representative of the torsion orbit with odd bad bits zero. By (1)–(2) put $`z=x(P)-10`$ and $`u=y(P)/z`$ modulo $`p`$. Here $`P`$ is nonformal, $`z^2=-70`$, and $`u^2=2z+3`$. Since $`(3+2z)(3-2z)=17^2`$, the two squares $`(u\pm17/u)^2/4`$ are $`10,-7`$.

Condition (4) concerns the full group over the residue field. Actual occurrence requires divisibility of $`S`$ by two within the image of the rational points in this group. Once such a prime occurs it occurs to arbitrarily high powers as $`P`$ varies. In fact the reduction image modulo depth $`j`$ maps onto the depth-one image with kernel a $`p`$-group, so their two-primary parts agree. Solving $`2P+S=0`$ in the two-primary image suffices, since one can arrange zero odd part by multiplying a lift by a suitable odd integer.

## 3. The same real period and the same torsor test

The map $`P\mapsto R=2P+S`$ onto $`C`$ has precisely four rational lifts and $`H(R)=4H(P)`$. In particular (1) of the modular-denominators note becomes
```math
\boxed{\displaystyle
   \lim_{t\to\infty}
   \frac{\sum_{R\in C} B(R)e^{-(1/2+1/(8t))H(R)}}
        {\sum_{R\in C} e^{-H(R)/(8t)}}
                      =\left(\frac{2\pi}{\Omega_E\sqrt{17}}\right)^{1/2}.} \tag{5}
```
There is no tangent convention left in (5) since $`O\notin C`$. Also
```math
(7/17)^{1/4}\le B(R)e^{-H(R)/2}\le1
                                                    \qquad(R\in C)
```
by (8) and the theta bounds of that note. This is consistent with $`C`$ lying entirely on the nonidentity real component.

For a modulus $`d`$, write $`K_d`$ for the kernel of simultaneous rational reduction as in [`incidence-character-pencil-modular-transfer.md`](incidence-character-pencil-modular-transfer.md). Put $`e_d=|\mathcal T\cap K_d|`$, equal to $`4`$ for $`d=1`$ and $`1`$ otherwise. Indeed no nonzero rational torsion point belongs to any formal kernel. For any finite height bound $`H_0`$, the class sum in (1) of the transfer note has the exact form
```math
\begin{aligned}
 &\sum_{A\in E(\mathbb Q)/K_d}
          \left(\sum_{\substack{P\in A\\H(P)\le H_0}}
                      h(P)e^{-(2+1/(2t))H(P)}\right)^2\\
 &\qquad=4e_d\sum_{A'\in C/(2K_d)}
          \left(\sum_{\substack{R\in A'\\H(R)\le4H_0}}
                  B(R)e^{-(1/2+1/(8t))H(R)}\right)^2 .             \tag{6}
 \end{aligned}
```
Here $`C/(2K_d)`$ means the partition of the coset $`C`$ by differences in $`2K_d`$. For an ordered pair $`R,R'`$ on the right, choose any one of the four lifts of $`R'`$. A lift of $`R`$ with the same reduction as the first lift exists exactly when $`R-R'\in2K_d`$. If it exists, there are $`e_d`$ such lifts, proving (6). The number of classes on the right is $`I_d e_d/4`$, where $`I_d=[E(\mathbb Q):K_d]`$. The factor is valid without requiring surjectivity of any reduction map.

In particular the congruence in (6) is a condition on a **difference** of points of $`C`$. It is not a divisibility condition on either denominator in (5). For example at an odd good prime where $`S`$ is not locally divisible by two the individual denominators are prime to $`p`$, yet pairs with difference in $`2K_p`$ exist. Restricting the torsor moduli to divisors of single denominators therefore changes the arithmetic test.

## 4. Checks

The companion verifies all four denominator formulas on a box of rational combinations and all torsion shifts, (3) on its nontorsion points and (6) on several moduli including a composite. For instance $`h((8,12))=37`$. At the split prime $`191`$ there are $`200`$ local points, but the subgroup generated by the reductions of $`(1,12),(8,12)`$ and the torsion points has order $`100`$. Its doubles form a group of order $`25`$, which cannot contain $`S`$. These generators give the full rational image by the saturation calculation in §§4–5 of [`cassels-full-analytic.md`](cassels-full-analytic.md).

The companion calculation is in [`incidence-character-pencil-modular-coset-check.py`](../checks/incidence-character-pencil-modular-coset-check.py).
