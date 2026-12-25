# Rank two over the field of discriminant 42009

Calculation, pending independent review. Set $`K=\mathbb Q(\sqrt{42009})`$ and $`A=E_5`$ for $`E_n:y^2=x^3-n^2 x`$. In [`cassels-congruent-five.md`](cassels-congruent-five.md) §5 the two point checks and the two-descent give rank two over $`K`$ and
$`\#\mathrm{Ш}(A/K)[2^\infty]=4`$. Here I get analytic rank two and the enclosure
```math
\left|\frac{L''(A/K,1)\,\# A(K)_{\rm tors}^2}
                 {2\,\Omega_{A/K}R_{A/K}P_{A/K}}-4\right|
                   <1.1\cdot10^{-37}.                              \tag{1}
```
The period here includes the inverse square root of the field discriminant, the regulator uses the full logarithmic $`x`$-height summed over the field, and $`P`$ is the product of finite Tamagawa numbers. This calculation uses neither a converse nor a rank-one arithmetic formula. The enclosure cannot certify exact equality or rule out odd Sha on its own.

## 1. A theta calculation of the derivatives

Use $`n=5,210045`$. Both are squarefree and $`5\bmod8`$. Write $`a_m(n)`$ for the Dirichlet coefficients in the normalization with center one. Put $`\chi_n(m)=(m/n)`$ and $`\chi_4(x)=(-1)^{(x-1)/2}`$ on odd integers. Then
```math
f_n(t)=\sum_m a_m(n)e^{-tm}
 =\frac12\sum_{\substack{x\ {\rm odd}\\y\ {\rm even}}}
   x\chi_4(x+y)\chi_n(x^2+y^2)e^{-t(x^2+y^2)}.                     \tag{2}
```
The sum on the right uses signed integers. Here are details justifying the coefficients. In the Gaussian integers every ideal of odd norm has exactly one generator $`x+iy`$ with $`x`$ odd, $`y`$ even and $`x+y\equiv1\bmod4`$. These generators multiply since the correction in the sum of coordinates is a multiple of four. Summing the generators at fixed norm is real by conjugation. This gives the untwisted right side, the factor $`1/2`$ removing duplication by negatives. At an inert prime $`p\equiv3\bmod4`$ the chosen generator of norm $`p^2`$ is $`-p`$, giving the good factor with trace zero, also seen by $`x\mapsto-x`$ in the cubic character sum.

At $`p\equiv1\bmod4`$, Frobenius of $`E_1`$ commutes with multiplication by $`i`$ over the residue field and hence lies in $`\mathbb Q(i)`$ in the endomorphism algebra. One may use the injection of the endomorphism algebra after extension to $`\mathbb Q_3`$ into the Tate-module endomorphisms, where the centralizer of $`i`$ has dimension two. Frobenius is integral, with norm $`p`$. Moreover the curve has order divisible by eight, since it has full two-torsion and $`(0,0)`$ is divisible by two by its Kummer coordinates $`(-1,-1)`$. Therefore the real coordinate of Frobenius is $`(p+1)/2\bmod4`$. This selects exactly the real coordinate of the conjugate pair of generators above: the even coordinate is 0 modulo four for $`p\equiv1\bmod8`$, and 2 for $`p\equiv5\bmod8`$. Thus the Euler factors agree. Twisting multiplies the coefficients by $`\chi_n`$ by reciprocity. The primes dividing $`n`$ have additive reduction and the factor at 2 is also 1, as required. For the odd primes here one can use the good ramified twist type $`I_0^*`$ for $`p\ge5`$; at $`p=3`$ the equation has discriminant valuation six, is minimal, and its reduced cubic is cuspidal. At 2 the minimality follows from discriminant valuation six and the reduced cubic is cuspidal as well.

For clarity, the sign and critical scale follow by Poisson summation in (2). Use positive exponents for finite Fourier sums and negative exponents for the real transform. On the two variables modulo four the Fourier sum of the parity and $`\chi_4`$ factor is $`4i\chi_4(k)`$ for $`k,l`$ both odd, zero otherwise. Modulo an odd prime $`p\mid n`$, the Fourier sum of $`(\frac{x^2+y^2}{p})`$ is $`p(\frac{k^2+l^2}{p})`$. Indeed expand the character by its Gauss sum, complete both quadratic sums, and substitute the inverse of the nonzero character index. The two square completions give $`(\frac{-1}p)p`$ and the residual Gauss sum contributes $`(\frac{-(k^2+l^2)}p)`$ after normalization. The Chinese remainder inverses in the odd part scale both frequencies together, and $`n\equiv1\bmod4`$. Hence at modulus $`4n`$ the combined transform on odd $`k,l`$ is $`4in\chi_4(k)\chi_n(k^2+l^2)`$.

The real transform of $`x e^{-t(x^2+y^2)}`$ is
$`-i\pi^2 u t^{-2}e^{-\pi^2(u^2+v^2)/t}`$. Insert the frequencies $`(k,l)/(4n)`$ and substitute $`k=x+y,\ l=x-y`$, so $`x,y`$ have opposite parity. Symmetry doubles the part with odd $`x`$; on that part the contribution of $`y`$ in $`x+y`$ cancels by negation. Consequently with $`h=\pi/(\sqrt8\, n)`$ one has
```math
f_n(t)=\chi_n(2)(h/t)^2 f_n(h^2/t)
             =-(h/t)^2 f_n(h^2/t).
```
Splitting the Mellin integral at $`h`$ gives $`L(E_n,1)=0`$, and differentiating and integrating by parts gives
```math
L'(E_n,1)=2\sum_{m\ge1}\frac{a_m(n)}m E_1^*(hm),
             \qquad E_1^*(x)=\int_x^\infty e^{-u}\frac{du}{u}.
                                                                    \tag{3}
```
Here the star distinguishes the exponential integral from a curve. Indeed the folded integral for the derivative uses $`2\log(t/h)`$ on $`t\ge h`$. There is no derivative of the gamma factor left since the central value vanishes.

## 2. Enclosing the long series

The program uses the integer coefficients of (2) by restricting to positive odd $`x`$ and nonnegative even $`y`$, doubling contributions with $`y>0`$. Truncate (3) at $`M=100n`$. By the good Euler bound $`|a_m(n)|\le\sqrt m\,\tau(m)\le2m`$, $`h>1/n`$ and $`E_1^*(x)\le e^{-x}/x`$, the tail is at most
```math
4n e^{-100}/100<2^{-129}.
```
For example compare the decreasing exponential sum beyond $`M`$ with its integral starting at $`M`$.

Partition $`1,\ldots,M`$ into consecutive intervals $`[a,b]`$ with $`b=\min(M,a+\lfloor a/32\rfloor)`$. Put $`c=(a+b)/2,\ z=hc,\ u=(m-c)/c`$, so $`|u|\le1/64`$. Write
```math
\frac{E_1^*(z(1+u))}{1+u}=\sum_{j\ge0}b_j u^j,\qquad
 b_0=E_1^*(z),\quad b_j=\frac{(-1)^j}j e^{-z}
                    \sum_{r=0}^{j-1}\frac{z^r}{r!}-b_{j-1}.
```
This follows by differentiating the numerator. In particular $`|b_j|\le n+j`$, using $`z\ge h`$. The moments $`\sum_{m=a}^b a_m(n)(2m-2c)^j`$ are computed as exact integers. The multiplier at degree $`j`$ is $`b_j/(c(2c)^j)`$, before the outer factor two. After degree 30 the combined error is bounded by
```math
5M\sum_{j\ge31}(n+j)64^{-j}<2^{-137},
```
since $`2|a_m(n)|/c\le 4(1+1/64)<5`$. A single radius $`2^{-124}`$ covers both truncations. The remaining operations use FLINT real balls at 384 bits, including $`E_1^*(z)=-\operatorname{Ei}(-z)`$.

## 3. Height and primitivity of the two points

For the explicit points in [`cassels-congruent-five.md`](cassels-congruent-five.md) §5 write $`x=X/4`$ with $`X=25,2658225`$, respectively. Doubling in relatively prime coordinates sends
```math
(X,Z)\longmapsto
          \big((X^2+n^2 Z^2)^2,\ 4XZ(X^2-n^2 Z^2)\big)
```
before removal of a gcd. At the first doubling the program checks the gcd directly in wide integer arithmetic. It is $`g^4`$ with $`g=\gcd(X,n)=5,1005`$, respectively.

For any nontorsion rational $`Q`$, $`x(2Q)=a^2/b^2>n`$ in reduced terms, and $`a^2\pm nb^2`$ are squares by Kummer theory. No prime dividing $`n`$ divides $`a`$, since the parameter is squarefree. Also $`b`$ is even, since for odd $`b`$ the two squares differ by $`2\bmod4`$. Thus all doublings **after** the first use gcd one: at an odd common prime of the two displayed entries the numerator coordinate and $`n`$ would both vanish modulo that prime, while at 2 the first entry is odd.

For the two starting points $`P`$ the full logarithmic $`x`$-height is consequently
```math
h_x(P)=\log(X/g)+\tfrac12\sum_{j\ge0}4^{-j}\log(1+u_j^2),
 \quad u_0=4n/X,\quad u_{j+1}=\frac{4u_j(1-u_j^2)}{(1+u_j^2)^2}.
```
Here $`u_j=n/x(2^j P)`$ lies in $`[0,1]`$ on the unbounded real component. This formula follows by telescoping the logarithms of the reduced numerators. After 72 terms the tail is less than $`4^{-72}`$.

For any nontorsion $`Q`$ the same calculation starting with $`2Q`$ gives $`4h_x(Q)\ge\log a^2>\log(4n)`$. Each of the two computed heights is strictly smaller than $`\log(4n)`$, so neither point is a multiple of index at least two modulo torsion. The descent upper bounds imply these are generators modulo torsion. At the quadratic step the point quotient by the two embedded groups is zero since it injects into the zero common two-Selmer space. Hence the regulator using the sum convention is exactly $`4h_x(P_5)h_x(P_{210045})`$.

## 4. Finite components and the real period

The equations used here are minimal at every prime since the discriminant is $`64n^6`$ with $`n`$ odd squarefree. At each odd $`p\mid n`$ all three nonidentity two-torsion points reduce to the singular point $`(0,0)`$. They represent distinct nonidentity components since their differences are again nonzero two-torsion. For a nontorsion point reducing to $`(0,0)`$, if $`v_p(x)\ge2`$, addition of $`(0,0)`$ replaces $`x`$ by $`-n^2/x`$, a unit or nonintegral. If $`v_p(x)=1`$, the equation forces $`v_p(x-\epsilon n)\ge2`$ for some sign $`\epsilon`$, since otherwise the valuation of the cubic would be three. Translation by $`(\epsilon n,0)`$ replaces $`x`$ by $`\epsilon n+2n^2/(x-\epsilon n)`$, again a unit or nonintegral. This covers all components and proves $`c_p=4`$, including at 3.

At 2 the singular point is $`(1,0)`$. Translation by $`(n,0)`$ carries a point reducing there to a point with even or nonintegral abscissa, by the same formula and $`v_2(x-n)\ge1`$. Thus $`c_2=2`$. In particular $`P_5=8`$ and $`P_{210045}=2\cdot4^5=2048`$.

The differential is $`dx/(2y)`$. The real identity component contributes
$`\int_n^\infty dx/\sqrt{x(x^2-n^2)}=\pi/\operatorname{AGM}(\sqrt{2n},\sqrt n)`$
by the complete elliptic integral formula. Translation preserves the measure on the second component, so the full period is twice this quantity. For $`K`$, the bad places 2 and 5 split. The original differential stays minimal everywhere. Therefore
```math
P_{A/K}=8^2,\qquad
   \Omega_{A/K}=\Omega_5^2/\sqrt{42009}=\Omega_5\Omega_{210045}.
```
As in the descent note the torsion order is four in all three groups. Finally $`L(A/K,s)=L(E_5,s)L(E_{210045},s)`$, by quadratic induction. With the two zeros simple, the left-hand normalized coefficient in (1) before subtracting four is
```math
4\,\frac{16L'(E_5,1)}{8\,\Omega_5 h_x(P_5)}
        \frac{16L'(E_{210045},1)}{2048\,\Omega_{210045} h_x(P_{210045})}.
```
The factor four comes from the two finite component products, the field regulator and the torsion normalizations.

## 5. Reproduction and rounded enclosures

Source: [`cassels-congruent-analytic.cc`](../checks/cassels-congruent-analytic.cc). Use GCC 16.2.1 and FLINT 3.6.0 as in the run here.

```bash
build=$(mktemp -d "${TMPDIR:-/tmp}/quadratic-analytic.XXXXXXXX")
g++ -O2 -Wall -Wextra -std=c++20 cassels-congruent-analytic.cc -o "$build/test" -lflint -lgmp -lmpfr
"$build/test"
rm -- "$build/test"
rmdir -- "$build"
```

For $`n=5`$, the cutoff 500 took 108 intervals; for $`n=210045`$, the cutoff 21,004,500 took 452 intervals. The entries in the following table are rounded with absolute error below $`10^{-19}`$.

| $`n`$ | $`L'(E_n,1)`$ | $`h_x(P_n)`$ | $`\Omega_n`$ |
|---:|---:|---:|---:|
| 5 | 2.22737037954413920694 | 1.89948217253179559011 | 2.34523957292561014426 |
| 210045 | 11.73251763729456931905 | 8.01060291142517879356 | 0.01144237144879977551 |

The ball printouts for the two rational normalized factors were centered at one with displayed radii $`2.12\cdot10^{-38}`$ and $`4.01\cdot10^{-39}`$. The final difference from four was enclosed by the displayed radius $`1.01\cdot10^{-37}`$, giving the rounded bound in (1). The purpose of the comparison is to test the actual coefficient with a nontrivial two-primary order and a certified lattice index. The finite precision and the arithmetic calculation remain separate statements.
