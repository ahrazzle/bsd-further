# An integral orbit basis and a rank-four formula over the twelfth cyclotomic field

Consider the curve and field
```math
E:y^2=x^3+x^2-4x-8,\qquad L=\mathbb Q(i,\sqrt3)=\mathbb Q(\zeta_{12}),
                        \qquad G=\operatorname{Gal}(L/\mathbb Q).
```
The point
```math
P=\big((1-i)(1+\sqrt3),\ (1-3i)(1+\sqrt3)\big)
```
has conjugates forming an integral basis.
```math
\boxed{\displaystyle E(L)=\mathbb Z[G]P\simeq\mathbb Z[G].}         \tag{1}
```
For the four twists $`E_d:y^2=x^3+d x^2-4d^2x-8d^3`$, use $`d=1,-1,3,-3`$ in this order. The index of the four rational lattices in (1) is 16, with elementary divisors $`1,2,2,4`$. In the full logarithmic $`x`$-height convention, summed over the ground field, the field regulator is exactly the product of the four rational regulators. All four algebraic and analytic ranks over the rationals are one.

For the **additional** leading-term conclusion we assume the exact rational rank-one formula and finiteness as in [`twists.md`](twists.md). These include inputs of the pinned papers, taken here as hypotheses. Then all four rational Tate–Shafarevich groups and the field Tate–Shafarevich group are trivial, and
```math
\boxed{\displaystyle
      \frac{L^{(4)}(E/L,1)}{4!}=
          (\Omega_E^+\Omega_E^-)^2 R(E/L)
          =\Omega_{E/L}\!\left(\prod_v c_v(E/L)\right)R(E/L).}       \tag{2}
```
Here $`\Omega_E^\pm`$ are the full real and anti-invariant periods. The full field period includes the inverse square root of the discriminant and the product is over finite places. The proof of (1), the ranks and the regulator does not require this low-rank leading formula. The analytic calculations use modularity and the weight-two functional equation. All finite computations below have elementary checks in the companion script [`incidence-character-twelve-check.py`](../checks/incidence-character-twelve-check.py).

## 1. Rational projectors

For a character $`\epsilon_d`$ of $`G`$ given by the sign of $`\sqrt d`$, put $`N_d=\sum_{\sigma\in G}\epsilon_d(\sigma)\sigma`$. Use the choices $`1,i,\sqrt3,i\sqrt3`$. The twist identification takes $`(x,y)`$ in the corresponding eigenspace to $`(d x,d\sqrt d\,y)`$ on $`E_d`$. Direct addition in $`L`$ gives
```math
\begin{array}{c|rrrr}
 d&1&-1&3&-3\\ \hline
 Q_d=N_dP\text{ on }E_d &(3,4)&(2,-2)&(25,-128)&(-5,14).
 \end{array}                                                       \tag{3}
```
The script uses the basis $`1,i,\sqrt3,i\sqrt3`$, multiplying basis elements by the signs of $`i^2`$ and the factors from $`(\sqrt3)^2`$. For the group law on $`E`$ it uses the ordinary chord or tangent slope $`s`$, abscissa $`s^2-1-x_1-x_2`$, and reflection of the ordinate. Substituting the four coordinates also independently checks the rational equations.

The good primes 13 and 37 split completely, with 21 and 41 points respectively on the reductions of $`E`$. Their orders are coprime and each excludes torsion at the residue prime of the other. Thus $`E(L)`$ has no torsion. In particular (3) gives a nonzero free point on each rational constituent.

## 2. A cubic descent for all four rational ranks

Let $`\theta`$ be a root of $`f=x^3+x^2-4x-8`$, irreducible modulo 3. Write $`K=\mathbb Q(\theta)`$. The element $`u=(\theta^2-\theta-4)/2`$ satisfies
```math
u^3+u^2+4u+2=0.
```
Its discriminant is $`-212`$, while that of $`f`$ is $`-848`$. The order $`\mathbb Z[u]`$ is maximal, since the only possible larger index is two and $`-53`$ is impossible as a field discriminant modulo four. The Minkowski bound is $`(4/\pi)(6/27)\sqrt{212}<5`$. There is no prime of norm three, since 3 is inert. At two the polynomial of $`u`$ reduces to $`x^2(x+1)`$, giving two primes of norm two, both principal by the norms of $`u,1+u`$. This proves class number one.

The map
```math
E_d(\mathbb Q)/2E_d(\mathbb Q)
                          \longrightarrow K^\times/K^{\times2},
                       \qquad (x,y)\longmapsto x-d\theta
```
is injective with identity sent to one. For the homomorphism use the three intersections with a line and evaluate the cubic minus the square of the line at $`d\theta`$, including tangents by multiplicity. Vertical lines give a square. For injectivity, if $`x-d\theta`$ is a square, choose the three conjugate square roots $`r_j`$ with product $`-y`$. The roots can all be negated for this choice. Writing $`s_1=\sum r_j,\ s_2=\sum_{i<j} r_i r_j`$, the point $`(x+s_2,-y-s_1s_2)`$ is a rational half, as the tangent formula verifies.

For each rational point the image has even valuations everywhere at finite primes. The norm is $`y^2`$. A negative valuation of $`x`$ over the rationals is even by the monic cubic, and then all valuations of $`x-d\theta`$ above that prime are even. For $`x`$ integral at an odd $`p\ne3`$, a positive valuation can occur at only one prime over $`p`$, of residue degree one. Indeed $`\theta`$ must reduce to $`x/d`$ and the index of $`\mathbb Z[\theta]`$ is two. This also applies at the repeated root modulo 53. The norm forces even valuation. At 3 use inertness and the odd residue degree. At two the two primes have residue degree one and the residues of $`\theta`$ are 0 and 1, by its even norm and the simple root 1 of $`f\bmod 2`$. Since $`d`$ is odd, at most one prime contributes. This proves the claim.

Consequently the image is represented by units of positive norm. The cubic has one real place, one complex place and unit rank one. The sign unit $`-1`$ has negative norm, so the positive-norm units modulo squares have order two. As there is no rational two-torsion, each rank is at most one and hence exactly one by (3).

## 3. Saturating the rational points

Each $`Q_d`$ is odd in its rank-one lattice. Indeed the simple root 5 of $`f`$ modulo 61 gives a place where all four values $`x(Q_d)-5d`$ are nonsquares. They are $`-2,7,10,10`$ respectively. This checks their nonzero descent classes independently of the rank bound.

For the odd index, put $`H(x)=\max(|X|,|Z|)`$ for a reduced abscissa $`x=X/Z`$, and let $`\widehat h`$ be the full logarithmic $`x`$-height. Duplication on $`E_d`$ is represented by
```math
\begin{split}
    F&=X^4+8d^2X^2Z^2+64d^3 XZ^3+48d^4 Z^4,\\
    G&=4(X^3 Z+dX^2 Z^2-4d^2 X Z^3-8d^3 Z^4).
 \end{split}
```
On rational points the common factor is at most 16. To see this, no prime dividing $`Z`$ can divide $`F`$. At an odd common prime the identity
$`F=f_d'(x)^2-4(2x+d) f_d(x)`$ at $`Z=1`$, with $`f_d`$ the cubic of $`E_d`$, forces a repeated root. At 53 the repeated root on the base is 30, with $`f(30)\equiv2491\bmod53^2`$ of valuation one. The twist scales this by the unit $`d^3`$, and adding a multiple of 53 to the root changes no value modulo $`53^2`$. Thus no local point reduces there. At 3 when $`3\mid d`$, a possible common root would have $`3\mid x`$ locally and $`f_d(x)`$ of valuation three by irreducibility of the rescaled cubic modulo 3. At two odd $`X`$ gives odd $`F`$. For even $`x`$, $`x\equiv0\bmod4`$ gives cubic valuation three, while $`x\equiv2\bmod4`$ gives valuation two, so the power in $`G`$ is at most four.

At infinity the bound
```math
H(x)^4/64\le\max(|F|,|G|)\le5689 H(x)^4
```
follows as follows. The upper bound is the sum of the absolute coefficients. For $`x/d\ge0`$, the first and last terms of $`F`$ already suffice. For $`x/d=-w<0`$ divide by $`Z^4`$. When $`0\le w\le4`$, the cubic factor $`w^3-w^2-4w+8=4+(w-1)(w-2)(w+2)`$ is at least three, so $`G`$ in absolute value is at least $`12|d|^3`$. Use $`|d|\le3`$ and $`\max(1,|x|)\le4|d|`$. For $`w\ge4`$, the expression $`1+8/w^2-64/w^3+48/w^4`$ is at least $`1/4`$, using $`4\le w\le5`$ and $`w\ge5`$ separately. This gives the lower bound using $`F`$.

Telescoping under duplication gives
```math
\log H(x)-\tfrac13\log1024
                    \le\widehat h\le \log H(x)+\tfrac13\log5689 .     \tag{4}
```
If $`Q_d`$ had index at least three, a generator would have height at most $`\widehat h(Q_d)/9`$ and hence
```math
H(x)^{27}\le 25^3\,5689\,1024^9<22^{27}.
```
The rational denominators are squares. Directly enumerating $`|X|\le21,\ Z=b^2,\ 1\le b\le4`$ with $`\gcd(X,b)=1`$, and checking the integral cubic numerator for a square, gives
```math
\begin{array}{c|l}
      d&x\\ \hline
      1&3\\
      -1&-2,\ -7/16,\ 1,\ 2,\ 14\\
      3&\varnothing\\
      -3&-5.
 \end{array}
```
Each listed point is a multiple of $`Q_d`$ up to sign. For $`d=-1`$ the displayed order corresponds to multiples $`2,6,3,1,4`$. This excludes any larger index and proves that all four projectors in (3) are primitive.

## 4. The integral field lattice

Here is a short argument for the lattice assertion, also illustrating (3) of [`incidence-character-lattice.md`](incidence-character-lattice.md). The two-torsion of $`E`$ has no nonzero invariants over $`L`$. Thus restriction on $`H^1(\mathbb Q,E[2])`$ to $`L`$, and to each quadratic subfield, is injective by inflation–restriction. For any $`R\in E(L)`$, and any two characters $`\chi,\psi`$, the identity
```math
(N_\chi+N_\psi)R=2(R+\epsilon_\chi(\sigma)\sigma R)
```
holds with $`\sigma`$ the nonidentity element where their signs agree. After twisting by the first character the point inside the parentheses is defined over the quadratic subfield of their product. The two projector Kummer classes therefore agree by injective restriction. This applies in particular to (3), whose common Kummer class is nonzero.

By primitivity write $`N_dR=n_d Q_d`$. Since the four Kummer classes for $`R`$ coincide, the integers $`n_d`$ all have the same parity. Subtract $`P`$ from $`R`$ if necessary to make them all even, and write $`n_d=2k_d`$. Then
$`2R=\sum k_d Q_d`$ since there is no torsion. The common Kummer class of the $`Q_d`$ remains nonzero over $`L`$, so $`\sum k_d`$ is even. For every $`\sigma\in G`$ the integer $`\sum_d\epsilon_d(\sigma) k_d`$ is also even. Therefore the coefficients of
```math
R=\tfrac12\sum_d k_d N_d P
```
in the four conjugates of $`P`$ are integers. This proves (1), since the four projectors are independent. The change from the orbit basis to the projectors is the tensor square of the order-two character matrix, with Smith diagonal $`1,2,2,4`$. Each rational height is multiplied by four over $`L`$ and different characters are orthogonal. Hence
```math
R(E/L)=\frac{4^4}{16^2}\prod_d R(E_d/\mathbb Q)
                                      =\prod_d R(E_d/\mathbb Q).     \tag{5}
```

## 5. Rational local factors and analytic certificates

The minimal integral models in §1 have discriminant $`-2^8\cdot53\,d^6`$. At 53 the reduction is $`I_1`$. When $`3\mid d`$ the fiber at 3 is $`I_0^*`$ with one rational component in the component group, by the irreducible residual cubic. At two put $`y=y'+x`$, giving coefficients
```math
(2,d-1,0,-4d^2,-8d^3).
```
The cubic in Tate's algorithm reduces to $`z^3+z+1`$ for $`d\equiv1\bmod4`$, giving type $`I_0^*`$ with component number one. For $`d\equiv3\bmod4`$ it is $`(z+1)^3`$. Translate $`x`$ by 2. Then $`a_3=4,\ a_4=-4d^2+4d+8,\ a_6=4(d+1)(1-2d^2)`$. The residual quadratic $`z^2+z-a_6/16`$ has distinct roots, split at $`d=-1`$ and irreducible at $`d=3`$. This gives type $`IV^*`$ with component number three and one respectively. The conductors and finite component products are thus
```math
\begin{array}{c|rrrr}
        d&1&-1&3&-3\\ \hline
        N_d^{\rm cond}&848&212&1908&7632\\
        C_d=\prod_p c_p(E_d)&1&3&1&1.
  \end{array}
```

Write $`h=2\pi/\sqrt{N_d^{\rm cond}}`$ and let $`a_n`$ denote the modular coefficients for that row. The script computes them from the point counts and Euler recurrences, with zero coefficient at additive primes. The function
```math
F(u)=u\sum_{n\ge1}a_n e^{-hnu}
```
satisfies $`F(1/u)=w F(u)`$ for the functional equation sign $`w`$. The certified interval for $`F'(1)`$ excludes zero in each row, forcing $`w=-1`$. The folded Mellin integral then gives
```math
L'(E_d,1)=2\sum_{n\ge1}\frac{a_n}{n}
                                  \int_1^\infty e^{-hnu}\frac{du}{u}.
```
This follows by differentiating the folded powers $`u^s-u^{-s}`$ at $`s=0`$ and integrating by parts. The rank is exactly one by the positive intervals below.

All intervals and lower bounds in this table are in **thousandths**, rounded outwards. Put $`\Omega_d`$ for the full real period and $`R_d=\widehat h(Q_d)`$. The final column is strictly less than twice the rational arithmetic prediction with Tate–Shafarevich order one.
```math
\begin{array}{c|rrr}
    d & 1000 F'(1)&1000 L'(E_d,1)&
                             \text{lower bound for }2000\Omega_d C_d R_d\\ \hline
    1 &(2402,2404)&(2321,2565)&4327\\
   -1 &(1070,1072)&(1081,1266)&1529\\
    3 &(2097,2099)&(2963,3214)&5420\\
   -3 &(4682,4683)&(4832,5158)&6608
 \end{array}                                                       \tag{6}
```

Here are reproducible error details.

* The derivative at the fixed point uses 400 terms $`a_n(1-hn)e^{-hn}`$. Write $`z=94/100`$, so $`0.07<h<1`$ and $`e^{-h}<z`$. By $`|a_n|\le\sqrt n\tau(n)\le2n`$ the omitted tail costs at most $`4\cdot401^2 z^{401}\cdot20`$, since $`z(402/401)^2<0.95`$.
* For the central derivative retain $`n\le256`$. Use the left and right rectangles of width $`1/16`$ on the decreasing kernel $`e^{-hnu}/u`$ up to $`u=\lfloor256\cdot16/n\rfloor/16`$. At the endpoint $`nu\ge128`$. Using $`\int_1^\infty e^{-xv}dv/v\le e^{-x}/x`$, the two tails together cost at most
```math
\frac{4\cdot256\,z^{128}}{128\cdot0.07}
              +\frac{4 z^{257}}{257\cdot0.07(1-z)}.
```
  Use $`3.14159265<\pi<3.14159266`$ by the alternating series in Machin's formula, and integer square roots at scale $`10^8`$. The alternating exponential series through degrees 9 and 10 encloses $`e^{-h/16}`$ at the appropriate endpoints. Products and rectangle divisions are rounded outwards to multiples of $`10^{-18}`$.
* The height lower bound follows by applying (4) to $`2^5Q_d`$ and dividing by $`4^5`$. In the displayed order the rational lower bounds are $`158263,10879,346909,246721`$ divided by $`102400`$. The script uses the integer bit length and $`\log2>0.69`$ by the first two terms of the series at $`\operatorname{arctanh}(1/3)`$.
* For $`d=\pm1`$ let $`\alpha`$ be the real root of $`f`$, between 2.28 and 2.29. The substitution $`x=d\alpha+u^2`$ gives
```math
\Omega_d=2\int_0^\infty
         \frac{du}{\sqrt{u^4+d(3\alpha+1)u^2+3\alpha^2+2\alpha-4}} .
```
  For $`d=1`$ the denominator is less than $`u^2+5`$, giving $`\Omega_1>7/5`$. For $`d=-1`$ use the consecutive endpoints $`0,1,3/2,2,9/4,5/2,3`$. On the six intervals the denominator is less than $`5,4,2,2,3,6`$ respectively by convexity of the radicand as a function of $`u^2`$ and the root bounds. On the tail it is less than $`u^2`$. This gives $`\Omega_{-1}>12/5`$. For $`d=\pm3`$ divide the corresponding bound by $`7/4>\sqrt3`$.

Since the rational torsion is trivial, the low-rank leading formula now gives
```math
0<\#\operatorname{Sha}(E_d/\mathbb Q)
                     =\frac{L'(E_d,1)}{\Omega_d C_d R_d}<2 .
```
Thus all four orders are one under that input. The arithmetic saturation in §3 is essential for this inference.

## 6. Local comparison over the field

Put $`F=\mathbb Q(\sqrt{-3})`$. Use the quadratic isogeny formula from §5 of [`incidence-character-overlap.md`](incidence-character-overlap.md), with finite Tate–Shafarevich groups. For the two partners $`J,J'`$ over $`K`$ and a quadratic extension $`K'/K`$, write $`W=R\#\operatorname{Sha}/\#\text{torsion}^2`$. The formula gives
```math
W(J/K')=2^\Delta W(J/K)W(J'/K)
```
where $`\Delta`$ is the sum of all local binary norm codimensions. Finiteness ascends by the sum isogeny. In this example every local codimension in all three steps vanishes.

First apply the formula to $`E,E_{-1}`$ separately over $`F/\mathbb Q`$. At infinity both real groups are connected. At the ramified odd prime 3 the reduction has odd order by the absence of roots in the cubic, so the norm is onto using doubling on the reduction and the formal group. At the unramified nonsplit places the norm is onto on connected integral points, by Lang's theorem and surjectivity of the residue trace on the formal filtration. The components at 53 are trivial. At two the base component numbers are one and three, so doubling on these components is onto. Thus both first-step exponents are zero.

For $`L/F`$, with $`L=F(i)`$, the only possible nonzero contribution is at two. Let $`k`$ be the completion of $`F`$ there, the unramified quadratic extension of $`\mathbb Q_2`$, and $`l=k(i)`$. Write $`\pi=1+i`$. Then $`\pi`$ is a uniformizer by $`\pi^2-2\pi+2=0`$ and $`1,i`$ is an integral basis over $`k`$. The substitution $`x=\pi^2 X,\ y=x+\pi^3 Y`$ yields
```math
Y^2+(1-i)XY=X^3+X-i.
```
This is minimal with discriminant valuation four. At $`X=1+u,\ Y=1+u+v`$, the coefficients become $`a_1=a_3=3-i,\ a_2=1+i,\ a_4=2i,\ a_6=0`$. Their valuations give type $`IV`$ with split residual quadratic since $`a_3/\pi`$ is a unit and $`a_6=0`$. Hence the component order over $`l`$ is three. Over $`k`$ the orders of $`E,E_{-1}`$ remain one and three, since the first residual cubic remains irreducible over $`\mathbb F_4`$ and the second residual quadratic is already split.

Use measures for minimal differentials with the integer ring of each local field of measure one. All three reductions are additive, so the corresponding full point volumes are $`1,3,3`$. Indeed the smooth part of an additive reduction has the residue cardinality, and the formal kernel has reciprocal volume. For
```math
E(k)\times E_{-1}(k)\ \longrightarrow E(l)
```
by addition, the differential in these coordinates is $`\pi(1,\pm i)`$, since the twist identification scales the original differential by $`\pm i`$ and the minimal differential over $`l`$ is $`\pi`$ times the original. The absolute determinant over $`k`$ is $`|N_{l/k}\pi|_k=|2|_k=1/4`$. With $`u=\#E(k)[2]`$ the kernel has order $`u`$, so the image volume is $`3/(4u)`$. Its index is $`4u`$. By the norm, this same index is
```math
[N E(l):2E(k)]=[E(k):2E(k)]=4u .
```
For the first identification the kernel of the norm is precisely the anti-invariant group and the invariant summand has norm equal to the doubles. The last index follows by multiplication by two on the local Lie group. Thus the norm is onto, as required.

It follows by (5), the three zero exponents and trivial torsion that
```math
\#\operatorname{Sha}(E/L)=
                        \prod_d\#\operatorname{Sha}(E_d/\mathbb Q).
```
In particular under the rational rank-one leading input the field group is trivial.

## 7. The field period

The displayed dyadic change of variables gives a global minimal differential $`\pi\,dx/(2y)`$ over $`L`$, since $`\pi`$ is a unit elsewhere and the other ramified prime 3 has good reduction. The only finite component contribution is three at the unique place above two. The square root of the discriminant of $`L`$ is 12 by conductor-discriminant. The original cubic has one real root, so the period lattice has area $`\Omega_E^+\Omega_E^-/2`$, with both real and anti-invariant groups connected. At each complex place use twice the area. The change of differential multiplies the area by two at both places. Thus
```math
\Omega_{E/L}=\frac{4(\Omega_E^+\Omega_E^-)^2}{12}
                         =\prod_d\Omega_d .
```
For the rational equality, all four explicit models are minimal and twisting scales the real or anti-invariant period by $`1/\sqrt{|d|}`$. The finite product of the four rational component numbers is three, agreeing with the field product. Artin factorization gives analytic rank four and
```math
\frac{L^{(4)}(E/L,1)}{4!}=\prod_d L'(E_d,1).
```
Combining the rational rank-one formulas, the trivial groups and (5) proves (2).

The example attains the full index 16 through a single integral orbit. The analytic factorization uses four rank-one rational constituents. It does not prove a higher-rank leading formula for a rational constituent of rank two or more.
