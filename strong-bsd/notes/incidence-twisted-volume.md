# Quadratic characters of the incidence volume

Let $`E/\mathbb Q`$ be given by an integral short Weierstrass model
```math
Y^2=f(X)=X^3+AX+B,
```
not necessarily minimal, and take $`T=(t_0,s_0)\in E(\mathbb Q)`$ with $`2T\ne O`$. Use the smooth $`(2,2)`$ model given by $`P\mapsto(x(P),x(P-T))`$. We study one adelic integral of this model, without using the affine recurrence. The inputs on local volumes are the minimal differential conventions of [`incidence-bad.md`](incidence-bad.md) and [`incidence-tower.md`](incidence-tower.md).

For a positive squarefree $`d`$ subject to the finitely many local conditions below, multiply the integrands at all places by Hilbert symbols $`(d,F)_v`$. Their product at every rational off-incidence pair is one by reciprocity. The continued integrals, on the other hand, have exact leading terms
```math
\boxed{\displaystyle
 \mathcal V_d(u)=\epsilon_d\frac{V(E^{(d)})}{C(E^{(d)})}\,
                        u^{-r_a(E^{(d)})}(1+O_{E,T,d}(u)),\qquad
 \epsilon_1=1,\quad \epsilon_d=-1\ (d>1).}                          \tag{1}
```
Here $`r_a`$ is the order of vanishing of the elliptic $`L`$-function at one, $`C`$ its first nonzero Taylor coefficient and $`V(E')=\Omega_{E'}\prod_p c_p(E')`$ for the rational minimal differential. No rank equality, finiteness of the torsor group, zero-location assertion or leading-term formula is used. Section 6 gives a ratio for all characters of the same multiquadratic field in which the elliptic leading coefficients cancel. Section 7 shows that the continued average of a finite family of these characters can be negative arbitrarily close to $`u=1`$ from below.

## 1. Equation and measures

The scaling of the equation matters at the ramified primes. Use the bihomogenization of
```math
\begin{split}
   B_0(X)&=(X-t_0)^2(X+t_0)-f(X)-f(t_0),\\
   F(X,W)&=(X-t_0)^2 W^2+2B_0(X)W+
                         \frac{B_0(X)^2-4s_0^2 f(X)}{(X-t_0)^2}.
 \end{split}                                                       \tag{2}
```
The last expression is polynomial by the value and derivative at $`t_0`$. The addition formula gives $`(X-t_0)^2 W+B_0(X)=2s_0 Y`$ at $`W=x(P-T)`$. Its discriminant in $`W`$ is $`16s_0^2 f(X)`$ with the fourth branch at infinity. The product map embeds the curve because the involutions $`-P,2T-P`$ identify no common distinct pair and have no common fixed point. In particular $`F`$ defines the smooth incidence model. Its residue differential is, up to sign,
```math
\omega_F=\frac{dX}{4s_0Y}=a_F\omega_E
```
for a nonzero rational $`a_F`$ and a rational minimal differential $`\omega_E`$.

Take a finite set $`S`$ containing 2, 3, every bad prime, the primes where the short model is not integral minimal, and all exceptions to the good smooth reductions of (2), the two projections, the integrality of $`t_0`$, and $`s_0,a_F`$ being units. We assume $`d`$ is a square in $`\mathbb Q_p^\times`$ at every $`p\in S`$. Thus $`d`$ is prime to $`S`$, $`d\equiv1\bmod8`$, and if $`d>1`$ it is a positive fundamental discriminant. Write $`\chi=\chi_d`$ for the corresponding primitive quadratic Dirichlet character, and for $`d=1`$ take the trivial character of conductor one.

Use primitive unit representatives at each finite place, Euclidean unit representatives at infinity. At a finite prime take the raw projective measure $`d\ell_p`$ of mass $`1+p^{-1}`$, given by $`dx/\max(1,|x|_p)^2`$ in the affine coordinate with unit-volume integers. At infinity use $`d\ell_\infty=dx/(1+x^2)`$, of mass $`\pi`$. For $`\Re u>0`$ put
```math
I_{v,d}(u)=\int_{\mathbb P^1(\mathbb Q_v)^2}
    |F|_v^{u-1}\,(d,F)_v\, d\ell_v\, d\ell_v .
```
The value on $`F=0`$ may be ignored. The Hilbert symbol is unchanged by projective rescaling, since the two degrees are even. At the real place it is one. Define
```math
\begin{split}
    J_{\infty,d}(u)&=\frac{u}{2}I_{\infty,d}(u),\\
    J_{p,d}(u)&=\frac{(1-\lambda)(1-z)}
                       {(1-\lambda z)(1-\lambda z^2)}
                  I_{p,d}(u),\qquad z=p^{-u},\quad\lambda=p^{-1},\\
    \mathcal V_d(u)&=J_{\infty,d}(u)\prod_p J_{p,d}(u).
 \end{split}                                                       \tag{3}
```
The product starts at $`\Re u>1`$. The factors from $`S`$ and infinity extend holomorphically to a neighborhood of zero with
```math
J_{\infty,d}(0)=|a_F|_\infty\Omega_E,\qquad
  J_{p,d}(0)=|a_F|_p\,c_p(E)L_p(E,1)^{-1}\quad(p\in S).             \tag{4}
```
Indeed the character is trivial there. Use $`F`$ as one coordinate close to its smooth zero locus, covering by finitely many charts. The integral in this coordinate has real residue $`2`$, and at a finite place its singular factor is $`(1-\lambda)/(1-z)`$. In affine charts the unit-representative denominators in $`|F|^{-1}`$ cancel the projective denominators. The tangential measure at the pole is $`|\omega_F|_v`$, since changing a local defining function by a unit gives the same normal-coordinate calculation with the absolute Jacobian. Over the reals subtracting the value of a smooth cutoff at the normal origin leaves an integral regular near zero, and at a finite prime the cutoff can be chosen locally constant. Integrating the minimal differential gives (4).

## 2. Good unramified primes

For $`p\notin S,\ p\nmid d`$, set $`y=\chi(p)z`$,
```math
n_p=\#E(\mathbb F_p),\quad a_p=p+1-n_p,\quad
 \omega=\frac{n_p/p}{(1+\lambda)^2},\quad
 F_p(y)=1-\lambda a_p y+\lambda y^2 .
```
Use the probability measure $`dm_p=(1+\lambda)^{-2}d\ell_p\,d\ell_p`$. The incidence depth $`D=v_p(F)`$ satisfies
$`\Pr(D\ge j)=\omega p^{-j}`$ for $`j\ge1`$ by smooth lifting. The unramified character is $`\chi(p)^D`$. Summing over depth gives
```math
I_{p,d}(u)=(1+\lambda)^2
       \left(1+\omega\frac{y-\lambda}{1-y}\right)
   =\frac{(1+\lambda)(1-\lambda y)-\lambda a_p(y-\lambda)}{1-y}.
                                                                    \tag{5}
```
In particular $`J_{p,d}=1+O_{u_0}(p^{-3/2}+p^{-u_0})`$ for $`\Re u\ge u_0>1`$.

For a single argument $`y`$ put
```math
\mathcal R_p(y)=
    \frac{(1-\lambda)((1+\lambda)(1-\lambda y)-\lambda a_p(y-\lambda))}
              {(1-\lambda y)(1-\lambda y^2)F_p(y)} .
```
Then, using $`y^2=z^2`$,
```math
J_{p,d}(u)=
   \frac{1-z}{1-\chi(p)z}\frac{1-\lambda\chi(p)z}{1-\lambda z}
           L_p(E^{(d)},1+u)^{-1}\,\mathcal R_p(\chi(p)z).           \tag{6}
```
The residual factor equals one at both $`y=1`$ and $`y=-1`$. More explicitly,
```math
\mathcal R_p(y)-1=
 \frac{\lambda(1-y^2)
   \left[\lambda a_p(1+y-\lambda(1+y^2))-\lambda(1+y^2)(1-\lambda y)\right]}
  {(1-\lambda y)(1-\lambda y^2)F_p(y)}.                            \tag{7}
```
By Hasse, on $`\Re u\ge-\delta`$ with any fixed $`0<\delta<1/6`$, the denominators are bounded away from zero and (7) is $`O_\delta(p^{-3/2+3\delta})`$. The residual product over good unramified primes is therefore holomorphic near zero with value one. This argument also continues it from the initial half-plane.

## 3. Good primes ramified in the quadratic extension

At $`p\mid d`$, write $`b_p=|E[2](\mathbb F_p)|`$. We have
```math
I_{p,d}(u)=b_p/p.                            \tag{8}
```
To prove this, on the residue cells meeting $`F=0`$ take $`F`$ as a local coordinate, with absolute Jacobian one in integral charts by smooth reduction. The Hilbert symbol on units is the quadratic character of $`\mathbb F_p^\times`$. Its integral on every valuation shell is zero, so all such cells contribute zero. The other cells have mass $`p^{-2}`$ in the raw measures and contribute the Legendre symbol of the value of (2). Thus the desired sum is $`p^{-2}`$ times the projective character sum of the binary quadratic in the second variable, summed over the first variable.

A nonsingular binary quadratic has projective character sum zero. For example with unit leading coefficient, completing the square gives an affine sum equal to the negative of the Legendre symbol of the leading coefficient, canceled by the term at infinity. The affine calculation counts solutions of $`z^2-w^2=c\ne0`$ by factoring the left side. A change of coordinates handles any other nonsingular quadratic. At a branch direction the polynomial is a scalar times a square and the sum equals $`p`$ times the character of the scalar. In (2) the leading coefficient is a square at every branch point and nonzero there. At finite roots of $`f`$ this uses $`f(t_0)=s_0^2\ne0\bmod p`$, and at infinity the leading coefficient is one. All $`b_p`$ rational branch directions therefore contribute $`p`$. This proves (8).

The twist at this prime has additive reduction, $`L_p(E^{(d)},1+u)=1`$, and
```math
c_p(E^{(d)})=b_p .                        \tag{9}
```
Here is a volume check. In the short model $`Y_d^2=X_d^3+d^2AX_d+d^3B`$ the discriminant has valuation six, so this is minimal at $`p\ge5`$, with cuspidal reduction. Over $`L=\mathbb Q_p(\sqrt d)`$ the map $`(X,Y)\mapsto(dX,d\sqrt d\,Y)`$ identifies the twist points over $`\mathbb Q_p`$ with the points of $`E(L)`$ anti-invariant for the nontrivial automorphism. Their reductions lie in $`E[2](\mathbb F_p)`$ since the residue field is unchanged. Every such point lifts by the unramified two-torsion of the good curve. At the origin the parameter $`v=-X/Y`$ identifies the anti-invariant reduction kernel with $`\sqrt d\,\mathbb Z_p`$, since negation sends $`v`$ to $`-v`$. The short minimal differential on the twist pulls back to $`1/\sqrt d`$ times the original short differential. The latter is a unit times $`dv`$ on the formal disk, and the kernel thus has volume one in the coordinate $`v/\sqrt d`$ over $`\mathbb Q_p`$. The minimal volume formula proves (9).

Outside $`S\cup\{p:p\mid d\}`$ both short models have good reduction and are minimal. At $`S`$ the two short equations are related by the displayed map with $`d`$ locally a unit square. The ratios of minimal to short differentials for the two curves consequently have equal absolute value at every finite prime. Their rational quotient is a sign. As $`d>0`$, the real isomorphism therefore gives $`\Omega_{E^{(d)}}=\Omega_E/\sqrt d`$. In particular
```math
V(E^{(d)})=\frac{V(E)}{\sqrt d}\prod_{p\mid d} b_p.        \tag{10}
```

## 4. The sign of the continued volume

At every finite prime factor out the first two ratios and the inverse local elliptic factor of (6), using $`\chi(p)=0`$ at $`p\mid d`$. The remaining local expression is
```math
R_{p,d}(u)=
 \frac{(1-\lambda)(1-\chi(p)z)}
      {(1-\lambda\chi(p)z)(1-\lambda z^2)}
          I_{p,d}(u)L_p(E^{(d)},1+u).
```
At the good unramified primes this is $`\mathcal R_p(\chi(p)z)`$. At $`p\in S`$, $`R_{p,d}(0)=|a_F|_p c_p(E)`$, and at $`p\mid d`$ it is $`b_p/p`$ by (8). Define
```math
R_d(u)=J_{\infty,d}(u)\prod_p R_{p,d}(u).
```
Normal convergence as above and the product formula for $`a_F`$ prove
```math
R_d(0)=V(E)\prod_{p\mid d}\frac{b_p}{p}
                              =V(E^{(d)})/\sqrt d .                \tag{11}
```
Multiplication in the original absolute domain and meromorphic continuation now give
```math
\boxed{\displaystyle
 \mathcal V_d(u)=
    \frac{L(u,\chi_d)}{\zeta(u)}
    \frac{\zeta(1+u)}{L(1+u,\chi_d)}
    \frac{R_d(u)}{L(E^{(d)},1+u)}.}                               \tag{12}
```
At $`d=1`$ the two ordinary ratios cancel identically. For $`d>1`$ the character is primitive, even and real with root number one. Its functional equation and the positive quadratic Gauss sum give
```math
2 L'(0,\chi_d)=\sqrt d\, L(1,\chi_d).
```
For clarity this follows by evaluating the completed function
$`(d/\pi)^{s/2}\Gamma(s/2)L(s,\chi_d)`$ at zero and one. Using $`\zeta(0)=-1/2`$ and $`\operatorname{Res}_{s=1}\zeta(s)=1`$, the product of the two ordinary ratios in (12) tends to $`-\sqrt d`$. This proves (1), including the negative sign. Equivalently it is the zero of $`1/\zeta(u)`$ at $`u=1`$ that prevents retaining the sign by continuity from the original domain. No interchange of an infinite product and its individual central limits is made.

## 5. What rational values can see

For the same rational pair $`(v,w)`$ with $`F(v,w)\ne0`$, the values at projective unit representatives differ from the rational equation value by squares in each local field. In particular
```math
\prod_{\nu}(d,F)_\nu=1,\qquad
 \prod_{\nu} |F|_\nu^{u-1}(d,F)_\nu=(L(v)L(w))^{2-2u}.                     \tag{13}
```
In this display the product index runs over all places and $`L(v),L(w)`$ are primitive Euclidean lengths. Indeed choose primitive integer columns at all finite places. At infinity the two unit rescalings divide $`F`$ by $`L(v)^2L(w)^2`$. Apply Hilbert reciprocity and the ordinary product formula. The finite products of the raw integrand at each rational pair have only finitely many nonunit factors. Equation (13) concerns these raw values and does not multiply the scalar factors of (3) over all primes at a point.

For example the rational off-incidence sum over separately split directions with any of the finite Selmer masks of §6 of [`incidence-discriminant.md`](incidence-discriminant.md), weighted by $`L(v)^{-2}L(w)^{-2}`$ times (13), is independent of $`d`$. It converges absolutely on $`\Re u>0`$ by the sparse height estimate there. The result also holds with the same rational functions and a fixed finite height cutoff, with or without splitting. On the other hand for any two admissible twists $`d,e`$ the volume ratio satisfies
```math
\frac{\mathcal V_d(u)}{\mathcal V_e(u)}
     \ \sim\
  \frac{\epsilon_d}{\epsilon_e}
  \frac{V(E^{(d)}) C(E^{(e)})}{V(E^{(e)}) C(E^{(d)})}\,
                 u^{r_a(E^{(e)})-r_a(E^{(d)})}.                   \tag{14}
```
The ordinary factors at ramified primes in (12) must be retained for this comparison. In particular taking the product on rational points before integrating loses the distinction among the characters.

There is also a finite positivity check. Let $`\mathcal D`$ be a finite subgroup of admissible square classes, written with positive squarefree representatives. For any finite collection of places the average over $`d\in\mathcal D`$ of the products of local Hilbert symbols is precisely the indicator that the resulting character of $`\mathcal D`$ is trivial. For real $`u>1`$, integrating and using the common positive convergence factors gives
```math
0\le |\mathcal D|^{-1}\sum_{d\in\mathcal D}\mathcal V_d(u)
                                              \le\mathcal V_1(u).
```
Pass from finite products to this assertion by absolute convergence of the finitely many volume products. The argument gives no positivity bound for their meromorphic continuations near zero.

## 6. All characters of one multiquadratic field

Let $`K`$ be the compositum of $`\mathbb Q(\sqrt d)`$ for the subgroup $`\mathcal D`$ in §5 and put $`g=[K:\mathbb Q]=|\mathcal D|`$. Every real place is split and every $`p\in S`$ is split completely. Define $`\mathcal V_{E/K}(u)`$ using the untwisted integrals of (3) on the same equation over $`K`$, replacing $`p`$ by the residue cardinality at each finite place and multiplying the product by $`|\Delta_K|^{-1/2}`$. This is the discriminant convention for the rational restriction of scalars. Put
```math
V(E/K)=|\Delta_K|^{-1/2}\Omega_E^g\prod_{w<\infty} c_w(E/K).
```
The minimal differential $`\omega_E`$ over $`\mathbb Q`$ remains minimal at every finite place, by good reduction away from $`S`$ and splitting at $`S`$. Repeating (4)–(7) with the trivial character gives
```math
\mathcal V_{E/K}(u)L(E/K,1+u)\longrightarrow V(E/K).
```
At a rational prime outside $`S`$ the representation of the decomposition group through the unramified quotient gives the factorization
```math
L(E/K,1+u)=\prod_{d\in\mathcal D} L(E^{(d)},1+u).
```
Explicitly, if the inertia order is $`e`$ and the residue degree $`f`$, there are $`g/e`$ characters trivial on inertia. Their Frobenius values run over the $`f`$-th roots of unity with equal multiplicity $`g/(ef)`$. Multiplying their Euler factors gives $`g/(ef)`$ copies of the good factor for Frobenius to the $`f`$-th power. The other characters are ramified with trivial local Euler factor by (9). At the split exceptional places all factors agree. This also supplies the indicated continuation near one.

All ramified primes of $`K`$ are odd and tame, with inertia order two. At such a prime exactly $`g/2`$ of the discriminants $`d`$ are divisible by $`p`$. Its exponent in $`|\Delta_K|`$ is $`g/2`$ by the tame different formula. Hence
```math
|\Delta_K|=\prod_{d\in\mathcal D} d,\qquad
 V(E/K)=\frac{V(E)^g}{\sqrt{|\Delta_K|}}.
```
Together with (10)–(12) this gives the unconditional relative limit
```math
\boxed{\displaystyle
       \lim_{u\to0}
       \frac{\prod_{d\in\mathcal D}\mathcal V_d(u)}
                         {\mathcal V_{E/K}(u)}
       =(-1)^{g-1}\prod_{p\mid\Delta_K}|E[2](\mathbb F_p)|^{g/2}.}    \tag{15}
```
For the trivial group take the empty product as one. At every base rational pair, the raw global integrand over $`K`$ is the $`g`$-th power of (13) because of the $`g`$ real embeddings and the normalized finite absolute values. The product of the $`g`$ raw rational integrands over $`\mathbb Q`$ agrees with it identically. Thus (15) is a ratio of continued volumes even when the two sides agree pointwise on all base rational pairs before the normalizations.

There is a further finite-group consequence. For fixed real $`u>1`$, normalize the character products by $`\mathcal V_1(u)`$. Orthogonality gives a probability distribution on the dual of $`\mathcal D`$ as in §5. Where the meromorphic functions are defined, the sum of the continued coordinates is still one. No continuation of nonnegativity follows. In particular (15) cancels all the elliptic leading coefficients by factorization over a common field. It gives no equation for the remaining absolute coefficient $`C(E)`$ in (1) with $`d=1`$. Proving the strong leading-term comparison for that factor remains open.

## 7. Finite character averages have real zeros approaching one

Let $`\mathcal D_X`$ be the group generated by all admissible $`d\le X`$, and put
```math
A_X(u)=\frac1{|\mathcal D_X|}
                                    \sum_{d\in\mathcal D_X}\mathcal V_d(u).
```
This is the average with all positive coefficients used in §5. We prove that for some fixed $`c_0>0`$, and all sufficiently large $`X`$,
```math
A_X(1)>0,\qquad A_X(1-c_0/\log X)<0.                    \tag{16}
```
In particular these finite averages have real zeros in intervals approaching one from below. They need no continuation of an elliptic $`L`$-function past its region of absolute convergence for this assertion. Every raw rational product is still the same by (13).

Set $`\eta=1/1000`$ and take real $`1-\eta\le u\le1`$. The untwisted $`\mathcal V_1(u)`$ is positive, continuous and bounded on this interval. For $`d>1`$, (12) gives
```math
\mathcal V_d(u)=-(1-u)B_d(u)L(u,\chi_d),
 \qquad
 \frac{\varphi(d)}{d^2}\ll_{E,T,S} B_d(u)
               \ll_{E,T,S}\frac{\prod_{p\mid d}b_p}{d}.           \tag{17}
```
Here $`\varphi`$ is Euler's totient and $`B_d`$ is positive and continuous up to one. Indeed the sign comes from $`1/\zeta(u)`$, and the other Dirichlet and elliptic functions in (12) have uniform upper and lower bounds by absolute Euler convergence. At the unramified primes (7) is uniformly summable, and the individual residual factors are positive. For $`y=-z`$ this last statement follows already from
```math
1+z-\omega(z+\lambda)
    \ \ge\ \frac{(1-\lambda)(1-z)}{1+\lambda}>0
```
using $`n_p\le2(p+1)`$. The factors at $`S`$ and infinity are fixed and positive. At $`p\mid d`$ the residual factor is
$`(b_p/p)(1-\lambda)/(1-\lambda z^2)`$, proving the indicated bounds.

Call $`d>1`$ exceptional here if $`L(s,\chi_d)`$ has a real zero in $`[1-\eta,1]`$. By the elementary zero-density estimate (10) in §4 of [`incidence-reflected-limit.md`](incidence-reflected-limit.md), with its scale $`V=X`$, at most $`O(X^{1/8})`$ such $`d`$ are at most $`X`$. On the present interval, periodic summation with cutoff $`d`$ gives $`|L(u,\chi_d)|\ll_\eta d^\eta`$. Since $`\prod_{p\mid d}b_p\le4^{\omega_0(d)}\ll_\epsilon d^\epsilon`$, with $`\omega_0`$ the distinct prime count, summation in dyadic intervals gives
```math
\sum_{d\ {\rm exceptional}}\sup_{1-\eta\le u\le1}
                        B_d(u)|L(u,\chi_d)|<\infty .               \tag{18}
```
All other nontrivial terms have $`L(u,\chi_d)>0`$ by continuity from one.

For a lower bound take $`M=8\prod_{p\in S,\ p>2}p`$, and restrict $`d`$ to squarefree integers $`1<d\le Y`$, $`d\equiv1\bmod M`$. Mark sums with this restriction by a star. We claim uniformly on the same interval
```math
\sum_{d\le Y}^*\frac{\varphi(d)}{d}L(u,\chi_d)
                                                   \gg_{M}Y .       \tag{19}
```
Truncate the Dirichlet series at $`N=\lfloor Y^{3/4}\rfloor`$. The primitive character partial sum bound $`O(\sqrt d\log(2d))`$ follows by expanding in additive characters modulo $`d`$, using the Gauss sum of magnitude $`\sqrt d`$ and summing the geometric bounds. Partial summation gives total truncation error $`O(Y^{3/2}N^{-u}\log(2Y))=o(Y)`$.

For a term $`n\le N`$, remove from $`n`$ the prime factors of $`M`$, giving $`n'`$. Then $`\chi_d(n)=(d/n')`$ with the odd Jacobi symbol. If $`n'`$ is square the contribution is nonnegative. The term $`n=1`$ alone is $`\gg_M Y`$. Indeed the squarefree progression has positive density by Möbius inversion, and $`\sum_{d\le Y}d/\varphi(d)\ll Y`$ by the identity $`d/\varphi(d)=\sum_{l\mid d}\mu^2(l)/\varphi(l)`$ and its convergent averaged Euler product. Apply Cauchy–Schwarz.

If $`n'`$ is nonsquare, the sum of $`(d/n')`$ over the weighted progression has modulus $`O_M(\sqrt{Yn}\log(2Y))`$. To see this insert
$`\mu^2(d)=\sum_{r^2\mid d}\mu(r)`$ and
$`\varphi(d)/d=\sum_{l\mid d}\mu(l)/l`$.
For fixed $`r,l`$ the inner sum is on multiples of $`\operatorname{lcm}(r^2,l)`$ congruent to one modulo $`M`$. It vanishes or has bound $`O(\min(n,Y/r^2))`$. In fact if the multiple condition has a common factor with $`n'`$ the symbol vanishes, and otherwise the progression cycles through a full period of the nonprincipal character on $`n'`$. Exclusion of $`d=1`$ costs only one in the original sum. Summing over $`r`$ and then with the harmonic weights in $`l`$ gives the bound. Hence the total cost from nonsquare $`n'`$ is
$`O_M(Y^{1/2}N^{3/2-u}\log(2Y))=o(Y)`$, proving (19).

Removing the exceptional $`d`$ from (19) costs $`o(Y)`$ by their count and the elementary bound just used. Partial summation now gives a lower bound $`c_1\log X`$, with $`c_1>0`$ independent of $`u`$, for the sum of $`B_d(u)L(u,\chi_d)`$ over nonexceptional $`d`$ of this progression up to $`X`$. All belong to $`\mathcal D_X`$. The extra nonexceptional terms from the generated group only increase this sum, and (18) bounds the total loss from exceptional terms, even those above $`X`$. Thus
```math
|\mathcal D_X|A_X(u)
           \le \mathcal V_1(u)-(1-u)(c_1\log X-O(1)).
```
At $`u=1`$ the left side equals $`\mathcal V_1(1)>0`$ exactly. Taking $`c_0`$ sufficiently large proves (16). This gives a concrete obstruction to transferring the positivity of these finite character projections through the boundary of their original absolute domain.

## Finite checks

The companion script [`incidence-twisted-volume-check.py`](../checks/incidence-twisted-volume-check.py) uses $`Y^2=X^3-X+1`$ and $`T=(0,1)`$. It checks every row of the projective character sum at twelve good primes and the rational identity (7) at sixty prime-argument pairs, including both signs of one. It also verifies reciprocity at 750 rational off-incidence pairs with twist labels $`73,265,73\cdot265`$, counting the labels separately. For the resulting biquadratic field the factor in (15) is $`-16`$. These are finite checks of local constants and signs, with no evaluation of central derivatives.
