# The quartic field and an explicit primitive CM point

Use $`E:y^2+y=x^3+x^2-2x`$, $`A=E^{(-1)}`$, $`K=\mathbb Q(i)`$ and the conventions and hypotheses of [`dyadic-reflection.md`](dyadic-reflection.md). We obtain
```math
\boxed{\quad J_3=s_3=1,\qquad
     \Delta_A(\mathbb Q(\sqrt[4]{-2}))=
       \#\mathrm{Ш}(A/\mathbb Q(\sqrt[4]{-2}))=1 .\quad}                 \tag{1}
```
This is a rank-three formula. On the $`E`$-side both ranks are also three and
```math
\Delta_E(\mathbb Q(\sqrt[4]{-2}))=\Delta_E(\mathbb Q).
```
Restriction induces an isomorphism on Sha for this last extension, including if the rational group is infinite. Thus that leading-term problem still contains the rational rank-two problem.

## 1. A point and the index

Put $`r=\sqrt[4]2>0`$. The field $`K(r)`$ is $`H_3`$. Indeed $`X^4-2`$ is Eisenstein, $`\mathbb Q(r)`$ is real, and the splitting field is cyclic of order four over $`K`$, with complex conjugation inverting the rotations. It is unramified away from two. Every odd rational principal ideal has trivial Artin symbol. For split primes the two symbols cancel, and for inert primes the rational Frobenius is a reflection whose square is trivial. Thus the Artin map factors through the ring class group of some conductor $`2^j`$. To see this, take $`2^j`$ divisible by the abelian conductor over $`K`$, and quotient the ray class group by the residues of odd rational integers. The ring class groups in [`dyadic-tower.md`](dyadic-tower.md) are cyclic with a unique degree-four quotient for $`j\ge3`$.

Write $`\sigma=\sigma_3`$, $`\epsilon=\sigma^2`$, $`d=\sigma^{-1}c`$. For $`\sigma r=\pm ir`$, take $`s=(1\pm i)/r`$ with matching sign. Then
```math
d s=s,\quad s^4=-2,\quad \epsilon s=-s,\quad
      B_3=\mathbb Q(s),\qquad B_2=\mathbb Q(\delta),\quad \delta=s^2 .
```
By (3) of the tower note, $`Y_1=O`$ and $`(1+\epsilon)Y_3=-2Y_2`$. Thus
```math
Y^-=(1-\epsilon)Y_3/2=Y_3+Y_2,\qquad
     W=\sigma Y^-=\sigma Y_3-Y_2 .
```
Here $`W`$ denotes a quartic point, separate from the rational dyadic combination in the tower note. Since $`dY^-=-Y^-`$ and $`\sigma^{-1}Y^-=-\sigma Y^-`$, the point $`W`$ belongs to
```math
L=\ker(1+\epsilon:E(B_3)\longrightarrow E(B_2)).
```
This group is free of rank one. The single plus column of (5) of the reflection note is $`W`$. As $`\Lambda_+=(1-\epsilon)E(B_3)/2`$ contains $`L`$ with quotient killed by two, the odd index $`J_3=[\Lambda_+:\mathbb Z W]`$ equals $`[L:\mathbb Z W]`$.

We will show that
```math
W=\pm P,\qquad
  x(P)=-2-\delta/4,\quad
  2y(P)+1=s(1/2-7\delta/4).                                      \tag{2}
```
The proof controls $`W`$ by a derivative and bounds the height of every possible divisor in $`L`$ by a finite search.

## 2. From the derivative to a height

Let $`H(Q)=B_{\rm abs}(Q,Q)`$ be the canonical limit of the absolute logarithmic $`x`$-height. For a primitive character $`\chi`$ of $`\Gamma_3`$, the character sum on $`Y_3`$ is $`2(Y^-\pm iW)`$. Its Hermitian height is $`8H(W)`$ by Galois invariance. Hence (8) of the reflection note gives
```math
L'(E/K,\chi,1)=\mathcal A_E H(W).            \tag{3}
```
Here $`\mathcal A_E`$ integrates $`|\omega_E\wedge\bar\omega_E|`$ over $`E(\mathbb C)`$.

Write $`L(z)=\sum c_n n^{-z}`$ for this Rankin product. Its completion, up to a constant, is
```math
C^z\Gamma(z)^2 L(z),\qquad C=\frac{389\cdot256}{(2\pi)^2}.
```
Indeed the character has conductor $`8\mathbb Z[i]`$. Locally it is trivial on $`1+8\mathbb Z_2[i]`$ and nontrivial on $`1+4i`$, whose class has order two. This also witnesses nontriviality on the preceding unit filtration step, since $`1+4+4i`$ has the same class modulo rational units and $`1+8\mathbb Z_2[i]`$, and $`4+4i`$ has uniformizer valuation five. Thus induction gives conductor $`4\cdot64=256`$. The two tensor factors have coprime conductors and dimension two, giving conductor $`389^2\cdot256^2`$, and at infinity there are two weight-two gamma factors. The completed product is entire with odd functional equation as in the Gross–Zagier input.

Integrate the completion at $`1+z`$ divided by $`Cz^2`$ on a vertical line with real part two, with measure $`dz/(2\pi i)`$. Moving to the reflected line doubles the starting integral by the sign, with the residue $`L'(1)`$. Since $`\Gamma(1+z)^2/z^2=\Gamma(z)^2`$, inverse Mellin transformation gives
```math
L'(1)=4\sum_{n\ge1}\frac{c_n}n
              K_0\left(\frac{\pi\sqrt n}{4\sqrt{389}}\right).     \tag{4}
```
In fact the multiplicative convolution of two exponentials at $`y>0`$ is $`\int_0^\infty e^{-u-y/u}du/u=2K_0(2\sqrt y)`$.

## 3. A bound for the derivative

Let $`a_n`$ be the normalized newform coefficients of $`E`$, and $`b_n`$ the ideal sums for $`\chi`$. For odd $`n`$ one has
```math
\begin{split}
      b_n&=\sum_{\substack{x>0\ {\rm odd},\; y\in4\mathbb Z\\x^2+y^2=n}}
                       (-1)^{y/4},\\
      c_n&=\sum_{\substack{d^2\mid n\\(d,2\cdot389)=1}}
                 d\chi_{-4}(d)\,a_{n/d^2}b_{n/d^2}.
 \end{split}                                                       \tag{5}
```
Both vanish on even indices. Indeed an odd-norm ideal of $`\mathbb Z[i]`$ has a unique generator $`x+iy`$ with $`x>0`$ odd and $`y`$ even. Its class is represented by $`1+(y/x)i\bmod 8`$ up to rational units. The slopes $`2,6`$ give opposite imaginary values and cancel under conjugation. Slopes $`0,4`$ give $`1,-1`$. The second identity follows by multiplication of local Euler factors. At good odd primes the product of the two determinants is $`p\chi_{-4}(p)`$, yielding the correction factor $`(1-p\chi_{-4}(p)T^2)^{-1}`$ on the coefficientwise product. At 389 the elliptic factor has just one parameter, so the coefficientwise product is already the tensor factor.

Take $`M=2^{18}`$. The interval calculation in [`dyadic-quartic.cc`](../checks/dyadic-quartic.cc) encloses the sum of (4) through $`M`$ strictly between 19 and 20. It uses 5,795 prime traces by Legendre sums, with the Hecke recurrence and (5) giving 9,278 nonzero terms. A prime $`p>\sqrt M`$ with $`b_p=0`$ cannot contribute even via a multiple, since $`v_p(n)\le1`$ and $`b_n`$ is multiplicative.

The local parameters give $`|c_n|\le d_4(n)\sqrt n`$, with $`d_4`$ counting ordered factorizations into four positive integers. Summing first over the fourth variable gives $`\sum_{n\le X}d_4(n)\le X(1+\log X)^3`$. For $`t\ge20`$,
```math
K_0(t)=\int_0^\infty e^{-t\cosh u}du
       \le \sqrt{\pi/(2t)}e^{-t}\le e^{-t}.
```
At $`M`$ the argument exceeds 20. On $`2^kM<n\le2^{k+1}M`$, $`k\ge0`$, bound the absolute block in (4) by
```math
8\cdot512\cdot2^{k/2}(15+k)^3 e^{-20\cdot2^{k/2}}.
```
Consecutive bounds have ratio below $`1/100`$, so the total tail is less than $`1/20`$.

For $`D(x)=4x^3+4x^2-8x+1`$, its three real roots $`e_1>e_2>e_3`$ lie in $`(.90,.91),(.13,.14),(-2.05,-2.04)`$ by substitution. The rectangular lattice of $`dx/(2y+1)`$ has side lengths
```math
\omega_+=\frac{\pi}{\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_1-e_2})},
  \qquad
  \omega_-=\frac{\pi}{\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_2-e_3})}.
```
Bounding the means below by the smaller argument and above by the arithmetic mean gives $`9<\mathcal A_E=2\omega_+\omega_-<17`$. Together with (3) and (4) this proves
```math
1<H(W)<9/4.                            \tag{6}
```

## 4. The lower bound on the primitive group

For any nonzero $`Q\in L`$, we have $`x\in B_2`$ and $`2y+1\in sB_2`$. Thus $`D(x)/\delta`$ is a square in $`B_2`$. Write $`x=u/v`$ in coprime elements of $`\mathbb Z[\delta]`$, a norm-Euclidean ring by rounding the two coordinates. In this paragraph put $`M=\max(|u|,|v|)`$, giving absolute $`x`$-height $`\log M`$. The duplication forms
```math
F=u^4+4u^2v^2-2uv^3+3v^4,\qquad
 G=4u^3v+4u^2v^2-8uv^3+v^4
```
have no common prime factor at $`Q`$. The smooth-reduction argument of [`dyadic-base.md`](dyadic-base.md) applies over $`B_3`$, which is unramified at 389. In particular at two either $`v`$ is a unit and $`G`$ is a unit, or $`u`$ and $`F`$ are units.

For complex arguments we use the identities
```math
\begin{split}
 389={}&(-48t^2-32t+144)F(t,1)+(12t^3-4t^2+40t-43)G(t,1),\\
 389={}&(66t^3-520t^2+188t+389)F(1,t)\\
      &+(-198t^3+108t^2-212t-47)G(1,t).
 \end{split}
```
Divide by the larger coordinate to have $`|t|\le1`$. In each identity the sum of the absolute coefficients of the two multipliers is less than $`5\cdot389`$. Consequently $`M^4/5\le\max(|F|,|G|)\le17M^4`$. Iteration gives
```math
\log M-\tfrac13\log5\le H(Q)\le\log M+\tfrac13\log17.
```
For $`M^2<5`$ there are only 39 distinct ratios $`u/v`$, even allowing common factors. None gives a square $`D(x)/\delta`$. Explicitly for $`a+b\delta`$ test whether $`z=\sqrt{a^2+2b^2}`$ is rational and both $`(z+a)/2,(z-a)/4`$ are rational squares, the necessary and sufficient conditions from squaring in $`B_2`$. The exact computation in [`dyadic-quartic.py`](../checks/dyadic-quartic.py) checks this list, the two identities and the rational estimates used above.

Hence $`H(Q)\ge\log(5)/6>1/4`$. An odd index greater than one would give $`H(W)>9/4`$, contrary to (6). So $`J_3=1`$. The coordinates in (2) indeed give a point in $`L`$, with $`x=(-1+4\delta)/(-2\delta)`$. Its height is at most $`\tfrac12\log33+\tfrac13\log17<3<4H(W)`$, proving (2).

Finally $`s_3\mid J_3`$ by §3 of the reflection note. The base twist groups are trivial by the base calculation. The corresponding formulas (1)–(3) of the reflection note now prove (1) here. For $`E`$ the odd parts descend first from $`B_3`$ to $`B_2`$ and then to $`\mathbb Q`$ by the same norm projectors, since the $`-2`$ twist has trivial Sha. The two-primary parts vanish at both ends.
