# Two-descent at every real cyclotomic layer

Proof attempt under review. This argument uses elementary local Kummer calculations, signatures of circular units and the analytic class number formula. It is independent of the integral zeta system at three and of the central values of the elliptic curves.

Let $`F_m=\mathbb Q(\mu_{3^{m+1}})^+`$ for $`m\ge0`$, and
```math
E_d:y^2=x(x-10d)(x-17d),\qquad d=1,-3,15121,-45363.
```
Write $`b=1`$ for the first two twists and $`b=2`$ for the other two. I obtain, by restriction, for $`m\ge b`$,
```math
\boxed{\quad E_d(F_m)=E_d(F_b),\qquad
   \mathrm{Ш}(E_d/F_b)[2^\infty]\ \simeq\ \mathrm{Ш}(E_d/F_m)[2^\infty].\quad}       \tag{1}
```
In particular $`E_1(F_m)=E_1(\mathbb Q)`$ at every level, while $`E_{-3}`$ has the two new generators of [`cassels-cyclotomic-cubic.md`](cassels-cyclotomic-cubic.md) from the first cubic layer on. Both have trivial two-primary Sha throughout the tower, using the base calculations there, in [`cassels-cyclotomic-exact.md`](cassels-cyclotomic-exact.md) §1 and odd-degree restriction. The statement for the other two twists alone does not compute the first two layers.

## 1. Signatures and odd class numbers

Set $`h=3^m,\ q=3^{m+1},\ t_m=\zeta_q+\zeta_q^{-1}`$, with compatible roots of unity. Let $`G=G_m=\operatorname{Gal}(F_m/\mathbb Q)`$. The $`h`$ conjugates of $`t_m`$ are units with independent signatures. At zero $`t_0=-1`$. At every later step
```math
t_m^3-3t_m=t_{m-1},\qquad N_{F_m/F_{m-1}}t_m=t_{m-1}.
```
Identify signatures with the regular binary representation of $`G`$. The norm gives the full previous representation by induction. The complementary summand is irreducible of dimension $`2\cdot3^{m-1}`$, because 2 generates the units modulo $`3^m`$. For example $`v_3(4^{3^j}-1)=j+1`$ by binomial expansion. The signature of $`t_m`$ has nonzero projection to that summand. Otherwise it would be constant on the orbits over $`F_{m-1}`$, whereas the three real roots in each orbit sum to zero and are nonzero. Semisimplicity in odd degree proves the assertion. By the unit theorem these signatures identify all units modulo squares with the regular representation.

Here is the class-number step in detail. Let $`R`$ be the regulator of $`F_m`$, $`h_F`$ its class number, and $`R_t`$ the absolute regulator formed by omitting one of the $`h`$ conjugates and one embedding. The product of the conjugates is $`-1`$, so the subgroup contains the full torsion. Its logarithm matrix is a group matrix up to column inversion. For $`u_a=\log|1-\zeta_q^a|`$ on the unit residues modulo sign one has
```math
\log|\sigma_a t_m|=u_{4a}-u_{2a}.
```
The cofactor formula for a circulant matrix of rank $`h-1`$ gives
```math
R_t=\frac1h\prod_{\psi\ne1}
           |1-\psi(2)|\left|\sum_{a\in G}\psi(a)u_a\right|.
```
The product of the first factors equals $`h`$, since 2 generates $`G`$. For conductor $`q_\psi`$ of $`\psi`$, summing the logarithms along reduction to $`q_\psi`$ gives the logarithm at that level by the norm relation for $`1-\zeta`$. The primitive even character Fourier expansion of the logarithm therefore gives
```math
\left|\sum_{a\in G}\psi(a)u_a\right|
       =\tfrac12\sqrt{q_\psi}\,|L(1,\overline{\psi}^{\,*})|,
```
where the star means the inducing primitive character. This follows by first expanding $`\log|1-r\zeta^a|`$ with $`r<1`$ and then taking $`r`$ to one. In particular all the nonconstant eigenvalues are nonzero. The conductor-discriminant and analytic class number formulas now give
```math
R_t=2^{1-h}\sqrt{\operatorname{disc}F_m}\prod_{\psi\ne1}|L(1,\psi^*)|
                        =h_F R.
```
Thus $`h_F`$ is the index of the conjugate-unit subgroup, an odd number by the full signatures. For $`m=0`$ the assertions are immediate.

## 2. A local coordinate at two

At the unique place above two write $`K=F_{m,2}`$, unramified of degree $`h`$, with residue field $`k`$. Denote the Teichmüller lift of $`a\in k`$ by $`[a]`$. For $`x=2^v[a](1+2b)`$ put $`D_2(x)=\bar b\in k`$. This is an equivariant homomorphism from the multiplicative group to the additive residue field. It kills squares. We use the identity
```math
[a]+[b]\equiv[a+b]+2[\sqrt{ab}]\pmod4.
```
For example square the congruence modulo two for the sum of the two square-root lifts, which is valid modulo four after squaring.

Translate the smallest root to zero. For $`d>0`$ keep $`X=x`$ with roots $`0,10d,17d`$. For $`d<0`$ use $`X=x-17d`$ with roots $`0,7|d|,17|d|`$. The first Kummer coordinate is $`X`$, replaced by the derivative at the zero root there. It is totally positive modulo squares at every real place. Let $`\kappa_1`$ denote this coordinate over $`K`$. For $`h\ge3`$ the image of
```math
E_d(K)/2\longrightarrow k,\qquad
                     T\longmapsto D_2(\kappa_1(T))                      \tag{2}
```
contains the whole trace-zero subspace of $`k/\mathbb F_2`$.

To prove this take $`a\in k\setminus\{0,1\}`$, and seek $`X=[a](1+2b)`$ modulo four. It suffices that the cubic divided by $`X^2`$ be a square modulo four, hence equal to its residue's Teichmüller lift modulo four. Indeed the derivative of the cubic is $`a^2`$ in the first case and $`(a+1)^2`$ in the second. It is nonzero, so fixing a lift of the ordinate and lifting the abscissa by Hensel gives an actual point with the same coordinate modulo four.

* For $`d>0`$ both possible $`d`$ are $`1\bmod4`$. The divided expression is $`X-27d+170d^2/X\equiv X+1+2/X`$. Thus $`a\bar b=\sqrt a+1/a`$, or
```math
\bar b=r+r^4,\qquad r=1/\sqrt a.
```
The two excluded inputs $`0,1`$ are the kernel of $`r\mapsto r+r^4`$ since $`h`$ is odd. Adding the zero in the image of (2) gives the full trace-zero space.
* For $`d<0`$ the divided expression is $`X-24|d|+119d^2/X\equiv X+3/X`$. It gives
```math
(a+a^{-1})\bar b=1+a^{-1},\qquad
                 \bar b=1/(a+1).
```
These values range over $`k\setminus\{0,1\}`$ and span $`k`$.

For $`m\ge1`$, let $`U=\operatorname{Gal}(F_m/F_{m-1})`$ and let $`e=1-\frac13\sum_{\sigma\in U}\sigma`$ denote the projector outside the invariants, also over the binary field. The local dimension of the point quotient is $`h+2`$ by full rational two-torsion. Its $`U`$-invariants have dimension $`h/3+2`$, by restriction and norm in odd degree. Hence $`e(E_d(K)/2)`$ has dimension $`h-h/3=\dim e k`$. Since $`e k`$ lies in the trace-zero space over the prime field, (2) is an isomorphism on the $`e`$-parts. In particular a local Kummer pair in this summand is determined by its first coordinate.

## 3. Global descent

Take the usual two Kummer coordinates using the translated roots. Both coordinates have even valuations outside $`S`$, the primes over $`2,3,5,7,17`$ and also $`15121`$ when it divides $`d`$. For any rational prime $`p\ne3`$ the number of primes over $`p`$ in $`F_m`$ is
```math
3^{\min(m,v_3(p^2-1)-1)}.
```
Indeed the order of the Frobenius modulo sign is the order of the square on the principal units, determined by $`v_3(p^2-1)`$. The exponents before truncation are zero for $`2,5,7`$, one for 17 and two for 15121. Three is totally ramified. Thus at every $`m>b`$ all primes in $`S`$ are fixed by $`U`$.

Apply $`e`$ to a Selmer pair. All valuation parities now vanish. Since the class number is odd, each coordinate is represented by a global unit modulo squares. The first is totally positive, hence a square by §1. Its localization above two is trivial. By §2 the entire localized pair is then trivial. The second coordinate, now a unit whose squareclass is trivial at two, must also vanish in the $`e`$-part. Here is the additional unit calculation needed for that last inference.

For the root of unity $`\zeta=\zeta_q`$ in the unramified quadratic extension of $`K`$, put $`a=\bar\zeta+\bar\zeta^{-1}\in k^\times`$. The Teichmüller sum identity gives
```math
D_2(t_m)=1/a.
```
This value is not fixed by $`U`$, since $`a`$ generates $`k`$ over $`\mathbb F_2`$. In fact $`\bar\zeta`$ has exact order $`q`$ and the degree of its trace is the order of 2 modulo $`q`$ up to sign. Thus $`D_2`$ is nonzero on the unique irreducible new summand of the unit squareclasses identified in §1. It is injective there. This proves $`e\operatorname{Sel}_2(E_d/F_m)=0`$.

By restriction and norm its invariant part is exactly the preceding Selmer group. The Kummer exact sequences now give stability of the rank and of $`\mathrm{Ш}[2]`$, since the point quotients and Sha groups also descend on invariants by odd degree. There cannot be a nonzero complementary two-primary group with zero two-torsion, so this proves (1) on Sha, including the case of an infinite group.

For points, all two-power torsion is rational over the tower because the two-division action is trivial and the higher images are two-groups. Odd torsion is absent by the irreducibility checks in [`three-bound.md`](three-bound.md) §1. More explicitly, a nonzero odd-prime torsion point defined over an abelian extension would generate a nonzero invariant subspace for the commutator subgroup. Irreducibility makes that subspace the entire residual representation, which is impossible for a two-dimensional abelian action with complex conjugation having distinct eigenvalues. Twisting by a quadratic character preserves irreducibility. The stable rank therefore implies point stability by taking the differences of conjugates as in the cubic case. This proves (1).

## 4. Finite checks

The file [`cassels-cyclotomic-two.py`](../checks/cassels-cyclotomic-two.py) checks the signature matrices and splitting counts through degree 2187. It also enumerates all nonexceptional residues at two in degrees three and nine for each of the four curves. It constructs the predicted coordinates modulo four in a polynomial model and verifies the cubic is a square there. The span dimensions for the two sign cases in the two degrees are respectively $`2,3`$ and $`8,9`$. These checks supplement the all-layer argument above.
