# Evaluating the modular map of level 389 in finite fields

Write $`N=389`$ and $`E:y^2+y=x^3+x^2-2x`$. Choose the sign of the optimal modular map $`\phi:X_0(N)\to E`$ by
```math
\phi(\infty)=O,\qquad \phi^*(dx/(2y+1))=f\,dq/q,
         \qquad f=\sum_{n\ge1}a_nq^n .
```
The Manin multiplier up to sign is one by the inputs of [`dyadic-tower.md`](dyadic-tower.md). We give an algebraic formula for both coordinates of $`\phi`$ at a cyclic $`389`$-isogeny. It uses the source curve and the kernel, and only the first 381 coefficients of $`f`$. The ranks in the construction also give $`\deg\phi=40`$. Section 6 explains how ordinary finite-field evaluations can test a single trace factor of any residue degree.

## 1. Torsion coordinates as modular forms

Use a short Weierstrass source
```math
C:y^2=x^3+A x+B,\qquad \omega=dx/(2y).
```
For a generator $`P`$ of the chosen line of order $`N`$, put $`x_t=x(tP)`$, $`1\le t<N`$. Define the weight-four forms
```math
F_0=-48A,\qquad
       F_v=144\sum_{t=1}^{N-1}x_t x_{vt}.
                                                                    \tag{1}
```
Use one $`v`$ per orbit of $`(\mathbb Z/N)^\times`$ under negation and inversion. There are 98 orbits since the group modulo signs is cyclic of order 194 and exactly two elements are fixed by inversion. The forms are independent of the chosen generator. Rescaling the differential by $`c`$ multiplies the abscissas by $`c^{-2}`$, giving the asserted weights. On a Tate chart at a cusp every nonzero torsion point has bounded abscissa, by the convergent expression below with argument $`\zeta^t q^{j/N}`$, $`0\le j<N`$, excluding the identity. Thus the forms are holomorphic at the cusps. All these statements hold over a base in which $`6N`$ is invertible, using étale torsion and the integral Tate expansion.

At infinity take $`P`$ given by a primitive $`N`$-th root $`\zeta`$. With the Tate differential $`du/u`$, the abscissa in the short model is
```math
x_t=\frac1{12}+\frac{\zeta^t}{(1-\zeta^t)^2}
             +\sum_{d\ge1}d\frac{q^d}{1-q^d}
                    (\zeta^{td}+\zeta^{-td}-2) .
```
This follows from the Tate abscissa by adding $`1/12`$ to pass to the short equation. Here $`F_0=E_4=1+240\sum_{j\ge1}\sigma_3(j)q^j`$.

For the integer calculation put $`s(j)=j_0(N-j_0)`$ where $`0\le j_0<N`$ is the residue of $`j`$, and set
```math
d_j=N{\bf1}_{N\mid j}-N^2+6s(j).
```
Then $`d_j=\sum_{t=1}^{N-1}12x_t(0)\zeta^{tj}`$. For example, the second finite difference of the transform of $`\zeta^t/(1-\zeta^t)^2`$ is $`N{\bf1}_{N\mid j}-1`$, using $`\zeta^t+\zeta^{-t}-2=(1-\zeta^t)^2/\zeta^t`$. Together with mean zero this gives $`-(N^2-1)/12+s(j)/2`$. Consequently the constant coefficient in $`F_v`$ is $`N^{-1}\sum_{j\bmod N} d_j d_{vj}`$.

For $`0<n<N`$, multiplying the Tate series gives the following coefficient in $`F_v`$,
```math
\begin{split}
    &\sum_{d\mid n} d\left[144\big(s(vd)+s(v^{-1}d)\big)-48N\right]\\
    &\quad+144N\sum_{j=1}^{n-1}\ \sum_{d\mid j,\ e\mid n-j}
                de\left[4+2{\bf1}_{d\equiv\pm ve\bmod N}\right].
\end{split}                                                         \tag{2}
```
For the second line sum over ordered indices. The program groups $`d,e`$ and $`e,d`$ and keeps one representative for $`v`$ and $`v^{-1}`$. When they differ up to sign, the indicator sum for one representative is half the sum over that orbit by exchanging $`d,e`$. For a self-inverse class retain the full sum. As a check, $`(6-5N)F_0+5F_1=N^4 E_4(Nz)`$ through the cutoff used, in agreement with the coefficient of the short linear term on the Vélu quotient.

## 2. The basis and the degree

On the coarse curve $`X_0(N)`$ there are two cusps, two elliptic points of order two and none of order three. Indeed $`N\equiv1\bmod4,\ N\equiv2\bmod3`$. The usual index formula gives genus $`32`$. Holomorphic weight-four forms are sections of
```math
\mathcal L=2K_X+2(0+\infty)+Z_2
```
in additive notation, with $`Z_2`$ the sum of the two elliptic points. This follows by writing the form as a quadratic differential, which permits a double pole at each cusp and a simple pole at each order-two point by the local parameter squared there. For weight eight the line bundle is $`2\mathcal L`$. The degrees are $`130,260`$, giving dimensions $`99,229`$ by Riemann–Roch. These statements also hold at primes $`p>382,\ p\ne389`$ by the smooth tame modular model and the same local description.

Order (1) with $`F_0`$ first, then by the least positive representative of each orbit. Denote these entries in order by $`G_0,\dots,G_{98}`$. For weight eight take
```math
G_i G_j,\qquad
      (i=0,1,\ i\le j\le98)\quad\text{or}\quad(i=2,\ 2\le j\le33).
```
At $`p=6089`$ the program finds full ranks 99 and 229 respectively on expansions at infinity through degree 380. In particular both lists are bases in characteristic zero. At any new prime we use them when the same two rank checks succeed there.

Put $`X=x\circ\phi,\ W=(2y+1)\circ\phi`$. By the parameter $`t=-x/y`$ at the origin and the choice of sign, the functions
```math
U=q^2X,\qquad V=q^3 W
```
start with $`1,-2`$, respectively. For $`D=q\,d/dq`$ they satisfy
```math
(D-2)U=(f/q)V,\qquad
          V^2=4U^3+4q^2U^2-8q^4U+q^6 .
```
Suppose the coefficients below $`n`$ have been determined. Let $`a`$ be the degree $`n`$ coefficient on the right in the first equation with $`V_n`$ omitted, and $`b`$ the degree $`n`$ coefficient of the right minus left in the second equation with $`U_n,V_n`$ omitted. Then
```math
U_n=\frac{4a-b}{4(n+1)},\qquad V_n=(n-2)U_n-a.
```
The denominators through $`n=380`$ are units at the primes used.

For $`Z=X,W`$, respectively, let $`j=2,3`$, and $`S=U,V`$. Form the matrix of 458 rows given by $`q^j F,S F`$ for the 229 weight-eight basis forms $`F`$, modulo $`q^{381}`$. Its row span records the linear system of expressions $`G+ZH`$ for $`G,H`$ of weight eight. An identity $`G+ZH=0`$ holds exactly when the corresponding expansion vanishes through this cutoff. Indeed its section bundle $`2\mathcal L+(Z)_\infty`$ has degree $`260+j\deg\phi\le380`$ by $`\deg\phi\le40`$ from [`dyadic-siblings.md`](dyadic-siblings.md) §2. At infinity the pole of $`Z`$ has order exactly $`j`$, so the tested expansion $`q^j(G+ZH)`$ measures vanishing in that bundle. The ranks modulo 6089 are 309 for $`X`$, 349 for $`W`$. Already the rank 309 gives
```math
309\le \dim H^0(2\mathcal L+(X)_\infty)
                                 =229+2\deg\phi
```
over characteristic zero. Here all expansions have coefficients integral at 6089, so the rational rank is at least the residual rank. Thus $`\deg\phi=40`$.

## 3. Recovering the values

At good primes as above the modular map extends by the Néron property. Its degree is unchanged by constancy of the degree of the line bundle pulled back from the origin on the smooth family. The nonzero first parameter coefficient at infinity also gives nonconstancy directly. Fix a prime passing the two basis checks. The kernel of the matrix above consists exactly of the pairs $`(G,H)=(-ZH,H)`$ with
```math
H\in H^0(2\mathcal L-(Z)_\infty).
```
The degree is $`260-40j`$, at least 140. This bundle is generated by global sections, since its degree minus one exceeds $`2g-2`$ and Riemann–Roch shows that imposing one geometric point reduces the dimension by one. It also gives kernel dimensions $`229-40j`$, so both matrix ranks are forced.

At a noncuspidal, nonelliptic pair, evaluate the forms at any chosen source differential. For each kernel relation write $`z=G(C,P)`$, $`h=H(C,P)`$. If some $`h\ne0`$, the value is $`-z/h`$. If all $`h=0`$, some $`z\ne0`$ and the value is a pole. This follows from generation of the indicated bundle, since at a pole of order $`d`$ some section vanishes to exactly order $`d`$ when viewed inside $`2\mathcal L`$. Weight eight has trivial stabilizer action at the two elliptic points and gives the same calculation there, by the local squared parameter. The program checks that all the relations agree and, at a finite value, that $`W^2=4X^3+4X^2-8X+1`$. The output point is $`(X,(W-1)/2)`$ or $`O`$.

The matrix operations only need the prime field. For an extension-field input one evaluates (1) and the relations in the extension. Even if a generator of the line needs a further extension, (1) can be evaluated in a degree-194 algebra over the field of the pair provided the curve and the line are defined there. If
```math
h(T)=\prod_{t=1}^{194}(T-x(tP)),\qquad R=k[T]/h(T)
```
and $`X_v(T)`$ is the abscissa multiplication function on the short model, then $`F_v=288\,\operatorname{Tr}_{R/k}(T X_v(T))`$. The algebra is étale by the prime-to-characteristic condition, and the functions have no poles on its factors. Equivalently update the 194 entries by the quotient abscissa functions when transporting a given root kernel.

## 4. Verification and a CM example

Run with [`dyadic-uniform.py`](../checks/dyadic-uniform.py) alongside, Python 3.10 or later and assertions enabled.

```bash
python3 -B dyadic-functions.py
```

The script calculates the integer coefficients of (1) by (2), and uses the point counts and Hecke recursion of [`dyadic-uniform.py`](../checks/dyadic-uniform.py) for $`f`$. To shorten convolution and elimination it packs coefficients in slots of base $`2^w>381p^2`$. Polynomial products have at most 381 terms per retained coefficient before reduction. During elimination each pivot row and its row-operation vector have coefficients in $`[0,p-1]`$. There are at most 381 pivot subtractions, each added with scalar in $`[0,p-1]`$. Each slot is therefore at most $`p-1+381(p-1)^2<381p^2`$. There is no carry across slots. Shifting off an eliminated coefficient drops the slot after testing zero modulo $`p`$. Row-operation vectors track exactly the linear combinations giving the nullspace.

At $`p=6089`$ take $`C:y^2=x^3-x`$ and the point $`16(6,4441)`$. The script checks its exact order $`389`$ and enumerates the kernel. The modular image is $`O`$. For a two-isogeny with kernel $`(r,0)`$ put $`h=3r^2+A`$. The target and transported abscissas are
```math
A'=-3r^2-4h,\qquad B'=2r^3-8rh,\qquad
       x'=x+\frac h{x-r}.
```
Indeed in coordinates $`u=x-r`$ the curve is $`y^2=u^3+3r u^2+h u`$. The normalized quotient has $`x'=u+r+h/u`$, $`y'=y(1-h/u^2)`$ by substitution and the kernel at zero. The reverse kernel has abscissa $`-2r`$.

The three neighbors have image $`O`$. Skipping the reverse kernel, the next images are
```math
\begin{array}{c|c}
 r \text{ at the root} & \text{images at depth two}\\ \hline
 0&O,\ O\\
 1&(5328,2292),\ (5328,3796)\\
 -1&(5328,3796),\ (5328,2292).
 \end{array}
```
For the CM interpretation, $`6089=(-67)^2+40^2`$ and the Gaussian endomorphism $`i`$ acts over this prime field. The rational kernel is the unique rational point line at 389 since the Frobenius determinant is not one modulo 389 and the order-389 point is rational. Hence it is $`i`$-stable, one of the two CM level orientations. The direction $`r=0`$ is horizontal. The other two are descending, and the nonreversing second steps then reach conductor four. The finite abscissa equals $`1/8`$ and $`(2y+1)^2=9/128`$, in agreement with [`dyadic-base.md`](dyadic-base.md). The calculation does not assume these values to identify the map.

## 5. Restricting a primitive trace factor

Fix $`a\ge3`$, a prime $`\ell>47,\ \ell\ne389`$, and a primitive trace factor $`e_0`$ of $`\mathbb F_\ell[\Gamma_a]`$ in the notation of [`dyadic-rigidity.md`](dyadic-rigidity.md). Choose a corresponding character $`\chi`$ over $`\overline{\mathbb F}_\ell`$. Set
```math
k=v_2(\ell^2-1),\qquad b=2^{\min(k,a)-1},\qquad
 g=\sigma_a^{D_a/b},\qquad u=\chi(g)+\chi(g)^{-1}.
```
Then $`u\in\mathbb F_\ell`$ since $`\ell\equiv\pm1\bmod b`$. The idempotent selecting $`u`$ for $`g+g^{-1}`$ equals $`e_0`$ on the whole rotation algebra. Indeed a character with this trace restricts to a primitive character on $`g`$ so is primitive upstairs. The Frobenius orbit length on primitive traces at $`D_a`$ is $`D_a/b`$, by repeated squaring of $`\ell`$ and reduction modulo signs. This is exactly the size of each fiber of restriction to unordered primitive pairs at $`b`$. The assertion follows from separability. In particular no assumption of residue degree one at $`D_a`$ is involved.

Take $`M=H_a`$ with point $`Z=Y_a`$, or $`M=H_a(L)`$ with $`Z=B_{a,L}`$ from [`dyadic-rigidity.md`](dyadic-rigidity.md) using admissibility at $`\ell`$. In both cases the class of $`Z`$ in $`E(M)/\ell`$ is invariant under $`\operatorname{Gal}(M/H_a)`$. Lift $`g`$ to $`g'\in\operatorname{Gal}(M/K)`$ of the same order $`b`$. This can be done by taking normalized units $`1+ti`$, $`t`$ even, at two and the identity at every added prime. In the local unit quotient at two before dividing by the Gaussian units, those normalized classes form a subgroup complementary to the class of $`i`$, which has order two modulo rational units. Thus the prescription is a section of the restriction on ring class groups, even with the diagonal Gaussian unit quotient.

## 6. An ordinary reduction criterion

Use rational primes $`p\nmid2N\ell L`$, split in $`K`$, with a chosen Frobenius acting by $`g'`$ on $`M`$ and satisfying
```math
p\equiv1\bmod\ell,\qquad a_p\equiv u\bmod\ell .
                                                                    \tag{3}
```
For $`M=H_a`$ use $`L=1`$. The residue field in $`M`$ is $`\mathbb F_{p^b}`$. We have the equivalence
```math
e_0 Z\ne0\text{ in }E(M)/\ell
       \quad\Longleftrightarrow\quad
  \operatorname{red}_p Z\ne0\text{ in }E(\mathbb F_{p^b})/\ell
            \text{ for some such }p.                               \tag{4}
```
Ordinary here refers to the CM source at a split prime. At a fixed $`k`$ the degree needed is bounded by $`2^{k-1}`$, independently of the layer.

For the easy direction, on $`E[\ell]`$ the two Frobenius eigenvalues are the distinct roots $`\chi(g),\chi(g)^{-1}`$ by (3), so all $`\ell`$-torsion is rational over $`\mathbb F_{p^b}`$. Finite-field Kummer evaluation identifies the local quotient with $`E[\ell]`$ equivariantly for $`p`$-power Frobenius. Thus on the target of reduction the operator $`g+g^{-1}`$ acts by $`u`$. Section 5 implies that only $`e_0 Z`$ contributes. In the case $`Z=Y_a`$, this provides a sufficient test for zero contribution of the factor to $`J_a`$, since $`1-\sigma_a`$ is a unit on the factor.

For the converse take a matrix $`D\in\mathrm{SL}_2(\mathbb F_\ell)`$ with trace $`u`$. There is a Galois element $`\rho`$ inducing $`g'`$ and $`D`$ simultaneously. Formula (5) of [`dyadic-rigidity.md`](dyadic-rigidity.md) gives $`\mathrm{SL}_2`$ over $`M`$, and the determinant is surjective there since $`M`$ is unramified at $`\ell`$ while the cyclotomic extension of order $`\ell-1`$ is totally ramified. Let $`T`$ be the rotation span of $`Z`$ modulo $`\ell`$. It is Galois stable by the conjugation formulas in the tower and reflection notes. Apply (6) of [`dyadic-rigidity.md`](dyadic-rigidity.md) to its Kummer image over $`M'=M(E[\ell])`$.

As $`h\in G_{M'}`$ varies, the evaluations at $`(h\rho)^b`$ vary by the image of
```math
F\longmapsto \sum_{j=0}^{b-1} D^j F(g')^{-j},
                \qquad F\in\operatorname{Hom}_{\mathbb F_\ell}(T,E[\ell]).
```
This follows by multiplying the conjugates of $`h`$. The fixed evaluation at $`\rho^b`$ is itself equivariant for $`\rho`$. Since $`b`$ is a unit, the displayed average spans all equivariant maps. On the $`u`$-summand the algebra of $`g'`$ is a product of two copies of $`\mathbb F_\ell`$ or the quadratic field, and $`E[\ell]`$ with action $`D`$ is its regular module. If $`e_0 Z\ne0`$, an equivariant map can therefore detect $`Z`$. Choose such an evaluation and realize $`h\rho`$ by Chebotarev in the finite Galois extension cut out by the Kummer maps. The resulting residue Frobenius over $`M`$ is the indicated $`b`$-th power, proving (4). A finite exceptional set may be excluded. In particular the basis-rank failures of §2 are confined to finitely many primes, since the verified minors over $`\mathbb Q`$ are nonzero.

The companion calculation is in [`dyadic-functions.py`](../checks/dyadic-functions.py).
