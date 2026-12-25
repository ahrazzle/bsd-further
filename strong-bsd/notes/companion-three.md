# A conductor-27 test on the rank-two companion

The point of this argument is to bound a three-Selmer group in rank two without using the proposed orders of the large octic class groups. The calculation uses a single cyclotomic character of a good supersingular curve. It needs Kato's integral Euler system inequality, the specialization of a global cohomology complex, the local calculation in §§3–4 and the imaginary-period certificate in §5. These are proof proposals for independent review.

Use
```math
\begin{split}
 E &: y^2=x(x-10)(x-17),\quad D=15121,\\
 A &= E_D,\qquad B=E_{-3D}.
 \end{split}
```
Then the claim is
```math
\boxed{\dim_{\mathbb F_3}\operatorname{Sel}_3(B)=2,
                              \qquad \mathrm{Ш}(B)[3^\infty]=0.}              \tag{1}
```
This is an arithmetic conclusion. It gives no exact value of the real second derivative of $`B`$.

The calculation in [`cassels-companion.md`](cassels-companion.md) §1 gives two independent rational points and shows that one hits the nonzero local Kummer line at three. Its two-descent gives rank two, independently of the conditional computation in §2 there. Only the points and the nonzero localization are needed below. The curve $`A`$ has good supersingular reduction at three and $`a_3=0`$. A quadratic twist by $`-3`$ is the nontrivial character of the torsion subgroup in the cyclotomic tower at three.

Here is the numerical feature used in the proof. The primitive ninth root of unity $`\xi`$ has $`v_{\xi-1}(3)=6`$. The finite sum in §5 has valuation **four**. Of this, two are forced by a local norm relation, one more by global reciprocity, and at least $`\dim\operatorname{Sel}_3(B)-1`$ by the integral inequality. The last two steps require a global argument.

## 1. A matrix at the residual character

Put $`T=T_3 A`$, $`W=A[3^\infty]`$. Use
```math
G=\operatorname{Gal}(\mathbb Q(\mu_{3^\infty})/\mathbb Q)
     =\Delta\times\Gamma,\quad
 \Delta=\{1,-1\},\qquad \Gamma=1+3\mathbb Z_3,\quad
 R=\mathbb Z_3[[\Gamma]]=\mathbb Z_3[[X]],\quad X=\sigma_4-1
```
where $`\sigma_a`$ raises all roots to power $`a`$. Write $`\mathfrak m=(3,X)`$ and $`k=R/\mathfrak m`$. Work in the minus component for $`\Delta`$ on $`T`$-valued Iwasawa cohomology. The action on cohomology includes the action on coefficients. At $`X=0`$ this is the representation of $`B`$ over the rationals. Modulo $`\mathfrak m`$ it is $`B[3]`$.

Use the global Iwasawa complex $`C`$ with the $`j_*`$ condition away from three and no condition at three, and write $`L`$ for its local counterpart at three, both in this component. In the notation of [Kato, Astérisque 295, §§8.2 and 12.2](https://www.numdam.org/article/AST_2004__295__117_0.pdf) their cohomologies are the corresponding parts of $`\mathbf H^i(T)`$ and $`\mathbf H^i_{\rm loc}(T)`$. We give details of the perfect models and reduction used here.

Take continuous Galois cochains unramified outside $`S=\{2,3,5,7,17,D,\infty\}`$ with coefficients induced up the cyclotomic tower. Over $`R`$ these are $`T`$ with the quadratic twist and the inverse universal $`\Gamma`$-character. Shapiro's lemma gives the action and corestriction convention above. At each finite $`q\in S`$ away from three replace unrestricted local cochains by
```math
[\,\mathcal T^{I_q}\xrightarrow{\operatorname{Fr}_q-1}
                                    \mathcal T^{I_q}\,]
```
in degrees zero and one, with $`\mathcal T`$ the induced coefficient module. Concretely, take the fiber of the global cochains plus these unramified complexes mapping by the difference of restrictions to the unrestricted local complexes. This is the $`j_*`$ model by localization. Real cohomology in positive degrees vanishes since 2 is a unit.

The unramified complexes commute with reduction. Inertia is unchanged by the new character away from three. All geometric component groups there have order prime to three. At 2 use type III, at $`5,7,17`$ type $`I_2`$, and at $`D`$ type $`I_0^*`$. Thus multiplication by three is onto on points over the maximal unramified extension, by smooth lifting from the connected special fiber and invertibility of three on the components. In particular inertia-invariant three-power torsion is divisible, so $`T^{I_q}/3=(T/3)^{I_q}`$. The same argument works for all powers. At the finite layers the resulting complexes are the ones for the stated extension by $`j_*`$, and trace gives their inverse limit. Equivalently one can first form cochains at finite coefficient quotients. Exactness of the finite induction construction and the preceding local compatibility give the derived specializations. One way to see the latter for the unrestricted groups is to resolve $`k`$ by the two successive multiplications by $`X`$ and 3. Continuous cochains commute with these quotient sequences using continuous set sections. The same works with $`(1+X)^{3^j}-1`$ in place of $`X`$, using division by the monic distinguished polynomial.

The complexes are perfect over $`R`$. For instance the continuous complexes are derived complete with bounded finite residual cohomology by the global and local finiteness and cohomological dimension theorems for three. Lifting generators successively from the residue field gives finite free models, cancelling pairs with a unit differential. More explicitly, lift generators in the highest nonzero residual degree, form the cone and repeat in descending order. The residual groups in lower degrees are unchanged at each step when a basis is lifted. The highest groups lift by completeness and top-degree base change, or by successively lifting through the finite quotients using the vanishing one degree higher. A cone with zero reduction vanishes by completeness. This gives the models with all differentials zero modulo $`\mathfrak m`$.

In the global reduction the degree-zero group is zero by irreducibility from [`three-bound.md`](three-bound.md) §1. The degree-three group is zero as well. Indeed localization from global degree two onto the sum of the local degree-two terms away from three is onto by Poitou–Tate duality and the vanishing of the dual global invariants. In the local reduction at three both degrees zero and two vanish, by self-duality and $`B(\mathbb Q_3)[3]=0`$. The latter follows also by passing to $`\mathbb Q_3(\mu_3)`$, where the good curve $`A`$ has no three-torsion by the formal parameter argument of that same section.

Every global residual class in degree one has local Kummer image at three. Away from three it satisfies the unramified condition, which is the local Kummer condition by the component group test. Pair it by global duality with the Kummer class of the rational point nonzero at three. Away from three all terms are zero by self-orthogonality. At three the Kummer line is its own annihilator by local duality, so the assertion follows. Conversely any three-Selmer class is allowed. Thus
```math
H^1(C\otimes_R^{\mathbf L} k)=\operatorname{Sel}_3(B).
```
Using the rank difference one in the global complex from Kato 12.4 and the local Euler characteristic at three, the minimal complexes therefore take the form
```math
C=[R^{d+1}\xrightarrow{M}R^d],\qquad L=R^2[-1],
        \quad d=\dim\operatorname{Sel}_3(B)-1,                          \tag{2}
```
in degrees one and two for $`C`$. In particular every column of a cochain map from $`C`$ to $`L`$ representing localization reduces to a local **finite** class. We will use this for the individual basis columns, even when they are not cycles over $`R`$.

## 2. Integral minors

Apply Kato's Theorems 12.4, 12.5(1),(2),(4), 12.6 and 13.4(3) to $`A`$ at three, with the same elliptic lattice and twist by one as in [`three-bound.md`](three-bound.md) §2. Take the **minus** component after the twist and use a generator of the **minus Betti** lattice before the twist. Denote the resulting class by $`z`$. In the notation of (2), $`z`$ is an integral column in $`\ker M`$. For each height-one prime $`\mathfrak q`$ of $`R`$,
```math
\ell_{R_{\mathfrak q}}(\operatorname{coker}M)_{\mathfrak q}
       \le \ell_{R_{\mathfrak q}}\big((\ker M)/Rz\big)_{\mathfrak q}.     \tag{3}
```
To check the component choices, the parity relation in 12.5(1) has a negative sign before the twist. Twisting by one cancels this sign. Thus all zeta vectors on this component come from the minus Betti line. The integral argument for (5) of the cited note applies component by component. There is no local correction on the present component because its residual local degree two is zero. The Euler system here is on $`A`$, for which the cyclotomic image was checked in (3) of that note. No nonzero central value on $`B`$ is required for (3) here.

Each entry of $`M`$ lies in $`\mathfrak m`$. Write $`u`$ for the vector of signed maximal minors. The matrix has generic rank $`d`$, so $`u`$ spans its kernel over the fraction field. Over each height-one discrete valuation ring the minimum order among its coordinates is the length on the left of (3), by elementary divisors. A generator of the localized kernel is primitive in the ambient free module. Hence (3) says that the scalar in $`z=c u`$ belongs to every $`R_{\mathfrak q}`$. The intersection is $`R`$, and therefore
```math
z\in\mathfrak m^d R^{d+1}.                   \tag{4}
```
The inclusion concerns the coordinates in the complex. It does not assert divisibility by $`\mathfrak m^d`$ in its rank-one cohomology. In particular one must keep the minors even if they have no common height-one factor.

## 3. A norm calculation in a formal group

Put $`M_i=\mathbb Q_3(\zeta_{3^i})`$, with the roots compatible under cubing. We use $`g=\sigma_4`$, of order nine over $`M_1`$ on $`M_3`$. Write $`\iota=\sigma_{-1}`$, $`e^-=(1-\iota)/2`$, and $`v(3)=1`$. We need a local point $`Q`$ in the minus part of the formal group of $`A`$ over $`M_3`$, satisfying
```math
\operatorname{Tr}_{M_3/M_2}Q=R_0\in A(M_1)^-,\qquad
 \sum_{a\in(\mathbb Z/27)^\times}\chi^{-1}(a)\,\sigma_a\log Q
                   =\tau(\chi^{-1})\cdot u,\qquad u\in\mathbb Z_3[\xi]^\times ,
                                                                         \tag{5}
```
where $`\chi(-1)=-1,\ \chi(4)=\xi`$, $`\xi`$ is a primitive ninth root, and $`\tau(\psi)=\sum_a\psi(a)\zeta_{27}^{a}`$. In the second sum Galois acts on the logarithm only. The trace on points means addition of conjugates. Use the parameter $`t=-x/y`$ in the model of $`A`$ and the logarithm for $`dx/(2y)`$.

On the reduction at three we have $`[-3]=\operatorname{Fr}^2`$, hence $`[3](t)=-t^9\bmod3`$. The power series is odd over $`\mathbb Z_3`$. For $`v(x)\ge1/6`$,
```math
v([3](x)/3-x)\ge3v(x),\qquad
   v(\log(x)-x)\ge3v(x).
```
Indeed the lone term requiring care in division by three has valuation $`9v(x)-1\ge3v(x)`$. Iterate and take the limit of $`3^{-j}[3]^j(x)`$ for the second bound. Thus the logarithm is an isomorphism from the formal group over $`M_2`$ to its maximal ideal, since it induces the identity on successive quotients and the filtration is complete.

Now set $`t=\zeta_{27}-1`$ of valuation $`1/18`$, and let $`P`$ be the point of that formal parameter. We have $`v([3]t)=1/2`$. Apply the preceding bound to $`[3]t`$ and divide by three. It gives
```math
\log P=-(\zeta_3-1)/3+\beta,\qquad
                   \beta\equiv t\bmod t^2\mathcal O_{M_3}.              \tag{6}
```
In fact $`[3]t/3=t-t^9/3+O(t^3)`$, and $`((1+t)^9-1-t^9)/3`$ belongs to $`t^2\mathcal O_{M_3}`$ by the binomial coefficients. The logarithm error after division has valuation at least $`1/2`$.

The trace of $`\mathcal O_{M_3}`$ into $`\mathcal O_{M_2}`$ is $`3\mathcal O_{M_2}`$, as seen on $`1,\zeta_{27},\zeta_{27}^2`$. Thus $`e^-\operatorname{Tr}_{M_3/M_2}(\beta)/3`$ belongs to the maximal ideal of $`M_2`$ because $`\iota`$ fixes its residue field. Subtract from $`e^-P`$ the formal point over $`M_2`$ with precisely that logarithm. This defines $`Q`$. Its trace to $`M_2`$ has logarithm $`-e^-(\zeta_3-1)`$, which comes from $`M_1`$. Injectivity of the logarithm over $`M_2`$ shows the trace belongs to $`A(M_1)^-`$ as claimed.

The primitive sum in (5) kills the $`M_2`$-term and the first term of (6), and the odd character absorbs $`e^-`$. Write $`\beta=\sum_{j=0}^{17}b_j\zeta_{27}^j`$, $`b_j\in\mathbb Z_3`$. Its sum divided by the Gauss sum is $`\sum_{3\nmid j}b_j\chi(j)`$. Modulo $`\xi-1`$ this is $`\sum j b_j\bmod3`$, since $`\chi(j)\equiv j\bmod(\xi-1)`$. The answer is one by the linear term in (6), using $`3\in t^{18}\mathcal O_{M_3}`$. This proves (5).

## 4. Two valuations from the trace, one from reciprocity

For $`y\in H^1(L)`$ let $`y_i`$ be its local class over $`M_i`$. Here $`H^1(L)`$ denotes the cohomology of the local complex in §1. Set
```math
P_y(Z)=\sum_{j=0}^{8}\langle g^j y_3,Q\rangle_{M_3}\,Z^j,\qquad
                         F(y)=P_y(\xi),
```
where the pairing is the integral local Tate pairing against the Kummer image of a point, valued in $`\mathbb Z_3`$. Then $`F`$ is linear for the specialization $`g\mapsto \xi^{-1}`$. In particular the image of $`\mathfrak m`$ under this specialization generates the ideal $`(\xi-1)`$.

For each $`j=0,1,2`$ the sum of the three coefficients with indices $`j,j+3,j+6`$ equals
```math
\langle g^j y_2,R_0\rangle_{M_2}
       =\langle y_1,R_0\rangle_{M_1}=:a_y .
```
This is trace compatibility in (5) and corestriction of the classes. It gives
```math
P_y(Z)=\Phi_3(Z)D_y(Z),\qquad
   D_y\in\mathbb Z_3[Z],\qquad D_y(1)=a_y.
```
Indeed reducing modulo $`Z^3-1`$ gives $`a_y(1+Z+Z^2)`$. It follows that
```math
v_{\xi-1}F(y)\ge2,\qquad
     v_{\xi-1}F(y)\ge3\ \ \text{if }y_1\bmod3\text{ is finite},         \tag{7}
```
since $`\Phi_3(\xi)`$ has valuation two and the pairing of two Kummer classes is zero modulo three. The residual condition at $`M_1`$ is the restriction of that at $`\mathbb Q_3`$ after the quadratic identification. This follows also by taking the minus summand for the quadratic extension, of degree prime to three.

Now take each of the $`d+1`$ images of basis vectors under the cochain map of (2). Their residual classes are all finite by §1. Thus **each** is subject to the second inequality of (7). Applying (4) gives
```math
v_{\xi-1} F(\operatorname{loc} z)\ \ge\ d+3.           \tag{8}
```
Using only (7) on the final class $`z`$ would miss this additional factor.

To identify the scalar on the left, use the adjunction between the local logarithm and dual exponential. Write $`\exp^* z_3=b\,\eta_A`$ for the local image, $`\eta_A=dx/(2y)`$. Up to the common sign of the pairing,
```math
\begin{aligned}
 2 F(\operatorname{loc} z)
   &=\sum_{a\in(\mathbb Z/27)^\times}
       \chi(a)\operatorname{Tr}_{M_3/\mathbb Q_3}
                                  ((\sigma_a b)\log Q)\\
   &=\left(\sum_a\chi(a)\sigma_a b\right)
                          \left(\sum_a\chi^{-1}(a)\sigma_a\log Q\right).
 \end{aligned}
```
The second equality follows by expanding the trace and changing the first summation index. There is no division by the degree of $`M_3`$. The first factor uses only the minus component of the zeta map. With $`\omega_A^->0`$ the absolute value of the primitive imaginary period, Kato 12.5(1) at $`k=2,r=1,n=3`$ identifies that factor with
```math
\frac{L(A,\chi,1)}{i\omega_A^-}
```
up to a 3-adic unit. This is the algebraic value under compatible embeddings. The Euler factor at three is already absent because $`\chi`$ is ramified. As in §3 of the odd-prime bound, one projects all three realizations of the same elliptic lattice and differential to the modular quotient. Integration on the primitive imaginary cycle gives the minus period. The lattice is rectangular and the minus generator is chosen primitive. The sign ambiguity is immaterial.

Let $`\delta`$ be the character of discriminant $`D`$ and $`F_E(z)=\sum a_n(E)e^{2\pi i n z}/n`$. By (5), the left side of (8) is the valuation of
```math
\Theta=\sum_{a\bmod 27D}
           \chi^{-1}(a)\delta(a)
                  \frac{\operatorname{Im}F_E(a/(27D))}{\omega_E^-}.     \tag{9}
```
Indeed $`\omega_A^-=\omega_E^-/\sqrt D`$, since both models are minimal. The character in (9) is odd, so the real parts cancel. The complex sum before division by $`i\omega_E^-`$ is $`\tau(\chi^{-1}\delta)L(A,\chi,1)`$ by Gauss summation and the radial limit, and
```math
\tau(\chi^{-1}\delta)=\chi^{-1}(D)\delta(27)\sqrt D\,\tau(\chi^{-1}).
```
The two character values here are units. This proves the comparison, including the Gauss sum at the coefficient prime.

## 5. Imaginary periods and the finite calculation

The companion program is [`companion-three.cc`](../checks/companion-three.cc). We describe in detail the change from the real period argument in [`cassels-period-proof.md`](cassels-period-proof.md). On $`E`$ the primitive positive imaginary length is
```math
\omega_E^-=\pi/\operatorname{AGM}(\sqrt{17},\sqrt{10}).
```
For example reflect the three roots by $`x\mapsto17-x`$. Multiplication of the ordinate by $`i`$ gives a real curve with roots $`0,7,17`$; the real period of its identity component is the required length.

For an oriented Farey edge $`b/d\to a/c`$ with $`ad-bc=1`$ and odd denominators use $`Q=N/(c,N)`$, $`R'=N/(d,N)`$, $`N=19040`$. Both Atkin–Lehner eigenvalues are $`-1`$, as in [`cassels-full-analytic.md`](cassels-full-analytic.md) §§1,3. With $`h_q(j)=\operatorname{Im}F_E((j+i)/q)/\omega_E^-`$ the oriented imaginary integral in these units is
```math
h_Q(d/c)+h_{R'}(c/d).
```
This follows by taking imaginary parts before using reflection. Negation changes the sign of each $`h_q`$. In a continued fraction the two consecutive columns have alternating determinant. The program keeps their signed denominators and multiplies the initial column by the determinant to make it one. Discarding signs as in the real calculation would give a different result.

The coefficients are generated by residue counts and the Hecke recurrence. For each width the code folds the series through $`20q`$, applies the complex discrete Fourier transform with the frequency reversed and allows $`2^{-160}`$ for the omitted tail before dividing by the period. This uses $`|a_n|/n\le2`$ and the geometric series with ratio $`e^{-2\pi/q}`$, $`q\le19040`$. Directed balls at 384 bits put all 13,824 edge classes within $`2^{-143}`$ of integers. Of the rounded values, 10,648 are nonzero.

The same tree and the same estimates (3)–(4) of the period proof therefore produce an integral parabolic character. More explicitly, take the sum of rounded weights along the path from zero to $`g0`$. Uniqueness of the path gives additivity, and the error on $`g`$ is at most $`3\|g\|2^{-143}`$. The cusp generators of norm at most $`4N^5`$ have zero rounded value. On the Schreier generators of norm at most $`4N^4`$, the Hecke error is at most $`12N^4(4n^3+2n)2^{-143}<1`$ for $`n\le6912`$. Integrality gives exact eigenidentities. The weight-two valence bound and the **negative** reflection sign now put the rounded character on the imaginary period line. The path from 0 to $`1/3`$ has rounded value four and ends at an equivalent cusp, so the character is nonzero. The bound on the proportionality factor is again $`12N^4 2^{-143}`$ from one. Projecting the elliptic period lattice to the imaginary axis gives $`\omega_E^-\mathbb Z`$. The cyclic isogeny bound and integral Manin multiplier of §4 there apply unchanged, so the factor is exactly one. This proves exactness for sums along paths to equivalent cusps, which suffices for (9). The argument does not require each open edge integral to be an integer.

The coefficient vector indexed by $`a\equiv\pm4^j\bmod27`$, with the sign and $`\delta(a)`$ included, is
```math
(C_0,\ldots,C_8)=(-520,896,-520,744,-448,-224,-224,-448,744).
```
The program uses 272,160 units and 5,697,288 edges after pairing opposite numerators. For $`P(Z)=\sum C_j Z^j`$, the coefficients through degree four of $`P(1+X)`$ are
```math
0,\ 648,\ 4848,\ 18216,\ 31472.
```
The first four vanish modulo three and the last one is a unit. Since $`v_{\xi-1}(3)=6`$ and $`\Theta=P(\xi^{-1})`$, we get
```math
v_{\xi-1}(\Theta)=4.
```
Together with (8) this gives $`d\le1`$, hence Selmer dimension at most two. The two rational points give equality and (1) follows. No parity or finiteness conjecture is used.

## 6. Arithmetic consequences and scope

With the upper bound on $`A`$ in [`three-bound.md`](three-bound.md) and the decomposition of [`cassels-nine.md`](cassels-nine.md) §2 this yields
```math
C\simeq(\mathbb Z/3)^2,\qquad
               C'\simeq\mathbb Z/3\oplus\mathbb Z/9
```
for the minus three-primary class groups of the two octic fields. The certified common quartic calculation of [`cassels-companion.md`](cassels-companion.md) §2 excludes any plus part at three. The uncertified octic outputs there are unnecessary for these implications.

The calculation above uses a rank-two curve only through finite point data and the specialization at the residual character. The nonzero character test comes from a central value away from that character. It does not by itself establish a leading term comparison over $`\mathbb Q`$ in rank two.

To run the integer and interval check from the checks directory, use Bash with FLINT, GMP and MPFR installed.

```bash
build=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra companion-three.cc -o "$build/companion-three" -lflint -lgmp -lmpfr
"$build/companion-three"
```
