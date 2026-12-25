# A relative three-part calculation in a tower of rank six

Proof attempt. This extends [`cassels-cyclotomic.md`](cassels-cyclotomic.md) to all four characters of the biquadratic field. I use the same conditional inputs as there, now on both signs for $`E,E_D`$. In particular the integral zeta system, comparison with the elliptic lattice and the cohomological control in [`three-bound.md`](three-bound.md) and [`companion-three.md`](companion-three.md) need independent review. The rank and leading term calculations at the exceptional cubic layer are in [`cassels-cyclotomic-cubic.md`](cassels-cyclotomic-cubic.md).

## 1. Proposed result

Put
```math
E:y^2=x(x-10)(x-17),\quad D=15121,\quad A=E_D,\quad C=E_{-3},
 \quad B=E_{-3D},\qquad F_m=\mathbb Q(\mu_{3^{m+1}})^+,\quad
 L_m=F_m(\sqrt D,\sqrt{-3}).
```
Write $`\mathcal B_M(J)`$ for the leading derivative divided by the factorial of the rank, the full period, regulator and finite Tamagawa product, and multiplied by the squared torsion order. The period includes the field discriminant and corrections for nonminimal differentials. The regulator uses the summed logarithmic $`x`$-height. Put
$`\ell_m(J)=\log_3\#\mathrm{Ш}(J/F_m)[3^\infty]`$,
$`s_m=\log_3\#\mathrm{Ш}(E/L_m)[3^\infty]`$.

The two ranks of $`E/L_0`$ are four. At each $`m\ge1`$ the proposed comparison is
```math
\boxed{\quad \operatorname{rank} E(L_m)=\operatorname{ord}_{s=1} L(E/L_m,s)=6,
 \qquad v_3\!\left(\frac{\mathcal B_{L_m}(E)}{\mathcal B_{L_1}(E)}\right)
                       =s_m-s_1.\quad}                               \tag{1}
```
The ratio inside the valuation is positive rational. The following table gives the first values of the proposed formula.

| $`m`$ | $`\ell_m(E)`$ | $`\ell_m(A)`$ | $`\ell_m(C)`$ | $`\ell_m(B)`$ | $`s_m`$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 2 | 0 | 0 | 2 |
| 1 | 0 | 6 | 0 | 2 | 8 |
| 2 | 2 | 18 | 0 | 4 | 24 |
| 3 | 8 | 30 | 8 | 12 | 58 |
| 4 | 28 | 62 | 26 | 32 | 148 |
| 5 | 88 | 128 | 88 | 94 | 398 |
| 6 | 270 | 322 | 268 | 276 | 1136 |

The primitive conductor-nine zero on the third branch is responsible for the change in rank. Comparing with $`L_0`$ instead would require the new absolute coefficient in [`cassels-cyclotomic-cubic.md`](cassels-cyclotomic-cubic.md) (1). Only an interval for it is available here.

## 2. Point bases on the two signs

Use the indexing, local fields $`K_i`$, ring $`\Lambda`$, $`X=g-1`$, roots $`\xi_i`$, orders $`v_i`$, and notation $`\phi_i,\omega_i,\nu_i,R_i`$ from [`cassels-cyclotomic.md`](cassels-cyclotomic.md). In particular $`g=\sigma_4,\ v_i(\xi_i-1)=1`$ for $`i>0`$. For $`E,A`$ work in the plus part of the local and global cyclotomic complexes of the good curve itself. For $`C,B`$ use the minus part for $`E,A`$, respectively. The action includes the action on coefficients.

The minus basis is unchanged from §1 of the preceding note. For the plus part first take the points $`d_i^{\rm raw}`$ obtained by applying $`e^+=(1+\sigma_{-1})/2`$ to the formal points of (2) there. Put $`e_i=e^+\zeta_{3^{i+1}}`$. Then
```math
\log d_i^{\rm raw}=e_i-1-\tfrac13\log d_{i-2}^{\rm raw},
 \qquad \log d_0^{\rm raw}=-3/2
```
with the negative-index logarithms zero. Use the following adjusted points at **every** index, including zero:
```math
d_i=d_i^{\rm raw}-\tfrac12 d_0^{\rm raw}.
```
Writing $`\operatorname{Tr}`$ for the point trace down one layer gives
```math
\operatorname{Tr} d_i=-d_{i-2}\quad (i\ge2),\qquad
 \operatorname{Tr} d_1=d_0,\qquad \log d_0=-3/4.                       \tag{2}
```
Indeed the raw trace is $`2d_0^{\rm raw}-d_{i-2}^{\rm raw}`$ for $`i\ge2`$ and $`2d_0^{\rm raw}`$ at one. Subtracting the same half at all levels removes the constant term.

As on the minus side, $`g^j d_i,\ 0\le j<\phi_i,\ 0\le i\le m`$, form a basis of the completed local points. The only difference in the volume argument is that the plus residue field has order three. The additive integral basis consists of one and $`g^j e_i`$ for positive $`i`$. The logarithm lattice has index in volume three relative to this basis, as does the proposed basis by its constant entry $`-3/4`$. The triangular change from the proposed basis to $`\log d_0`$ and the pure $`g^j e_i`$ for $`i>0`$ thus has determinant one. In particular, use **the point $`d_0`$** as the coordinate at zero when computing a determinant.

For a class $`y`$ in the local Iwasawa module let $`P_i(y;Z)`$ be the polynomial of pairings with $`d_i`$ as in §2 of the preceding note. Both signs have
```math
P_i\equiv-\Phi_{3^{i-1}}(Z)P_{i-2}\pmod{Z^{3^{i-1}}-1}\quad(i\ge2).
                                                                         \tag{3}
```
At one the coefficient sum is $`P_0`$ on the plus side and zero on the minus side. The primitive Fourier sums of the logarithms are the corresponding Gauss sums, since all the corrections from lower fields drop out.

## 3. Four finite calculations

For a branch $`J`$, write $`d=1,D`$ according as its underlying good curve is $`E,A`$. Let $`\delta_d`$ be the corresponding quadratic character, trivial for one. For $`i\ge1`$ take $`\chi_i(4)=\xi_i`$, with parity that of the branch. Let $`q_i=3^{i+1}`$. Form
```math
\Theta_i(J)=\sum_{a\bmod q_i d}
 \chi_i^{-1}(a)\delta_d(a)\,
 \begin{cases}
   \operatorname{Re}F_E(a/(q_i d))/\omega_E^+ & (E,A),\\
   \operatorname{Im}F_E(a/(q_i d))/\omega_E^- & (C,B).
 \end{cases}
```
The lengths $`\omega_E^\pm`$ are primitive, so $`\omega_E^+=\Omega_E/2`$. For $`z`$ the integral zeta column on the respective branch, set
```math
V_i(J)=v_i(P_i(\operatorname{loc} z;\xi_i))=v_i\Theta_i(J).
```
This is the same comparison as (5) in the preceding note, now also on the plus Betti line using the real projection. In either sign the sum in the reciprocity law is unaveraged, and at positive $`i`$ the Euler factor at three is absent by ramification. The exact path scale on the plus part is the input from [`cassels-period-proof.md`](cassels-period-proof.md). For the minus part use [`companion-three.md`](companion-three.md) §5.

At layer zero on $`A`$, the trivial-character reciprocity law has the extra factor $`4/3`$ at three, canceled in valuation by $`\log d_0=-3/4`$. Thus $`v_3(P_0(\operatorname{loc} z))=v_3(576)=2`$, by [`three-bound.md`](three-bound.md) §3. On $`C`$ the conductor-three character is primitive, and the value in primitive imaginary units is eight up to sign, of valuation zero. This uses $`L(C,1)=4\Omega_C`$.

The calculation in [`cassels-cyclotomic-four.cc`](../checks/cassels-cyclotomic-four.cc) gives the following orders.

| $`q_i`$ | $`E`$ | $`A`$ | $`C`$ | $`B`$ |
|---:|---:|---:|---:|---:|
| 9 | 2 | 4 | $`\infty`$ | 4 |
| 27 | 4 | 12 | 2 | 4 |
| 81 | 8 | 12 | 10 | 10 |
| 243 | 22 | 32 | 20 | 22 |

In particular the conductor-nine vector for $`C`$ consists of three literal zeros. For each branch the orders at $`i=3,4`$ are less than $`\phi_i`$. Applying (3) to the zeta column modulo three in the shifted variable $`Z-1`$ gives
```math
V_i=\phi_{i-1}+V_{i-2}\qquad(i\ge5).               \tag{4}
```
Indeed the previous initial degree is below $`3^{i-2}`$, so the new one is below $`3^{i-1}`$. There are no further zeros. Together with the cubic calculation and the two rank-two real calculations [`cassels-full-analytic.md`](cassels-full-analytic.md) and [`cassels-companion-analytic.md`](cassels-companion-analytic.md), this proves the asserted analytic ranks under the indicated inputs.

## 4. A square matrix for the rank-zero branch

Use the minimal complex and height-one inequality of [`companion-three.md`](companion-three.md) §§1–2 on each component. The complex is
$`\big[\Lambda^{b+1}\xrightarrow{M}\Lambda^b\big]`$
in degrees one and two, with entries of $`M`$ in $`(3,X)`$ and integral zeta column $`z=c u`$, $`u`$ the signed maximal minors and $`c\in\Lambda`$. Here $`b+1`$ is the **relaxed** residual dimension. The identification of the relaxed space with the usual residual Selmer group used in the companion calculation needs the point hitting the local line. We only use that identification on $`E,B`$. The perfect complex and specialization inputs on the other two branches use the same vanishing of local and global invariants and compatibility of the unramified conditions. On $`C`$ the good curve used for Iwasawa theory is $`E`$.

For $`A`$ form the following square integral map over $`\mathbb Z_3`$:
```math
T_m:R_m^{b+1}\longrightarrow R_m^b\oplus\mathcal P_m^*,\qquad
   x\longmapsto\left(Mx,\langle\operatorname{loc} x,\ \cdot\ \rangle\right).
                                                                         \tag{5}
```
Here $`\mathcal P_m`$ is the point lattice of §2, the star denotes its integral dual, and localization is a cochain map on the full degree-one term. For coefficients modulo $`3^n`$ the kernel of (5) is precisely the usual Selmer group. This follows from the specialized complex in degrees one and two, the away conditions and local Tate duality at three. It works even if degree-two cohomology has three-torsion. In particular one must allow vectors killed by $`M`$ only after reduction modulo $`3^n`$.

At zero the determinant is, up to sign, $`P_0(\operatorname{loc} u)`$, by expansion along the last row. Since $`c(0)P_0(\operatorname{loc} u)`$ has valuation two, the determinant is nonzero and has valuation at most two. The two independent three-torsion classes of [`cassels-three.md`](cassels-three.md) force valuation at least two already from the kernel modulo three. Thus $`c(0)`$, and hence $`c`$, is a unit.

For the other levels, evaluate the group rings at all orders $`3^i,\ 0\le i\le m`$, with the coefficient action $`g\mapsto\xi_i^{-1}`$ and $`\xi_0=1`$. The difference in the number of group ring copies in source and target is one. Thus by the resultant calculation of [`cassels-cyclotomic.md`](cassels-cyclotomic.md) §5 the total evaluation cost is
```math
\sum_{0\le i<j\le m}\phi_i=\sum_{j=1}^m3^{j-1}.
```
On the point side use the pure coordinates of §2. At each positive $`i`$ the pairing row has the inverse Fourier trace form (11) of that note. Changing the last output coordinate to this functional contributes $`-3^{i-1}`$ in determinant valuation from the trace discriminant and division by $`3^i`$. The remaining block has the $`b`$ rows of $`M`$ and a last row of primitive Fourier evaluations of the columns of localization. Expansion gives $`P_i(\operatorname{loc} u;\xi_i)`$, of valuation $`V_i(A)`$ by the unit calculation. At zero keep the functional on $`d_0`$. The evaluation cost cancels the sum of the trace contributions exactly. Hence (5) has nonzero determinant with valuation
```math
\ell_m(A)=2+\sum_{i=1}^m V_i(A).             \tag{6}
```
Indeed the bounded kernels modulo $`3^n`$ force rank zero, and for large $`n`$ their orders stabilize at the index of (5). Kummer exactness gives precisely the stated finite three-primary order.

## 5. The three positive-rank branches

On $`E`$ a rational point hits the local Kummer line by [`cassels-base-three.md`](cassels-base-three.md) §2 and [`cassels-lines.md`](cassels-lines.md) §5. Therefore every residual localization column is finite, by global reciprocity. The same holds on $`B`$. At conductor 27, (3) gives a contribution of at least three from each such column, exactly as on the minus branch. Since $`V_2=4`$ in both cases, the proof of (7)–(12) in [`cassels-cyclotomic.md`](cassels-cyclotomic.md) gives
```math
\ell_m(J)=\sum_{i=1}^m(V_i(J)-2),\qquad J=E,B.      \tag{7}
```
Both have rank two with no new point index at three. In particular the original curve now has a relative comparison over the real tower of degree $`3^m`$, including its own positive-rank base.

On $`C`$ the unit value of $`P_0(\operatorname{loc} z)`$ forces $`b=0`$ and $`z`$ a basis of the global degree-one term, since all minors for $`b>0`$ belong to the maximal ideal. The relaxed lattice is $`R_m z`$, and the local pairing on this copy of $`R_m`$ is the only row of (5). At level zero it is an isomorphism. Put $`H_1=\Phi_3(g)`$. At level one, $`P_1(\operatorname{loc} z)`$ vanishes both at one by the point trace and at the primitive third roots by the conductor-nine zero, so it is identically zero. The only constraint comes from $`d_0`$, with a unit coefficient on the augmentation. The kernel is $`X R_1 z`$, also after reduction modulo every $`3^n`$. The two cubic point generators exhaust this kernel at every precision by Kummer injectivity and the rank calculation. In particular $`\ell_1(C)=0`$.

At level $`m\ge1`$ the restricted cubic point lattice is
```math
(X\nu_m/H_1) R_m z .
```
This follows by multiplying $`X R_1 z`$ by the trace polynomial from layer one. It is saturated, since the quotient is the free $`\mathbb Z_3`$-module $`\Lambda/(X\nu_m/H_1)`$. The image of the pairing annihilates both basis vectors $`d_1,g d_1`$ by corestriction. Remove their span from the point lattice and use its quotient dual as target. In the resulting square map the source evaluates at exactly the orders $`3^i`$ with $`i\in\{0,2,3,\ldots,m\}`$. The omitted logarithm block is pure because $`d_1`$ has trace zero. The same triangular volume argument therefore holds after deletion. At a positive retained index $`i`$, the evaluation cost is now $`3^{i-1}-2`$, while the trace contribution is unchanged. All retained primitive factors are nonzero. The determinant and finite-kernel argument gives rank two over every $`F_m`$ for $`m\ge1`$, no point index at three relative to $`F_1`$, and
```math
\ell_m(C)=\sum_{i=2}^m(V_i(C)-2).              \tag{8}
```
In (7) the two subtracted units of length arise from the zeta factor $`X`$ and the missing constant component. In (8) both come from dropping the component of degree two.

## 6. Analytic comparison and compositum

On any one of the four branches take two successive layers of equal rank. For a newly occurring order $`3^i`$, the product of the primitive twisted values divided by $`\Omega_J^{\phi_i}`$ is
```math
N_{\mathbb Q(\xi_i)/\mathbb Q}(\Theta_i(J))\,2^{-\phi_i}
 \begin{cases}
       3^{-(i+1)\phi_i/2}& (E,A),\\
       3^{-i\phi_i/2}    & (C,B).
 \end{cases}
```
For the even signs apply the Gauss sum formula to the real projection. The odd signs were treated in [`cassels-cyclotomic.md`](cassels-cyclotomic.md) §6. As there the discriminant contributes $`(i+1)\phi_i/2`$ in the inverse period ratio. On $`C,B`$ the finite correction subtracts $`\phi_i/2`$, since the minimal model of the ramified twist requires scaling by exponent $`(3^m-1)/2`$ at layer $`m`$. On $`E,A`$ the good model at three remains minimal. Thus the powers of three cancel, leaving the positive rational norm of valuation $`V_i`$ up to three-units. The regulator ratio contributes the rank to the valuation of its denominator by the point index results. The Tamagawa products and torsion orders are three-units throughout. This proves the relative valuation assertion for each branch by (6)–(8).

Finally $`L_m/F_m`$ is biquadratic. The four character projections over $`\mathbb Z_3`$ and restriction and corestriction with the local conditions identify the three-primary Sha of $`E/L_m`$ with the direct sum of the four branch groups. The same decomposition gives the ranks. The product of the four normalized analytic coefficients differs from the full one over $`L_m`$ by a positive rational three-unit. Here are the factors explicitly.

* The $`L`$-functions multiply by Artin formalism, with leading Taylor coefficients multiplying even at positive rank. The point lattices from the four characters are orthogonal and their sum has index a power of two by the character projectors multiplied by four. Heights scale by four from $`F_m`$, so the regulator correction is a power of two.
* The curve $`E`$ has good reduction at the ramified primes. Other places stay unramified over the rationals away from $`3,D`$. Thus the remaining component orders and the torsion corrections are three-units. For the torsion assertion one may decompose the three-torsion over the four characters.
* Set $`h=3^m`$ and $`\omega_1=\omega_E^+,\ \omega_2=\omega_E^-`$. The relative discriminant of $`L_m/F_m`$ has absolute norm $`(3D^h)^2`$. At every prime over three or $`D`$ the inertia group has order two and is tame, giving discriminant exponent two downstairs. There is no other ramification. The $`2h`$ complex places give $`(2\omega_1\omega_2)^{2h}`$ upstairs. Downstairs the product of the four real periods before finite corrections is $`(16\omega_1^2\omega_2^2/(3D))^h`$. The two finite corrections contribute $`3^{h-1}`$ downstairs. Including discriminants therefore gives
```math
\frac{\Omega_{E/L_m}}
               {\prod_{J=E,A,C,B}\Omega_{J/F_m}}=4^{-h}.
```

This proves the conditional comparison (1). It leaves the absolute rank-six leading coefficient open.

## Checks

With Bash and FLINT installed, run the following. The program reads the existing integral real table and rebuilds the imaginary table. The Python calculation independently evaluates the polynomials in the shifted cyclotomic basis, checks the finite trace recurrences and compares the determinant indices with (6)–(8) through layer 100.

Run from the [checks directory](../checks/).

```bash
build=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra cassels-cyclotomic-four.cc -o "$build/four" -lflint -lgmp -lmpfr
"$build/four" > "$build/four-outputs"
python3 -B cassels-cyclotomic-four.py "$build/four-outputs"
```

The companion calculation is in [`cassels-cyclotomic-four.py`](../checks/cassels-cyclotomic-four.py).
