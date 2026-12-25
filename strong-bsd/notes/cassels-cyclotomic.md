# Relative leading terms in the real cyclotomic tower at three

Proof attempt for review. The main input to check independently is the integral cohomology and zeta comparison in [`companion-three.md`](companion-three.md) §§1,2,4. The following is a consequence **conditional on those inputs**, with the comparison used at all primitive characters. It also uses the imaginary-period argument of §5 there and the point and analytic computations specified below.

Put
```math
E:y^2=x(x-10)(x-17),\qquad D=15121,\quad A=E_D,\quad B=E_{-3D},
 \qquad F_m=\mathbb Q(\mu_{3^{m+1}})^+\quad(m\ge0).
```
Use the full BSD quotient
```math
\mathcal B_M=\frac{L''(B/M,1)\,\#B(M)_{\rm tors}^2}
                     {2\Omega_{B/M} R_{B/M} \prod_v c_v(B/M)}
```
with summed logarithmic $`x`$-heights and the discriminant included in the period. My claim is that both ranks over every $`F_m`$ are two, the quotient $`\mathcal B_{F_m}/\mathcal B_{\mathbb Q}`$ is positive rational, and
```math
\boxed{\quad v_3(\mathcal B_{F_m}/\mathcal B_{\mathbb Q})
    =\log_3\#\mathrm{Ш}(B/F_m)[3^\infty]=\sum_{i=1}^m(W_i-1).\quad}          \tag{1}
```
Here $`W_1=W_2=3,\ W_3=9`$, and $`W_i=2\cdot3^{i-2}+W_{i-2}`$ for $`i\ge4`$. Starting at $`m=0`$ this gives
```math
0,\ 2,\ 4,\ 12,\ 32,\ 94,\ 276,\ 824,\ 2464.
```
In particular the two rational classes persist while the finite three-primary group grows. There is no hypothesis of absolute BSD. The real leading coefficient in rank two over the rationals cancels, so (1) cannot prove its exact value.

## 1. Local points with compatible traces

Index the local fields by the **real layer** throughout, one less than the conductor exponent in [`companion-three.md`](companion-three.md). Put
```math
K_i=\mathbb Q_3(\zeta_{3^{i+1}}),\quad
 e^-=(1-\sigma_{-1})/2,\quad g=\sigma_4,\quad
 \phi_i=2\cdot3^{i-1}\ (i\ge1),\qquad\phi_0=1 .
```
The roots are compatible under cubing and $`\sigma_a`$ acts by the $`a`$-th power on them. Use the quadratic twist isomorphism at the unique place above three. The three-completion of $`B(F_{i,3})`$ identifies with
$`\mathcal P_i=\widehat A(\mathfrak p_{K_i})^-`$.
Indeed the quadratic extension has degree a unit at three and $`A`$ has good supersingular reduction with four points over the residue field. The local Tate pairings on the two sides differ by a factor of two, a unit. There is no local three-torsion. The first nonzero term of the reduced multiplication by three has degree nine, so a parameter of order three would have valuation $`1/8`$ in units with $`v(3)=1`$. The ramification index is $`2\cdot3^i`$.

Write $`f(t)`$ for the formal logarithm of $`A`$, in parameter $`-x/y`$ for the displayed twist model and differential $`dx/(2y)`$. It is odd with integral derivative and linear coefficient one. There exists $`h(t)\in t\mathbb Z_3[[t]]`$ such that
```math
f(h(t))+\tfrac13 f(h((1+t)^9-1))=t .                            \tag{2}
```
In fact Frobenius squared on the reduction is $`[-3]`$, as $`a_3=0`$, and inversion negates the parameter. For any integral $`h`$ vanishing at zero this gives
$`[3]h(t)\equiv-h((1+t)^9-1)\pmod3`$.
If two integral series with zero constant term are congruent modulo three, their logarithms differ by an element of $`3\mathbb Z_3[[t]]`$. To see this, in degree $`j`$ of the logarithm use integrality of $`j f_j`$ and
$`\binom{j}{k}/j=\binom{j-1}{k-1}/k`$ with $`3^k/k\in3\mathbb Z_3`$ for $`k\ge1`$. Thus the left side of (2) is integral. Its coefficient of $`t^r`$ depends on the $`r`$-th unknown coefficient with multiplier $`1+9^r/3`$, a unit. Recursion gives (2).

Apply $`e^-`$ in the formal group to the point with parameter $`h(\zeta_{3^{i+1}}-1)`$ to get $`d_i`$. Writing $`e_i=e^-\zeta_{3^{i+1}}`$ and putting the negative-index points equal to zero, one obtains
```math
\log d_i=e_i-\tfrac13\log d_{i-2},\qquad
 \operatorname{Tr}_{K_i/K_{i-1}} d_i=-d_{i-2}\quad(i\ge1).             \tag{3}
```
Here the second trace is a sum of points, including zero at $`i=1`$. All the series converge at the indicated parameters. The trace of $`e_i`$ vanishes for $`i\ge1`$, and the point logarithm is injective by absence of three-torsion.

For each $`m`$ a basis of $`\mathcal P_m`$ consists of $`g^j d_i`$ for $`0\le i\le m,\ 0\le j<\phi_i`$. First, $`g^j e_i`$ with these indices form an integral basis of $`\mathcal O_{K_m}^-`$. The powers of the top root span the ring of integers. Group them by their exact order, project to the minus part and use $`\Phi_{3^i}(g)e_i=0`$ for $`i\ge1`$. This leaves $`3^m`$ generators, the rank of the minus part. Equation (3) changes this basis by a triangular matrix of determinant one over $`\mathbb Q_3`$. Finally the logarithm lattice and $`\mathcal O_{K_m}^-`$ have the same volume. The logarithm identifies the sufficiently deep formal and additive filtrations. Above that depth the graded quotients agree by the parameter, also after the exact minus projection, and the residue field has zero minus part. Hence the displayed points form a basis. This volume comparison allows lower-level denominators in (3).

## 2. The finite character tests

Let $`\Gamma=1+3\mathbb Z_3,\ \Lambda=\mathbb Z_3[[X]],\ X=g-1,\ \mathfrak m=(3,X)`$. Write $`L`$ for the local Iwasawa complex in the minus component for $`T_3A`$, as in the cited note. For $`y\in H^1(L)`$ with corestriction-compatible components $`y_i`$ define
```math
P_i(y;Z)=\sum_{j=0}^{3^i-1}\langle g^j y_i,d_i\rangle_{K_i} Z^j,
 \qquad F_i(y)=P_i(y;\xi_i)\quad(i\ge1).
```
Use a primitive $`3^i`$-th root $`\xi_i`$, $`\mathcal O_i=\mathbb Z_3[\xi_i]`$ and $`v_i(\xi_i-1)=1`$, so $`v_i(3)=\phi_i`$. The action of $`g`$ on $`F_i`$ is multiplication by $`\xi_i^{-1}`$. For $`i\ge2`$, summing coefficients in each class modulo $`3^{i-1}`$ gives
```math
P_i(y;Z)\equiv-\Phi_{3^{i-1}}(Z)P_{i-2}(y;Z)
                         \pmod{Z^{3^{i-1}}-1}.                         \tag{4}
```
Indeed the group sum of the classes is restriction of their corestriction. Transfer the restriction across the pairing by (3), then corestrict once more. The result repeats the coefficients from $`i-2`$ three times with a negative sign. At $`i=1`$ the coefficient sum is zero.

For $`i=2`$ this gives $`P_2=\Phi_3 D_y`$ with $`D_y(1)=-\langle y_0,d_0\rangle`$. If $`y_0\bmod3`$ is a local Kummer class, the latter vanishes modulo three. Consequently $`v_2 F_2(y)\ge3`$, two from $`\Phi_3(\xi_2)`$ and one from $`D_y`$.

Write $`z`$ for the integral global zeta element, $`\chi_i(-1)=-1,\ \chi_i(4)=\xi_i`$ for the character of conductor $`q_i=3^{i+1}`$, and $`\delta`$ for the quadratic character of conductor $`D`$. Set
```math
\Theta_i=\sum_{a\bmod q_i D}\chi_i^{-1}(a)\delta(a)
      \frac{\operatorname{Im}F_E(a/(q_iD))}{\omega_E^-},
 \qquad F_E(t)=\lim_{s\downarrow0}\sum_{n\ge1}
                   \frac{a_n(E)}{n}e^{2\pi i n(t+is)} .
```
Here $`\omega_E^-`$ is the positive primitive imaginary length. Use the comparison
```math
v_i F_i(\operatorname{loc} z)=v_i\Theta_i.           \tag{5}
```
For precision, the cited §4 uses Kato 12.5(1) at weight two and $`r=1`$, on the primitive minus Betti lattice, with the unaveraged character sum of the dual exponential. The same argument applies at conductor $`q_i`$. The primitive Fourier sum of $`\log d_i`$ with weights $`\chi_i^{-1}`$ is exactly $`\tau(\chi_i^{-1})`$ by (3). The lower field is killed and the odd projection is absorbed. Expanding the local trace in the pairing gives the product of the two Fourier sums equal to $`\pm2F_i`$. There is no division by $`3^i`$ in this step. The ramified Euler factor at three is absent. The complex identity, with $`\mathrm i=\sqrt{-1}`$, is
```math
\Theta_i=\frac{\tau(\chi_i^{-1}\delta)L(A,\chi_i,1)}
                   {\mathrm i\omega_E^-}
   =\chi_i^{-1}(D)\delta(q_i)
       \frac{\tau(\chi_i^{-1})L(A,\chi_i,1)}{\mathrm i\omega_A^-},
 \qquad \omega_A^-=\omega_E^-/\sqrt D .                                \tag{6}
```
This uses the radial limit, cancellation of the real parts, and the coprime Gauss sums. The comparison with the elliptic lattice in (5) is one of the inputs flagged above.

The program [`cassels-cyclotomic.cc`](../checks/cassels-cyclotomic.cc) uses the certified edge routine of [`companion-three.cc`](../checks/companion-three.cc). Every denominator $`q_iD`$ is coprime to the conductor of $`E`$, so the two endpoints of the paths are equivalent cusps, as required by the period argument. It sums the signed $`\delta`$-weighted paths at $`a\equiv\pm4^j\bmod q_i`$ into coefficient $`j`$. The resulting polynomial $`U_i`$ satisfies $`\Theta_i=U_i(\xi_i^{-1})`$.

| $`i`$ | $`q_i`$ | units | edges after pairing | $`v_i\Theta_i`$ |
|---:|---:|---:|---:|---:|
| 1 | 9 | 90,720 | 1,617,224 | 4 |
| 2 | 27 | 272,160 | 5,697,288 | 4 |
| 3 | 81 | 816,480 | 19,821,036 | 10 |
| 4 | 243 | 2,449,440 | 68,242,508 | 22 |

In particular $`U_1=192(Z-1)^2`$. For $`i=2,3,4`$ the first nonzero coefficient of $`U_i(1+X)`$ modulo three has index $`4,10,22`$, respectively, less than $`\phi_i`$. The fourth row is a check on the subsequent induction. The script [`cassels-cyclotomic.py`](../checks/cassels-cyclotomic.py) reduces the polynomials modulo $`\Phi_{3^i}`$ and takes the minimum of $`\phi_i v_3(b_j)+j`$ on the nonzero shifted coefficients. These numbers are distinct modulo $`\phi_i`$.

## 3. The global matrix is determined

Use the perfect complex and height-one inequality of [`companion-three.md`](companion-three.md) (2)–(4). Specifically the global condition is unramified away from three and unrestricted at three. We assume the stated specializations of the complexes by derived reduction and the integral inequality for $`z`$. In degrees one and two the minimal global model and its local target are
```math
C=[\Lambda^{d+1}\xrightarrow{M}\Lambda^d],\qquad L=\Lambda^2[-1],
 \qquad d=\dim_{\mathbb F_3}\operatorname{Sel}_3(B)-1.
```
The residual columns of localization are finite by reciprocity with a rational point generating the local Kummer line. See [`cassels-companion.md`](cassels-companion.md) §1 for the two independent points and the local test. In particular $`d\ge1`$. The height-one inequality implies $`z=c u`$ with $`c\in\Lambda`$ and $`u`$ the column of signed maximal minors, so $`z\in\mathfrak m^d\Lambda^{d+1}`$. By §2 each column of localization contributes valuation at least three at $`i=2`$, and $`\mathfrak m`$ specializes into the maximal ideal. The exact answer four forces $`d=1`$ and
$`z\notin\mathfrak m^2\Lambda^2`$. This also proves $`\mathrm{Ш}(B/\mathbb Q)[3^\infty]=0`$ by Kummer theory.

Now $`M(0)`$ kills two independent integral Kummer classes, hence is the zero row. Both entries of $`M`$ are multiples of $`X`$. Since $`z\notin\mathfrak m^2\Lambda^2`$, one of the quotients by $`X`$ and also $`c`$ must be units. Changing basis in degree one gives
```math
M(v)=X,\qquad M(w)=0,\qquad z=Xw.                       \tag{7}
```
Thus equality holds in the assumed height-one bound at every prime of this component.

Write $`\omega_m=g^{3^m}-1,\ \nu_m=\omega_m/X,\ R_m=\Lambda/(\omega_m)`$. At the real layer $`F_m`$, Shapiro and the quadratic twist identify the specialized complex with the relaxed one for $`T_3B`$. Formula (7) gives
```math
H^1_{\rm rel}(F_m,T_3B)=R_m w\oplus\mathbb Z_3\nu_m v,\qquad
  H^2_{\rm rel}(F_m,T_3B)=\mathbb Z_3                                  \tag{8}
```
with trivial group action on the second cohomology. Both formulas reduce exactly modulo $`3^n`$, since the kernel of $`X`$ in a cyclic group ring consists of the constant coefficient vectors, even modulo $`3^n`$. The unramified conditions agree with Kummer conditions away from three at every level. Indeed the extensions are unramified there and the geometric component groups have order prime to three. Poitou–Tate duality therefore gives a cyclic **strict** group of order $`3^n`$ at every $`m,n`$, with trivial action, dual to the finite-coefficient second cohomology. Strict means zero local class at three.

At layer zero the two integral classes $`v,w`$ are in the point lattice since the full rank is two and $`\mathrm{Ш}[3^\infty]=0`$. More explicitly, by (8) relaxed cohomology modulo $`3^n`$ already has the same order $`3^{2n}`$ as the rational point image. Under restriction these two classes become $`\nu_m v,\nu_m w`$ by the sum over the group in the induced coefficient module. The projection $`R_m\to R_i`$ for $`i\le m`$ gives corestriction. These identifications also follow by multiplying by the trace polynomial on the specialized free complexes.

## 4. No new zeros

For brevity let $`P_i,F_i`$ now denote the functions of $`\operatorname{loc} w`$ in §2. From (5),(7) one has
```math
W_i=v_i F_i=v_i\Theta_i-1.
```
This gives $`W_1=3,\ W_2=3,\ W_3=9`$. If $`W_j<\phi_j`$, then $`P_j(1+X)\bmod3`$ has initial degree $`W_j`$. Conversely any such initial degree below $`\phi_j`$ gives that valuation. For $`i\ge4`$, (4) reduces to
```math
P_i(1+X)\equiv -X^{\phi_{i-1}}P_{i-2}(1+X)
                             \pmod{3,\ X^{3^{i-1}}}.
```
The initial degrees at $`j=2,3`$ are less than $`3^j`$. Inductively
```math
W_i=\phi_{i-1}+W_{i-2}<3^{i-1}<\phi_i
                        \qquad (i\ge4).                                \tag{9}
```
Thus every primitive specialization is nonzero. By (6) this accounts for all nonconstant characters in $`L(B/F_m,s)`$, since twisting $`A`$ by $`-3`$ absorbs the odd quadratic character at three. The base analytic rank two from [`cassels-companion-analytic.md`](cassels-companion-analytic.md) gives the same analytic rank at every layer.

## 5. The integral pairing index

Write a star for the $`\mathbb Z_3`$-linear dual. Localizing (8) and pairing against points gives a map to $`\mathcal P_m^*`$. It kills $`\nu_m v,\nu_m w`$ because those are restrictions of points. Its image annihilates $`\mathcal P_0`$ by corestriction and finiteness of the classes at layer zero. The induced map is
```math
\lambda_m:R_m/(\nu_m)\ \longrightarrow\
                     (\mathcal P_m/\mathcal P_0)^*,\qquad
               r\longmapsto\langle r w_m,\ \cdot\ \rangle .             \tag{10}
```
Here $`w_m`$ denotes the localized class and the harmless quadratic factor of two can be retained. Both lattices have rank $`3^m-1`$. The target quotient before dualizing is free by §1.

To compute the determinant, first use evaluation $`r\mapsto(r(\xi_i^{-1}))_{1\le i\le m}`$ on the source. Its image in $`\bigoplus_{i=1}^m\mathcal O_i`$ has index of three-adic length
```math
a_m=\sum_{1\le i<j\le m}\phi_i=\sum_{j=1}^{m-1}(3^j-1).
```
Indeed $`\nu_m=\prod_{i=1}^m\Phi_{3^i}(g)`$, and separating the last factor costs the valuation of its resultant with the earlier product. Each later factor evaluates to three at each earlier root. This proves the formula by induction.

On the point side use rational logarithm coordinates $`g^j e_i\leftrightarrow\xi_i^j`$, omitting $`e_0`$. By §1 the change from the point basis to this rational basis has determinant one. For $`a\in\mathbb Q_3(\xi_i)`$, the functional on the pure $`i`$-th summand has value
```math
3^{-i}\operatorname{Tr}_{\mathbb Q_3(\xi_i)/\mathbb Q_3}
                        (a\,r(\xi_i^{-1}) F_i).                         \tag{11}
```
Indeed one can corestrict to $`K_i`$ first. For $`a=\xi_i^j`$, invert the Fourier transform on $`3^i`$ coefficients at index $`-j`$. Keeping only primitive characters projects $`\log d_i`$ to $`e_i`$ by (3), and the other primitive evaluations are precisely the Galois conjugates. This explains the denominator in (11), in contrast to the unaveraged product in (5).

The integral trace pairing on $`\mathcal O_i`$ has determinant valuation $`i\phi_i-3^{i-1}`$, by evaluating $`\Phi'_{3^i}`$ at $`\xi_i`$. Multiplication by $`F_i`$ contributes $`W_i`$. Hence the full determinant is nonzero, and its three-adic valuation is
```math
a_m+\sum_{i=1}^m \big(W_i-i\phi_i+i\phi_i-3^{i-1}\big)
                    =\sum_{i=1}^m(W_i-1).                               \tag{12}
```
Individual summands before adding $`a_m`$ may be negative. The two lattices in (10) are essential here.

For every $`n`$, the kernel of the original pairing modulo $`3^n`$ is the usual $`3^n`$-Selmer group by local duality and (8). The point quotient at three reduces to $`\mathcal P_m/3^n`$, and the finite Kummer subgroup is its own annihilator. The two restricted rational generators form a direct summand of the relaxed lattice, since $`\nu_m`$ is a primitive coefficient vector. The remaining kernel has order bounded by the determinant index, with equality for $`n`$ beyond the largest elementary divisor exponent of (10). Thus the rank over $`F_m`$ is two, the restricted point lattice has index prime to three in the full point lattice, and Kummer exactness identifies (12) with the length of $`\mathrm{Ш}(B/F_m)[3^\infty]`$. For the point index one can also use injectivity of restriction on $`H^1(\mathbb Q,B[3])`$, since $`B[3](F_m)=0`$.

## 6. Relative periods and regulators

Put $`h=3^m,\ k=(h-1)/2,\ b_m=\sum_{i=1}^m(i+1)\phi_i`$. The conductor-discriminant formula gives $`{\rm disc}(F_m)=3^{b_m}`$. The rational minimal model of $`B`$ has discriminant valuation six at three. Over the totally ramified local field rescale the coordinates by the second and third powers of a uniformizer to exponent $`k`$. This is integral because the twist parameter has valuation $`h`$, now reduced to one. The discriminant valuation is again six, so the resulting equation is minimal. It is type $`I_0^*`$ by the three distinct roots of the good cubic after removing the twist. The old differential is the new one times the inverse $`k`$-th power of the uniformizer. Hence
```math
\Omega_{B/F_m}=\Omega_B^h\,3^{k-b_m/2},\qquad
  \Omega_B=\frac{2\omega_A^-}{\sqrt3},\qquad
  \frac{R_{B/F_m}}{R_{B/\mathbb Q}}=\frac{h^2}{I_m^2}
```
where $`I_m`$ is the free point index, a three-unit by §5. The other finite places are unramified and require no scaling. The regulator uses heights multiplied by $`h`$ on rational points. All Tamagawa factors and torsion orders are prime to three, by the component groups already used and the local torsion test.

For a fixed $`i\ge1`$ multiply (6) over the $`\phi_i`$ primitive characters. Pairing opposite characters in the Gauss sums cancels the signs from $`\mathrm i`$, and the character factors at $`D`$ multiply to one. Thus
```math
\prod_{\psi:\ {\rm ord}(\psi)=3^i}
   \frac{L(B,\psi,1)}{\Omega_B}
     =N_{\mathbb Q(\xi_i)/\mathbb Q}(\Theta_i)\,
       2^{-\phi_i}\,3^{-i\phi_i/2}.
```
Here $`\psi`$ ranges over even characters of the real tower. Each norm is positive with three-adic valuation $`v_i\Theta_i`$ by total ramification. As $`b_m/2-k=\sum_{i=1}^m i\phi_i/2`$, the factor of three from the periods cancels the indicated powers exactly. In particular, writing $`t_M=\#B(M)_{\rm tors},\ C_M=\prod_v c_v(B/M)`$, the full relative formula is
```math
\frac{\mathcal B_{F_m}}{\mathcal B_\mathbb Q}
  =\frac{I_m^2}{3^{2m}}\left(\frac{t_{F_m}}{t_\mathbb Q}\right)^2
    \frac{C_\mathbb Q}{C_{F_m}}\,
       2^{1-h}\prod_{i=1}^m N_{\mathbb Q(\xi_i)/\mathbb Q}(\Theta_i).
                                                                         \tag{13}
```
Its valuation is $`\sum_i v_i\Theta_i-2m=\sum_i(W_i-1)`$. This proves the proposed comparison (1) under the stated inputs. It leaves the absolute rank-two normalization undetermined.

## Reproducing the finite data

With Bash, FLINT, GMP and MPFR, use a temporary build directory.

Run from the [checks directory](../checks/).

```bash
build=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -O3 cassels-cyclotomic.cc -o "$build/levels" -lflint -lgmp -lmpfr
"$build/levels" > "$build/level-outputs"
python3 -B cassels-cyclotomic.py "$build/level-outputs"
```

The checker also compares the trace relation on the integer vectors through conductor 243 and the index identities through layer 100. Those checks test the finite arithmetic, while the all-layer assertion uses (9) and the cohomology arguments.
