# An ordinary prime-order height formula using discriminant minus 59

For the curve $`E:y^2=x(x-10)(x-17)`$ of conductor $`N=19040`$, change the quadratic field in the logarithmic Rankin integral to
```math
d=59,\qquad K=\mathbb Q(\sqrt{-d}),\quad
       \mathcal O=\mathcal O_K,\quad \chi=\left(\frac{-d}{\cdot}\right).
```
This changes two features of the comparison at once. The only inert prime of $`N`$ is 2, with exponent five. The two multiplicative-prime corrections of [`marked-height-tail.md`](marked-height-tail.md) disappear and the separated Jacobian-height tail converges in ordinary order. The class number is three, so the norm counts require **all nine ordered pairs** of CM labels. The resulting height is the pairing of two sums, each rational over $`K`$.

We give a conditional formula with the geometric inputs specified in §8. Its analytic version needs none of the integral model hypotheses. The formula uses neither a Gross–Zagier normalization for the varying levels nor an assertion of strong BSD in rank two.

## 1. Notation and result

Use the notation of [`marked-eisenstein.md`](marked-eisenstein.md) with $`M=d`$, in particular $`V_a F(z)=F(az)`$, and set
```math
\begin{gathered}
       C=2\pi/\sqrt d,\qquad \kappa=\log(\pi/d^2)+\gamma_{\rm Euler},\\
       \theta=A_0/C,\qquad D_1=(\partial_t-\kappa)A_t|_{t=0}/C,\\
       P=\{19,29\},\qquad Q=\{41,53\},\qquad
       b_0=\prod_{l\in P\cup Q}l,\qquad L=d N b_0,\\
       \mathcal A=\prod_{l\in P}(1-lV_l)\prod_{l\in Q}(1-V_l),
       \qquad
       \mathcal B=\prod_{l\in P}(1-V_l)\prod_{l\in Q}(1-lV_l).
 \end{gathered}
```
These four primes and $`3,5,7,17`$ all split in $`K`$, while $`2`$ is inert. Define
```math
\begin{aligned}
       X_0&=\mathcal A\theta,& Y_0&=\mathcal B V_N\theta,\\
       X&=\mathcal A D_1,& Y&=\mathcal B V_ND_1,\\
       H&=\operatorname{pr}(XY),& g&=X^+Y^+,\\
       H_h&=\operatorname{pr}\big((V_h X_0)Y+X(V_hY_0)\big),&
       \Theta_h&=(V_hX_0)Y_0+X_0(V_hY_0).
 \end{aligned}
```
Here $`+`$ means positive Fourier modes, $`\operatorname{pr}`$ is the weight-two cusp projection at $`L`$ or $`Lh`$, and the superscripts $`1,2`$ on $`H_h,\Theta_h`$ denote the respective summands. Use the weights $`\lambda_{l^a}=-(1-\chi(l)^a)\log l`$, zero off prime powers. Write $`U_l v(n)=v(ln)`$ on sequences, $`f`$ for the normalized elliptic newform and $`\Omega_E`$ for the full real period.

Choose once and for all a rational polynomial $`P_f`$ in good split Hecke operators away from $`3L`$, giving the $`f`$-isotypic projection at $`8L`$. The split-prime argument of [`marked-height-tail.md`](marked-height-tail.md) §1 applies. Indeed restriction of the characteristic-zero representation of this non-CM $`E`$ to $`G_K`$ is irreducible by open image. Another system with the same split traces has the same restriction by Chebotarev and trace determination, hence differs at most by $`\chi`$. The twist has conductor exponent two at $`d`$, whereas $`d\parallel 8L`$. Finite rational interpolation gives $`P_f`$. The same polynomial acts as the isotypic projection on each level $`L,2L,4L`$. Extend its action by $`(T_l v)(n)=v(ln)+l v(n/l)`$, with zero at noninteger indices. Define
```math
\begin{aligned}
     A_f^*&=\prod_{l\mid d b_0}(l+1+a_l(f)),&
     S(v)&=A_f^*(P_f v)_1,\\
     F_2&=(1-U_2^2)(1-U_2^2/4),&
     \mathfrak t&=S F_2(1-U_d),\\
     B_d&=-(\log d)^2\sum_{j\ge1} S F_2(\Theta_{d^j}).              \tag{1}
 \end{aligned}
```
The sum for $`B_d`$ is finite by the zero constant terms. Take $`B`$ greater than every Fourier index in these finite tests, including terms before cancellations. All tested indices are among $`m,4m,16m`$ and their multiples by $`d`$, with $`m`$ supported on good split primes away from $`3L`$. Put
```math
\mathcal I=\{l^a:\ l\text{ inert prime},\
                                     l\nmid L,\ a\ge1\text{ odd}\}.
```
For each $`h\in\mathcal I`$ use the absolute Jacobian pairing of [`marked-exceptions.md`](marked-exceptions.md) (3) on the diagonal split quotient of quaternion parameter $`Nh`$. With the CM divisors of §5 put
```math
\mathcal H_h(n)=
                  H(Z_1(n),E_0)+H(Z_2(n),E_0).
```
The $`H(\ ,\ )`$ with two arguments denotes the height pairing.

**Theorem under the inputs of §8.** For $`h\in\mathcal I,\ h>B`$,
```math
\mathfrak t(H_h)=\tfrac12\mathfrak t(\mathcal H_h).
                                                                        \tag{2}
```
Moreover
```math
\boxed{\begin{aligned}
       -1554432\ \frac{L''(E,1)}{2\Omega_E}
         ={}&-\mathfrak t(g)+B_d
            +\sum_{\substack{h\in\mathcal I\\h\le B}}
                             \lambda_h\,\mathfrak t(H_h)\\
           &+\frac12\lim_{Y\to\infty}
                    \sum_{\substack{h\in\mathcal I\\B<h\le Y}}
                               \lambda_h\,\mathfrak t(\mathcal H_h).
 \end{aligned}}                                                        \tag{3}
```
The cutoff is in increasing $`h`$. The higher powers converge absolutely. Replacing $`\mathfrak t(\mathcal H_h)/2`$ in the last line by $`\mathfrak t(H_h)`$ gives the analytic statement. The nonconvergence result for a separated height series with the field of discriminant $`-3`$ uses a different set of inert base primes and does not apply to (3).

## 2. The analytic scalar and the Fricke operator at 59

Write $`A_f=4\pi^2(f,f)_N`$ with unnormalized Petersson integral. We use $`A_f=3072\omega^+\omega^-`$ and $`\Omega_E=2\omega^+`$ from [`marked-eisenstein.md`](marked-eisenstein.md) §6. The new exact twist input is
```math
\sqrt d\,L(E\otimes\chi,1)=32\omega^- .                 \tag{4}
```
Its verification is below. The four split factors have product
```math
Z=\prod_{l\mid b_0}\#E(\mathbb F_l)
                    =16\cdot36\cdot44\cdot64=1622016 .
```
The Rankin pairing of [`marked-eisenstein.md`](marked-eisenstein.md) (5) applies at $`M=d`$. The newness and auxiliary traces in [`marked-green.md`](marked-green.md) §1 apply unchanged, since $`d`$ is prime to $`N`$ and all four auxiliary primes split. The multiplier derivatives disappear by the central double zero. Hence
```math
\mathcal T(H)=\frac{(H,f)_L}{(f,f)_N}
           = Z\frac{\sqrt d\,L(E\otimes\chi,1)L''(E,1)}{2A_f}
           = \frac Z{48}\frac{L''(E,1)}{2\Omega_E}.                 \tag{5}
```

At level $`d`$, for the determinant-normalized Fricke operator $`W_d`$,
```math
\theta|W_d=-i\theta,\qquad
                  D_1|W_d=iD_1-i\log d\,\theta .                   \tag{6}
```
At this level the weight-one cusp space cannot simply be discarded using a valence bound. Here is the extra argument. The Fourier calculation of [`marked-eisenstein.md`](marked-eisenstein.md) gives the two constants of $`A_t`$, before and after $`W_d`$, as
```math
L(\chi,1+2t)y^t,\qquad
       -i\sqrt{\pi/d}\,
          \frac{\Gamma(t+1/2)}{\Gamma(1+t)}L(\chi,2t)(dy)^{-t}.
```
By the functional equation of the odd quadratic character their ratio at zero is $`-i`$. The holomorphic residual $`\theta|W_d+i\theta`$ vanishes at both cusps using $`W_d^2=-1`$. The family $`A_t`$ is orthogonal against all weight-one cusp forms with character $`\chi`$ by unfolding at infinity and taking the zero constant of the cusp form. This continues and differentiates near zero by cusp decay. The same holds after $`W_d`$ since it preserves the cusp space. Therefore the residual cusp form vanishes.

The lowering operator of [`marked-spectrum.md`](marked-spectrum.md) §2 takes $`D_1`$ to $`y\overline\theta`$, also on the constant term. The first identity of (6) implies that $`D_1|W_d-iD_1`$ is holomorphic, including at cusps by the growth bound. Use the two displayed constants and
```math
(L'/L)(\chi,0)+(L'/L)(\chi,1)
                 =\log(\pi/d)+\gamma_{\rm Euler}+\log 2
```
to see that $`D_1|W_d-iD_1+i\log d\,\theta`$ has zero constant at infinity. It is a $`-i`$-eigenvector of $`W_d`$, so has zero constant also at zero. Orthogonality as above proves the second identity.

At level $`L`$ the product of the two dilation characters in (6) is $`\chi(N)=-1`$. Thus the $`W_d`$ transform of $`XY`$ has the original leading product with the same sign, plus terms of derivative order at most one. Pairing the latter with $`f`$ gives zero. The split involutions exchange the split multipliers with product of scalars one. Their trace factors at zero are independent of the order of the exchange. This proves the equality of the pairings with every $`W_S f`$ for $`S\subset\{l:l\mid d b_0\}`$, as in [`marked-height-tail.md`](marked-height-tail.md) §1. The Gram row sum gives
```math
P_f H=\frac{\mathcal T(H)}{A_f^*}\sum_S W_S f .
```
At the support of $`S`$ in (1) the normalized $`d`$-dilation in this vector contributes $`d`$ times the undilated coefficient when $`U_d`$ is applied. The undilated part contributes $`a_d(f)=-12`$. The additional indices divisible by 2 in $`F_2`$ give zero because $`a_2(f)=0`$. Thus $`\mathfrak t(H)=(1-d-a_d(f))\mathcal T(H)=-46\mathcal T(H)`$, proving the scalar of (3).

### Checking the twist

Run [`marked-59.py`](../checks/marked-59.py) from the [checks directory](../checks/README.md) with cypari2 available.

```sh
python3 -B marked-59.py
```

It gives conductor $`66278240=Nd^2`$, sign $`+1`$, the ratio 32 in (4), and the split factors and scalar above. The integral Hecke list comes from PARI. A separate replay in [`marked-coefficients.cc`](../checks/marked-coefficients.cc) checks all 228,480 coefficients used here and in [`marked-eisenstein.md`](marked-eisenstein.md) by direct prime counts and the Hecke recurrence. For odd primes it sums the quadratic character of the cubic, including the singular point at multiplicative reduction. At the additive prime 2 it uses the zero coefficient. The remaining operations before the final reporting are scaled integer arithmetic.

For the denominator, let $`G(z)=\sum_{n>0}a_n(f)\mathrm e(nz)/n`$. By Gauss summation $`i\sqrt d\,L(E\otimes\chi,1)=\sum_{a\bmod d}\chi(a)G(a/d)`$, with limiting cusp values. All the cusps $`a/d`$ with nonzero character are equivalent to 0 at level $`N`$. Under the modular parametrization multiplier bound $`c_\phi\le2`$ of [`marked-eisenstein.md`](marked-eisenstein.md) §6, each $`c_\phi(G(a/d)-G(0))`$ lies in the elliptic period lattice. The signed sum is purely imaginary, so the ratio in (4) is in $`\tfrac12\mathbb Z`$.

The sign-plus approximate functional equation is the exact series
```math
L(E\otimes\chi,1)=
             2\sum_{n\ge1}\chi(n)a_n(f)\rho^n/n,\qquad
               \rho=\exp(-2\pi/(d\sqrt N)).
```
It follows by splitting the Mellin integral at the Fricke point. We have $`\rho<1-1/2000`$, so the tail after $`2^{17}`$ using $`|a_n(f)|\le2n`$ is at most $`8000\exp(-2^{17}/2000)<2^{-80}`$. With $`S_0=2^{160}`$, the Machin and AGM calculations have the bounds of [`marked-eisenstein.md`](marked-eisenstein.md) §6. In particular the scaled period error is at most $`2^{17}/S_0`$ in real units. The rounded exponential argument has error below $`2^{14}/S_0`$ and absolute value below $`10^{-3}`$. Its Taylor tail after degree 32 is below $`2^{-300}`$, and each term's rounding error at fixed argument is at most the preceding error divided by 1000 plus $`1/S_0`$. Thus the rounded $`\rho`$ has error at most $`2^{16}/S_0`$. All powers used have error at most $`2^{34}/S_0`$ by the telescoping product estimate and the verified rounded value below one. The scaled sum, including divisions, differs from the truncated series by less than $`2^{54}/S_0`$. The final square-root scaling and the tail preserve an error below $`2^{-75}`$ in the comparison with $`32\omega^-`$. The checked difference is below $`2^{-65}`$ with $`\omega^->1/2`$, enough for the stated denominator bound.

## 3. Ordinary convergence and the two telescopes

Write $`r(t)=\sum_{a\mid t}\chi(a)`$ for $`t>0`$, zero off the positive integers, and $`a(j),b(j)`$ for the coefficients of $`X_0,Y_0`$. The positive coefficients of $`X,Y`$ have the same expansion by $`\lambda_h`$ as in [`marked-green.md`](marked-green.md) §2 and the negative coefficients use $`-a(m),-b(m)`$ with the same incomplete gamma kernel. All individual constants and their first derivatives at infinity vanish by the two split multipliers on each side. At other cusps every product in §1 decays by the four split factors. This gives the finite-convolution and Green formulas, with the same kernel $`w_{n,U}`$ and with $`d`$ in place of the former character conductor.

Here are details of the change of character in the **prime-order** proof. We include these since both the density and the variance argument involve the original modulus. In the rest of this section the letter $`b`$ standing for a fixed dilate is distinct from the coefficient list $`b(j)`$.

1. The norm and incomplete Poincaré bounds (1)–(4) of [`marked-shifts.md`](marked-shifts.md) use only fixed $`L,n`$, holomorphy of the two theta factors and their disjoint split cusp supports. They apply at $`L=d N b_0`$. For the arithmetic density in (6) of that note replace the exceptional local factor by
```math
\Delta_{j,b}=
            \Pr_{\substack{u\in\mathbb Z_d^\times\\\chi(u)=-1}}
                  \{\chi((ju-n)d^{-v_d(ju-n)})=\chi(b)\}
                      \qquad(d\nmid b).
```
The other factors use the new $`\chi`$ and range over $`l\ne d`$. The probability is relative to the entire coset of nonsquare units. A unit with character $`+1`$ preserves this coset and one of character $`-1`$ takes it onto the square units. On the support of $`a(j)`$ the $`d`$-free part of $`j`$ has sign $`+1`$, and on the support of $`b(j)`$ sign $`\chi(N)=-1`$. Hence for each of the two shifted terms $`\Delta_{j,b}`$ depends only on $`v_d(j)`$, as required for the Euler product. The four split local zeros in the proof of [`marked-shifts.md`](marked-shifts.md) (8) are unchanged. The summatory estimate for $`r`$ follows from the ordinary divisor hyperbola and bounded partial sums of this fixed nonprincipal character, or from the three ideal lattices in §4. This proves the same two vanishing moments and $`O(\sqrt J)`$ summatory estimate.
2. In the low-divisor model of [`marked-dispersion.md`](marked-dispersion.md) and [`marked-variance.md`](marked-variance.md) (1), replace the original progression for $`z`$ by the disjoint union
```math
z\equiv n+b d^k u\bmod b d^{k+1},
                      \qquad u\in(\mathbb Z/d)^\times,\quad \chi(u)=1.
```
Indeed the $`d`$-free part of $`(z-n)/b`$ has zero divisor sum on nonsquare units. On square units the complementary divisor weights agree. Thus the multiplier 2 of the hyperbola formula is unchanged. A divisor divisible by $`d`$ has zero character. The inert-prime restriction is the union of the $`\chi=-1`$ classes. Siegel–Walfisz at logarithmic moduli now gives exactly the probability in step 1. The omitted high valuation mass is $`O_n(d^{-k})`$ for $`k>v_d(n)`$. The large-divisor density tail still follows from bounded character sums. These changes are at a fixed modulus.
3. In the large-divisor variance of [`marked-dispersion.md`](marked-dispersion.md) sort the long variable as $`a+b d^{k+1}t`$. The short variable $`j`$ requires $`c_j=(aj-n)/(bd^k)`$ integral with $`\chi(c_j)=1`$. This replaces the single permissible unit residue. The linear form is $`djt+c_j`$, and the determinant in (3) there becomes $`d n(j_2-j_1)/(bd^k\nu^2)`$ for the same common-divisor choice $`\nu`$. It is nonzero off the diagonal, with $`\nu\mid n`$, $`d\nmid\nu`$. The Poisson zero-frequency cancellation uses only periodicity and zero mean of $`\chi`$. For completion, $`d\mid A_1=dj_1/\nu`$ so $`\chi`$ can be expanded in a fixed number of additive characters modulo the completion modulus. The same argument applies to the long smooth variable of [`marked-three.md`](marked-three.md) §3. In the short-factor argument and the three smooth variables of that note, sorting the factor variables into residues modulo $`d`$ replaces sorting modulo three. The progression moduli there use $`b d^{k+1}`$ times the indicated remaining factors. The compatible residues are precisely the union of step 2, the complete sums away from the fixed modulus are unchanged, and any prime divisors of $`d`$ are in the fixed or logarithmic modulus part. In particular no new varying-modulus estimate is needed for a product of the residue restrictions.
4. In the two-slope theta computation of [`marked-variance.md`](marked-variance.md) use $`\Theta=V_b\theta`$, of weight one, level $`db`$, character $`\chi`$ and coefficient $`r(j/b)`$. The additive translates at denominator $`c`$ use level $`dbc^2`$, by the same conjugation. The cusp estimates and the Kloosterman completion depend only on the fixed forms and that level. In the single-slope progression calculation there replace the hexagonal lattice divided by six by the sum over the three norm-one ideal lattices divided by two from §4. Each is a fixed rank-two lattice of the same covolume, with integral norm form. Locally each is obtained by multiplying $`\mathcal O_l`$ by an element of norm one. Thus the fiber bound modulo a prime power is identical to that proof at the split and inert primes. At $`d`$ the uniformizer has norm $`d`$ and the norm image on units contains the scalar squares, of index two in the base units. For norm valuation $`t<a`$ the unit count modulo $`\mathfrak d^{2a-t}`$ is $`O(d^{2a-t}/d^{a-t})=O(d^a)`$, with $`\mathfrak d`$ the ramified prime. For zero norm modulo $`d^a`$ the required divisibility by $`\mathfrak d^a`$ gives the same bound. The lattice estimate and comparison at the two lengths therefore have the same powers of the parameters. This justifies the change also in the terms with a single theta factor.

In these steps all character residue partitions have bounded multiplicity with $`d=59`$ fixed. In particular the prime number theorem used in [`marked-shifts.md`](marked-shifts.md) §4 now sums the 29 nonsquare classes of the 58 unit classes. The prime density remains $`1/2`$. With the analytic inputs of the indicated notes, this proves their centered bound and prime interchange here. We obtain
```math
\mathfrak t(H)=-\mathfrak t(g)
                                       +\sum_h\lambda_h\mathfrak t(H_h)
                                                                        \tag{7}
```
in ordinary order. Only one copy of the positive convolution is subtracted since each complete single-derivative series contributes one before subtraction.

The proof of the 2-telescope in [`marked-telescope.md`](marked-telescope.md) §3 now applies exactly at $`v_2(N)=5`$, without any $`Q_{p,h}`$ terms. Explicitly, for odd $`k\ge5`$ and $`v_2(n)=0,2`$ the row 1 terms at $`4n`$ for $`2^k`$ and at $`n`$ for $`2^{k-2}`$ are zero. In row 2 use $`a(4j)=a(j)`$ and $`x(4j)-x(j)=-2\log2\,a(j/2)`$, where $`x`$ denotes the positive coefficients of $`X`$. The correction vanishes since the first index after division has the same even valuation as $`n`$. Kernel rescaling handles the negative terms. Thus $`H_{2^k}(4n)=H_{2^{k-2}}(n)`$. The two initial powers $`2,8`$ are annihilated by the fixed projector since the Rankin double zero kills every first derivative on the full $`f`$-oldspace. This uses the oldvector unfolding of [`marked-spectrum.md`](marked-spectrum.md) §3 with $`d`$ in place of 3. At $`d`$ the primitive twist Euler factor is trivial for $`f`$, and the same local Dirichlet polynomials are regular. The 2-power series therefore sums to zero by its constant weight and the vanishing of the upper boundary from [`marked-shifts.md`](marked-shifts.md) (5).

At $`d`$ we have $`a(dj)=a(j),\ x(dj)=x(j)-\log d\,a(j)`$, and similarly on the other factor. Consequently $`U_d H_{d^k}=H_{d^{k-1}}-\log d\,\Theta_{d^{k-1}}`$ by finite convolution and kernel rescaling. As the fixed projector kills $`H_1`$ and $`\Theta_1`$, the entire $`d`$-power contribution is $`B_d`$. These are the only exceptional towers in (7). This proves the analytic version of (3).

## 4. Counting all ideal classes by pairs of norm-one labels

Let $`\omega=(1+\sqrt{-59})/2`$, so the integral norm is $`x^2+xy+15y^2`$. The Minkowski bound $`2\sqrt{59}/\pi<5`$ shows that the only possible nontrivial classes are represented by the two primes over 3, since 2 is inert and the only norm-four ideal is principal. Write $`\mathfrak p=(3,\omega)`$. There is no element of norm 3, while $`3+\omega`$ has norm 27 and generates $`\mathfrak p^3`$. Thus the class group has order three, and the units are $`\{\pm1\}`$.

Fix a set $`\mathcal C`$ of three finite idèles of $`K`$ of norm **identically one** representing those classes. For example use 1 and the two reciprocal idèles which are $`(3,1/3)`$ or $`(1/3,3)`$ at the split prime 3 and one elsewhere. Identify the associated fractional ideal of a label $`t`$ with $`I_t=K\cap t\widehat{\mathcal O}`$. Write $`I_{uv}`$ also for products of labels. All these ideals have norm one. For a positive integer $`m`$,
```math
\sum_{t\in\mathcal C}\#\{x\in I_t:\mathrm N(x)=m\}=2r(m). \tag{8}
```
In fact the ideal $`(x)I_t^{-1}`$ is integral of norm $`m`$, and conversely the correct class allows precisely the two generators. The formula also holds with any chosen norm-one representatives of the three classes. It counts ideals with prescribed divisibility at finitely many split primes by imposing the corresponding local divisibility conditions relative to $`I_t`$. Thus imposing one chosen prime over each $`l\mid c`$, $`c`$ squarefree split, gives $`2r(m/c)`$.

For $`\eta,\tau\in\mathcal C`$ the map on classes
```math
(\eta,\tau)\longmapsto
                           (\eta/\tau,\eta\tau)                     \tag{9}
```
is bijective, since squaring is invertible on the group of order three. The product analogue of (8) therefore counts independent norm coordinates $`x\in I_{\eta/\tau},\ y\in I_{\eta\tau}`$ with factor four, summed over all nine pairs. This argument is valid for the actual representatives given by (9), since two fractional ideals of norm one in a fixed class differ by a scalar of norm one. The relative divisibility conditions are preserved by the same scalar. No factor $`1/3`$ occurs.

## 5. Weighted CM divisors and the archimedean constant

For $`h\in\mathcal I`$ set $`D=Nh`$ and use
```math
B_D=K+Kj,\qquad j^2=D,\qquad jx=\bar xj,\qquad
           \mathcal O_D=\mathcal O+\mathcal O j .
```
The algebra is indefinite division, ramified at 2 and at the inert prime $`l\mid h`$. At $`d`$ the parameter $`D`$ is a unit square because $`\chi(Nh)=1`$, so the local order is the split Eichler order of level $`d`$ as in [`marked-three-local.md`](marked-three-local.md) §1. More explicitly use the basis $`1,\sqrt{-d}`$ at $`d`$, with $`j`$ a unit times conjugation. The upper-right entry of this order is divisible by $`d`$, and the other entries are arbitrary. At the split primes of $`N`$ the order is likewise cyclic of the indicated exponent one.

Use the three levels of [`marked-norms.md`](marked-norms.md) §1. Write $`U_0=\widehat{\mathcal O}_D^\times`$, $`U`$ for its subgroup reducing diagonally at $`b_0`$, and $`U_c`$ for the subgroup reducing to the identity there. The diagonal and unmarked Shimura curves are $`X_D\to X_D^0`$, of degree $`d_0`$. Use the identity component $`C_D`$ at the principal level, with $`\pi:C_D\to X_D`$. The unit norm is onto at diagonal and unmarked levels. At $`d`$ use scalar squares and $`j`$ of norm $`-D`$, a nonsquare unit there. At the other primes use $`\mathcal O_{K,v}^\times`$. Thus the two coarser curves are connected and the idèles in $`\mathcal C`$ preserve the indicated principal component.

Write $`z_0`$ for the $`K^\times`$-fixed point in the upper half-plane and $`x_\eta=[z_0,\eta]`$ on $`X_D`$. Take $`b_1=h,\ b_2=D`$, $`I(b)=b\mathcal O+\mathcal O j`$. Use the finite coset set
```math
\mathscr S_i(n)=
          U^1\backslash\{\xi\in\widehat{I(b_i)}:
                                    \operatorname{nrd}\xi=b_i n\},
                 \qquad U^1=U\cap\ker(\operatorname{nrd}).         \tag{10}
```
The norm equality here is as finite idèles. At fixed norm the lattice condition is compact, with finite quotient by the open left unit subgroup. At each $`l'\mid b_0`$ use a choice of split orientation $`\mathfrak o`$ as in [`marked-norms.md`](marked-norms.md), identifying a quaternion $`A+Bj`$ with
```math
\begin{pmatrix}
                       A_\pi&D B_\pi\\
                       B_{\bar\pi}&A_{\bar\pi}
                  \end{pmatrix}\bmod l'.
```
Take the first column $`v=(v_1,v_2)^t`$. Let $`w^{12}=(1-l'\mathbf1_{v_1=0})(1-\mathbf1_{v_2=0})`$ and $`w^{21}`$ the swapped function. Use the product $`W_1^{\mathfrak o}`$ of the first weights at $`P`$ and the second at $`Q`$, reversing the choices for $`W_2^{\mathfrak o}`$. Denote simultaneous reversal of the split orientations by $`\mathfrak o^*`$.

Define
```math
\begin{aligned}
    \mathfrak D_{i,\tau}^{\mathfrak o}(n)
       &=\sum_{\xi\in\mathscr S_i(n)}
                    W_i^{\mathfrak o}(\xi)[z_0,\tau\xi^{-1}],\\
    Z_i(n)&=\sum_{\tau\in\mathcal C}
              \big(\mathfrak D_{i,\tau}^{\mathfrak o}(n)
                       +\mathfrak D_{i,\tau}^{\mathfrak o^*}(n)\big),\\
    E_0&=\sum_{\eta\in\mathcal C}[x_\eta]
                       -\frac3{d_0}\pi_0^*R ,                       \tag{11}
 \end{aligned}
```
where $`\pi_0:X_D\to X_D^0`$ and $`R`$ is a degree-one rational-coefficient divisor avoiding the finite supports under consideration. As in [`marked-exceptions.md`](marked-exceptions.md) one may choose $`R`$ over $`K`$ separately on each finite list. Each source pushes forward to zero at unmarked level by the zero-mean split column weights and strong approximation. Hence all pairings are independent of the auxiliary choice of $`R`$.

The two sums of classes in (11) descend over $`K`$ by CM reciprocity. Indeed left multiplication by a finite idèle of $`K`$ permutes the three $`\tau`$'s up to a rational $`K^\times`$ scalar and a unit $`u\in\widehat{\mathcal O}^\times`$. The scalar fixes $`z_0`$ and is removed in the rational quotient. Absorb $`u`$ by replacing $`\xi`$ by $`v\xi u^{-1}`$, with $`v\in U`$ of norm $`\mathrm N(u)`$. This is a bijection of (10) preserving weights and points in the required transformed sum. The same argument without $`\xi`$ treats the test. We use the usual absolute Néron-symbol conventions over $`K`$. In particular the three labels have been summed prior to taking the field-normalized height.

### The real chart and the counts

Use the principal version of (10) with $`U_c^1`$. At the chart $`[z,\eta]`$ of $`C_D`$, strong approximation at fixed norm identifies the principal orbits with
```math
\begin{aligned}
        &\alpha\in B_D^\times(\mathbb Q)
                        \cap\eta\widehat{I(b_i)}\,\tau^{-1},
                              \qquad \operatorname{nrd}\alpha=b_i n,\\
        &\hspace{5mm}\text{modulo left }
             \Gamma_{\eta,c}=B_D^1(\mathbb Q)\cap\eta U_c^1\eta^{-1}.
 \end{aligned}                                                       \tag{12}
```
In fact prescribe $`\alpha\in\eta U_c^1\xi\tau^{-1}`$, an open subset of the norm locus. A rational element of the given positive norm exists by the same indefinite norm argument as in [`marked-norms.md`](marked-norms.md) §2. Two choices in the coset differ by this left group, and $`[\alpha z_0,\eta]=[z_0,\tau\xi^{-1}]`$. The same holds with the diagonal group. In coordinates the two sets in (12) are
```math
\begin{array}{c|c|c|c}
  i & \alpha & \operatorname{nrd}\alpha & m\\ \hline
  1 & h x+yj & h n & N\,\mathrm N(y)\\
  2 & D y+xj & D n & \mathrm N(x)
 \end{array}
```
where the coordinate in the first summand lies in $`I_{\eta/\tau}`$ after removing $`b_i`$, and the coefficient of $`j`$ in $`I_{\eta\tau}`$, since $`\bar\tau=\tau^{-1}`$. The real distance from $`z_0`$ to $`\alpha z_0`$ satisfies $`\cosh\operatorname{dist}=1+2m/n`$. If a source with nonzero weight met the target, a translate would have zero $`j`$-coordinate and thus zero weight. So the weighted supports are disjoint for all $`n`$.

The principal divisor for one orientation is twice the pullback of the diagonal one by (12), with the factor two from the two central signs as in [`marked-norms.md`](marked-norms.md) (4). The kernel calculation of [`marked-green.md`](marked-green.md) §4 therefore works in each chart. For clarity, for $`R'=2U'/n`$ its radial difference $`K_{R'}(1+2m/n)`$ is $`w_{n,U'}(m)/2`$. Periodizing the kernel against the principal divisor uses every actual element in (12) before quotient by $`\Gamma_{\eta,c}`$. Summing over the pairs of labels, (8)–(9) give four times the unweighted product of the two ideal-count coefficients, with the indicated dilate conditions when the weights are expanded. The split multipliers $`h,D`$ are units at the specified split primes. The factor after the division by two in the kernel is thus **two**. Passing to the individual Green limit and summing gives $`2G^i_{h,n}`$ for each orientation on the principal component. Both orientations have the same total by (8)–(9). The deck average is zero and accounts for the subtraction in (11). Adding the two orientations and descending the factor-two pullback yields
```math
I_\infty(Z_i(n),E_0)=2G^i_{h,n}.                   \tag{13}
```
Here $`G^i_{h,n}`$ is the negative-mode Green limit in $`H_h^i(n)=d^i_{h,n}-G^i_{h,n}`$ with the new character. Only fixed compact-surface Green limits are used in this calculation.

Define the finite list $`L_{i,w}(n)`$ for inert $`w`$ and for $`w=d`$ as in [`marked-norms.md`](marked-norms.md) (2), allowing the two norm coordinates in the corresponding fractional ideals and summing over the nine label pairs. In row 1 the norm equation is $`h\mathrm N(x)+N w\mathrm N(y)=n`$ and the multiplicity is $`1+v_{\mathfrak w}(y)`$. In row 2 it is $`D\mathrm N(y)+w\mathrm N(x)=n`$ and the multiplicity is $`1+v_{\mathfrak w}(x)`$. Use nonzero coordinates and the same split weights. The labels are units at all these $`w`$. Formula (8) counts each pair of ideals with multiplicity four. The local length is the number of allowed prime-power divisors in the corresponding positive-mode convolution, just as in [`marked-green.md`](marked-green.md) §5. Thus with $`e_w=2`$ inert, $`e_d=1`$, and zero counts at split primes,
```math
d^i_{h,n}=-\tfrac14\sum_w e_w L_{i,w}(n)\log w .
```
In particular all these counts vanish when $`n<h`$. Combining with (13) and the absolute Néron pairing over $`K`$ gives
```math
\begin{aligned}
      4 H_h^i(n)-2H(Z_i(n),E_0)
           &=\sum_w\delta_{i,w}(n)\log w,\\
      \delta_{i,w}(n)&=\sum_{v\mid w} f_v I_v(Z_i(n),E_0)-e_w L_{i,w}(n).
 \end{aligned}                                                       \tag{14}
```
The finite symbols are intersections with vertical corrections, normalized by the uniformizer valuation of $`K_v`$. Here $`f_v`$ is the residue degree. Both the rationality of these symbols and finite support for each fixed index apply to the sums in (11). The coefficient $`4`$ in (14) replaces $`36`$ for the field with six units.

## 6. Vanishing at the good, split and ramified CM places

From now on $`h\in\mathcal I,\ h>B`$, and the indices are those in §1 unless otherwise specified. We explain how to perform the reduction comparisons with two different CM labels. They require the local geometry in §8.

For a marked source $`[z_0,\tau\xi^{-1}]`$ and a test $`x_\eta`$, the generic lattice isogeny from the source is to $`x_\tau`$. In the right-marking convention of [`marked-good.md`](marked-good.md) §1 their completed lattices are $`\widehat{\mathcal R}\xi\tau^{-1}`$ and $`\widehat{\mathcal R}\tau^{-1}`$, with $`\mathcal R`$ a containing maximal order. The lattice inclusion has the matrix $`\xi`$ on the chosen finite Tate coordinates. The CM object $`x_t`$ in turn has a quasi-isogeny to the identity CM object by the identity on the rational space with these different lattices. Its matrix is $`t^{-1}`$ and its reduced norm is one since $`t`$ is a norm-one idèle. Clear denominators in these quasi-isogenies before extending to integral models. When a degree is divisible by the residue characteristic, use the Néron property on the underlying abelian schemes after a field of good reduction, and extend the quasi-inverse with denominators cleared as well. The reductions are still quasi-isogenies. Their prime-to-characteristic marking data and reduced norms are preserved, the latter also testable on prime-to-characteristic Tate modules.

Consequently, if the source and test reductions coincide, an isomorphism from the reduced test to the reduced source gives, by these maps, a rational endomorphism $`\beta`$ of the reduced identity CM object, of norm $`b_i n`$. At the primes away from the residue characteristic its matrices belong to
```math
\eta U\xi\tau^{-1}                       \tag{15}
```
in the corresponding coordinates, with $`U_c`$ for principal marking. Indeed one first uses the inverse of the test quasi-isogeny, then the marking-preserving isomorphism, the lattice inclusion and the source-label quasi-isogeny. This gives exactly the factors in (15). The same calculation allows a marking to be partially forgotten at a split bad prime, using the coarser local group there. At a division-prime uniformization it gives the analogous condition away from the uniformizing prime by the diagonal rational action. In each definite comparison one uses the local identifications fixing $`K`$ and sending the anti-linear generator to a unit multiple at the unchanged orders. Section 8 specifies how the possible ideal-class difference in these identifications is handled.

At a good split prime a collision is impossible because the ordinary rational centralizer of the quaternion action on the reduction is $`K`$. Such a $`\beta`$ would have zero anti-linear coordinate and hence zero weight at the unchanged auxiliary markings. This includes a split prime dividing the tested index. A denominator at 3 in a label is harmless here, since (15) is used at the auxiliary markings and the argument needs only the rational centralizer at the characteristic. At a split prime of $`N`$ or $`b_0`$, use the intermediate cyclic and unmarked levels in [`marked-split.md`](marked-split.md). There is still a zero weight on a diagonal element at an unaffected split prime. The absolute residue characteristic is split, so the reductions are ordinary. At $`5,7,17`$ the first row preserves the marked type, and the second row with the local $`j`$-factor interchanges the two ordinary types by the cyclic involution. The labels are units there. The deck-weight sum on each ordinary component kills vertical terms on the intermediate curves. This proves the same split vanishing as in that note at all the indicated primes.

For a good inert prime $`w`$ there is no tested index divisible by $`w`$, and the labels are units there. The supersingular rational centralizer has parameter $`-D w`$, with maximal order at $`w`$. A common reduction and (15) give a definite norm equation
```math
h\mathrm N(x)+N w\mathrm N(y)=n,\qquad\text{or}
                       \qquad D\mathrm N(y)+w\mathrm N(x)=n
```
in the two relevant norm-one fractional ideals. Integrality in these ideals is enough, since every nonzero norm is a positive integer. The first equation forces $`x=0`$, the second $`y=0`$, and both force zero weight. The smooth good models give zero intersection after choosing the test subtraction away from the finitely many reductions.

At $`d`$ use the principal split marking and the two-component cyclic model of level $`d`$ as in [`marked-telescope.md`](marked-telescope.md) §5. Here $`K_d`$ is ramified, the base CM reduction is supersingular and the local definite order $`\mathcal O_d+\mathcal O_d J`$, $`J^2=-D`$, is maximal division because $`-D`$ is a nonsquare unit. A common node with an individual test gives (15) away from $`d`$. At $`d`$, integrality follows from the norm since $`d\nmid b_i`$. Thus the definite equation is
```math
b_i^2\mathrm N(x)+D\mathrm N(y)=b_i n .
```
It forces $`x=0`$ since $`n<h`$. This excludes every common test node even for $`d\mid n`$. On a regular resolution after any necessary extension, the source weights sum to zero at each fixed chain position over all nodes, because the split deck action preserves the two main components. Solving the Dirichlet equations on each chain with both endpoints zero gives zero on every test chain and satisfies the main component equations, exactly as in [`marked-telescope.md`](marked-telescope.md) §5. The subtraction can use ordinary points. Thus the full $`d`$-symbol is zero. This argument requires no ramified CM lifting-depth formula.

## 7. The two division primes and the height formula

At 2 the orders have exponents $`5,3,1`$ through the successive two-step drops. The rank comparison and graph lemma of [`marked-core.md`](marked-core.md) apply on the principal split component. The norm-one labels are units at 2. For odd $`m`$ in the tests, at the maximal order a common bottom vertex in the first row would give by (15) and the definite switch of [`marked-core.md`](marked-core.md) §4
```math
h\mathrm N(x)+(N/32)\mathrm N(y)=m .
```
This again forces $`x=0`$. In the second row the color is opposite. Consequently each source is separated from all three test points at the bottom. The local-unit argument for pushforward and two-step pullback in [`marked-core.md`](marked-core.md) is unchanged in (10), since it uses only the local factor at the prime of the level change and unit scalings at the auxiliary primes. The labels remain fixed. For an index $`2^{2a}m`$, $`2a<5`$, remove the local $`j`$-factor in row 2 first. The two norm valuations of an order element have opposite parity, and norm valuation $`2a`$ forces the element to be $`2^a`$ times a unit at exponent $`5-2a`$. This gives the full pullback in one step, including $`a=2`$. Thus the symbols at $`m,4m,16m`$ are proportional to $`1,4,16`$, also when $`m`$ is multiplied by $`d`$. The $`F_2`$ test kills their contribution to (14).

Write $`h=l^a`$ for the other division prime. Each tested $`n`$ is prime to $`l`$. At the maximal order of parameter $`Nl`$, both rows have odd height difference from every test, so the vertex colors differ. The same pushforward and core scaling of [`marked-core.md`](marked-core.md) §5 give
```math
I_{v,a}(Z_{a,i}(n),E_{0,a})=
                      l^{1-a} I_{v,1}(Z_{1,i}(n),E_{0,1})
                                         \qquad(l\nmid n).          \tag{16}
```
The subscripts here indicate the exponent of $`l`$ only. In particular the finite count at $`l`$ at the bottom is zero for *every* $`l\nmid n`$, by either finite equation since $`l\mid b_i`$.

Here is the projection removing the bottom symbol. It works even for $`l\le B`$. At the bottom the two colors exclude every horizontal intersection, for all indices prime to $`l`$. By the maximal-order uniformization in [`marked-division.md`](marked-division.md) §§1,3 the remaining vertical functional on the specialization of the source is on the two vertex sets of (6) there, with full $`\operatorname{GL}_2(\mathbb Z_l)`$ level on the definite side. The CM labels change the points in these sets. All specializations are still on original vertices. The test subtraction can be taken away from their finitely many reductions, as in that proof. The good Hecke relation on the weighted source sequence is
```math
T_r Z_i(n)= Z_i(rn)+r Z_i(n/r)
                                           \qquad(r\nmid d N b_0 l).
```
Indeed factor the finite cosets in (10) by the same intermediate local row lattices as in [`marked-norms.md`](marked-norms.md) §2. The height and norm conditions at the other primes are unchanged after unit adjustments. The description as an adelic Hecke action on $`[z_0,\tau\xi^{-1}]`$ keeps the left label $`\tau`$. Multiplicities are the full coset multiplicities, including coincident points.

In the finite rational Hecke algebra of the vertex spaces, the cusp space at $`Ll`$ and the bottom Jacobian, take a polynomial equal to one on the systems unramified at $`l`$ and zero on the ramified systems. The same interpolation as in [`marked-division.md`](marked-division.md) §4 works by multiplicity one, the division transfer at $`l`$ for the Jacobian and the separation of norm characters by size. Apply it to (14) on the bottom good Hecke orbit of any $`l\nmid n`$. It kills the Jacobian pairing, preserves $`\delta_{i,l}`$ and projects the analytic left side onto the $`l`$-old space. Now apply $`\mathfrak t`$. The $`l`$-old part has zero tested value by (3) of [`marked-spectrum.md`](marked-spectrum.md) with the present character. Indeed its undilated coefficient vector is a rational function of $`T_l`$ applied to $`X_0Y_0`$ times $`\log l`$, and that product has no $`f`$-component by the central vanishing. The dilated vector has no tested coefficients. All these operations use only finitely many rational combinations, so independence of the rational prime logarithms on the remaining right side gives $`\mathfrak t(\delta_{i,l})=0`$. This proves vanishing of the tested bottom symbol, hence by (16) of the full symbol at $`l`$.

All finite terms in (14) now vanish after testing. Summing the two rows gives (2) and completes (3). The convergence statement follows from (7) and the fixed-order higher-power bounds in §3. In particular the height terms need no separate logarithmic averaging in this choice of field.

## 8. Comparison of orders, inputs and limits

### The possible ideal-class change at a definite switch

For the definite algebra with generator $`J`$ in §6 or §7, write its parameter divided by the original one as $`-w`$ at a good inert switch, $`-1/w`$ at an inert bottom division switch or $`-1`$ at $`d`$. Each ratio is a local norm away from the switched place and infinity. Indeed at the ramified CM prime away from a switch there the unit is a square because $`w`$ is inert and $`-1`$ is a nonsquare modulo $`d`$. At all remaining nonsplit places away from the switch it is a unit. A comparison fixing $`K`$ carries $`J`$ to $`u_v j`$ with this ratio as norm.

At split primes, a specified comparison need not have both valuations of $`u_v`$ zero. They can be opposite integers. The integral condition on the second coordinate in (15) then places it in the previous fractional ideal times the inverse of the ideal recording these valuations. This extra ideal has norm one. At nonsplit places away from the switch the multipliers are units. At the switch itself the maximal definite orders in the good inert and ramified CM cases have the integral coordinate descriptions in §6. In the inert bottom division switch the standard vertex uses the integral matrix order with the same description for the normalized generator. The representatives of $`\mathcal C`$ are units at all these switches. Thus each resulting coefficient ideal still has norm one. For every nonzero element of any such ideal its norm is a positive integer. This is all the lower bounds in §§6–7 need. If a coordinate vanishes identically its split vanishing tests are unaffected. In particular we do not assume that an arbitrary ideal of norm one is principal. The finite counts in (14) are defined by the analytic ideal expansion before any switch. The only bottom switch in which (14) is used off the short range is at $`l`$, and at that prime the count vanishes by $`l\nmid n`$ independently of a change of class.

### Dependencies

* The analytic assertion uses modularity, the central double zero, period normalization and modular multiplier bound of [`marked-eisenstein.md`](marked-eisenstein.md), together with its weight-one integral for general negative fundamental discriminant. It uses the coefficient formulas, fixed-surface Green calculation and cusp support argument of [`marked-green.md`](marked-green.md), the analytic estimates in [`marked-shifts.md`](marked-shifts.md), [`marked-dispersion.md`](marked-dispersion.md), [`marked-variance.md`](marked-variance.md) and [`marked-three.md`](marked-three.md) with the changes in §3, and the trace and split Hecke arguments of [`marked-spectrum.md`](marked-spectrum.md) and [`marked-height-tail.md`](marked-height-tail.md). The analytic version of (3) can also use just the Fourier limits without any Shimura curve models. In particular the use of the three-variable complete sum retains the same Kloosterman sheaf and weight inputs as the earlier proof.
* For (2) assume the canonical-model, CM reciprocity and Hecke compatibilities of [`marked-norms.md`](marked-norms.md) for this $`K`$, including the labelled CM lifts, the regular-model and archimedean Néron symbols of [`marked-exceptions.md`](marked-exceptions.md), the good underlying quaternionic moduli, centralizer and Tate-marking inputs of [`marked-good.md`](marked-good.md), and the ordinary, cyclic and split deck inputs of [`marked-split.md`](marked-split.md). In §6 the input at $`d`$ is the principal two-component cyclic model, as in [`marked-three-local.md`](marked-three-local.md) §1 with residue characteristic $`59`$, together with the underlying proper good moduli after forgetting that level. The reduction and chain calculation of [`marked-telescope.md`](marked-telescope.md) §5 is used with the norm-one ideal labels as specified. No absolute lifting length at the ramified prime is needed.
* At the division primes use the maximal-order Čerednik–Drinfeld uniformization with CM and away-level compatibility, the vertex transfer, the monodromy-rank statement and compatible-skeleton theorem in [`marked-division.md`](marked-division.md) and [`marked-core.md`](marked-core.md). The CM compatibility needed for a label is the same one with its away idèle marking multiplied by the label, a unit at the uniformizing prime. At 2 this includes the toric comparison at odd exponents 1, 3, 5, and at $`l`$ through odd exponent $`a`$. These are conditional in the conventions of those notes. No independent verification of the simultaneous integral-model and local-global hypotheses from the original sources is asserted.

Equations (2)–(3) remove the fixed multiplicative-prime terms and the separate averaging operation. The remaining infinite combination consists of genuine global heights against the indicated trace of CM points, with signed rational Hecke tests and logarithms of varying inert primes. The finite part includes the lower $`H_h`$'s. The comparison still requires an evaluation of the right side as $`-1554432 R_E`$, where $`R_E`$ is the two-point regulator on the original elliptic curve. Neither the change of CM field nor the definite norm lower bounds prove this last equality.
