# Growing odd levels in the prime test for global torsors

**Research draft, 20 December 2026.** The two ranges of levels use different hypotheses. The wider range assumes the stated Riemann hypothesis for Dedekind zeta functions. The finite calculations address the group actions and the error bound. The note has no Lean verification or external review.

Use [`incidence-character-pencil-modular-completions.md`](incidence-character-pencil-modular-completions.md), called the completion note, for $`E:y^2=x(x-10)(x-17)`$, its odd-level Selmer group $`S_m`$, $`x_m=|\operatorname{Sha}(E/\mathbb Q)[m]|`$, and the primitive local character sum $`D_{m,p}(\alpha)`$ for $`\alpha\in S_m`$. In particular $`s_m=|S_m|=m^2 x_m`$. The integer $`g_{m,p}`$ counts the distinct localizations at $`p`$ of the global classes killed by $`m`$, trivial off $`p`$, with localization of exact order $`m`$ there.

For $`Y`$ large write $`\mathbb E_Y`$ for the arithmetic mean over rational primes $`Y<p\le2Y`$, excluding the bad primes and the primes dividing $`m`$. In the ranges below the exclusions are automatic. Write $`L=\log Y`$.

## 1. Bounds

**Unconditional.** For any fixed $`0<\epsilon<1/6`$, uniformly for odd $`3\le m\le L^{1/6-\epsilon}`$ and all $`\alpha\in S_m`$,
```math
\begin{aligned}
  \mathbb E_Y D_{m,p}(\alpha)&=\mathbf1_{\alpha=0}
                             +O_{E,\epsilon}(\exp(-c L^\eta)),\\
  m^2\mathbb E_Y g_{m,p}&=\frac1{x_m}
                             +O_{E,\epsilon}(\exp(-c L^\eta)),
                     \qquad \eta=\min(3\epsilon,1/3).              \tag{1}
 \end{aligned}
```
Here and below $`c>0`$ may decrease between estimates. The proof uses the classical effective Chebotarev theorem, only in its prime ideal theorem case. We give an explicit argument excluding the effect of exceptional real zeros in the required range.

**Under Dedekind ERH.** Assume the Riemann hypothesis for the Dedekind zeta functions of the point fields specified in §2, including the rational field. Then for odd $`3\le m<Y`$
```math
\begin{aligned}
  \mathbb E_Y D_{m,p}(\alpha)&=\mathbf1_{\alpha=0}
                  +O_E\big(m^2Y^{-1/2}\log^2(2mY)\big),\\
  m^2\mathbb E_Y g_{m,p}&=1/x_m
                  +O_E\big(m^4Y^{-1/2}\log^2(2mY)\big).            \tag{2}
 \end{aligned}
```
In particular the second error tends to zero for $`m\le Y^{1/8-\epsilon}`$. These are absolute errors, with no size hypothesis on $`x_m`$. The second estimate in each pair follows from the first by averaging over all of $`S_m`$ and multiplying by $`m^2`$, using (6) of the completion note.

## 2. Point fields

For $`d\mid m`$ let $`\alpha_d\in S_d`$ be the image under multiplication by $`m/d`$ on torsion. At a local Kummer point this is ordinary projection of point classes. For a cocycle $`a`$ representing $`\alpha_d`$, let $`T_d`$ be the finite set $`E[d]`$ with the affine Galois action $`z\mapsto F_\sigma z+a(\sigma)`$, $`F_\sigma`$ the linear action on $`E[d]`$. Use a singleton for $`d=1`$. Then
```math
D_{m,p}(\alpha)
                   =\sum_{d\mid m}\mu(m/d)\#T_d^{\mathrm{Frob}_p}.   \tag{3}
```
Indeed a fixed point exists if and only if $`\operatorname{loc}_p\alpha_d=0`$. When one exists the fixed set is a translate of the linear fixed group, of size
$`|E(\mathbb F_p)/dE(\mathbb F_p)|`$. Now apply (3) of the completion note. These are unramified actions for good $`p\nmid m`$, by étale division of the local Kummer representatives.

For each orbit on $`T_d`$ use the field $`K`$ fixed by the stabilizer of one point. The sum of their degrees $`n_K=[K:\mathbb Q]`$ over all orbits is $`d^2`$. At an unramified prime, degree-one primes of $`K`$ above $`p`$ count the fixed points in that orbit. Write $`\nu_d`$ for the number of orbits. By the orbit-counting lemma and (4) of the completion note,
```math
\sum_{d\mid m}\mu(m/d)\nu_d
                                         =\mathbf1_{\alpha=0}.      \tag{4}
```
This identity of finite group averages holds at every level separately, before taking a growing-level limit.

Let $`F_d`$ denote the Galois field of the full affine action on $`T_d`$. For $`d>1`$ its degree $`n_{F_d}\le d^6`$, since the linear group has order at most $`d^4`$ and the translation group at most $`d^2`$. All ramification lies above primes dividing $`dN_E`$, where $`N_E=19040`$. For the absolute discriminants $`\Delta`$ the different bound gives
```math
\frac{\log|\Delta_K|}{n_K}
       \le\frac{\log|\Delta_{F_d}|}{n_{F_d}}
       \le\log(dN_E)+\log n_{F_d}\ll_E\log(2d).                    \tag{5}
```
Indeed the different exponent is at most $`e_p-1+e_p v_p(e_p)`$, with $`e_p\mid n_{F_d}`$ by Galoisness, and the first inequality is the tower formula. These degree and discriminant bounds are for **one** $`\alpha_d`$ at a time. No compositum over all classes or all point fields for varying $`d`$ is required.

## 3. Why no point field has a dangerous exceptional zero

For $`d>1`$, every point field $`K`$ above satisfies the real zero bound
```math
\zeta_K(\beta)=0,\quad 0<\beta<1
              \quad\Longrightarrow\quad
             1-\beta\gg_E\frac{1}{d^6\log(2d)}.                   \tag{6}
```

### Determinants of stabilizers

Put $`V=E[d]`$, $`\Gamma=\operatorname{GL}_2(\mathbb Z/d)`$. The full linear image is $`\Gamma`$ by §1 of the completion note. Let $`W\subset V`$ be the kernel of the projection of the affine image onto $`\Gamma`$, viewed as a group of translations. It is $`\Gamma`$-stable. The translation parts of lifts of each $`F\in\Gamma`$ define a well-defined cocycle of $`\Gamma`$ in $`V/W`$. This is a coboundary by the central element $`-I`$ and oddness of $`d`$, as in that note. Changing the affine origin by a lift of the coboundary vector therefore puts the image into $`W\rtimes\Gamma`$. It equals this group since it has all the translations by $`W`$ and projects onto $`\Gamma`$.

The stabilizer of each point $`v`$ consequently has every determinant. Indeed it contains the zero-translation copies of all linear matrices fixing $`v`$. Over each $`\mathbb Z/\ell^a`$ in the product for $`\mathbb Z/d`$, a change of basis sends the vector to $`(\ell^j,0)`$ for some $`0\le j\le a`$, by factoring out its common valuation and completing a primitive vector to a basis, with zero treated separately. Diagonal matrices $`\operatorname{diag}(1,u)`$ then fix the vector for arbitrary units $`u`$. Combine the choices by the Chinese remainder theorem.

Every quadratic character of the affine image factors through determinant. It kills $`W`$ because $`d`$ is odd, and it kills the special linear group since the elementary unipotents have odd order and generate that group over each prime-power ring. Thus every nontrivial quadratic character is nontrivial on **each** point stabilizer. In particular no $`K`$ contains a quadratic subfield.

### A real zero close to one

We recall the classical Heilbronn character argument, also recorded in [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex) at the proposition labeled a:orders. Only this elementary argument with meromorphic Artin functions is used here.

Write $`F=F_d`$, $`G_F=\operatorname{Gal}(F/\mathbb Q)`$. At a real $`0<\beta<1`$ form the virtual character
```math
\Theta=\sum_{\chi\in\operatorname{Irr}(G_F)}
                         \operatorname{ord}_\beta L(s,\chi)\,\chi.
```
The orders exist by Brauer induction and Hecke theory. Its degree is $`\operatorname{ord}_\beta\zeta_F`$. Its restriction to a cyclic subgroup is a genuine character, possibly zero, since the linear multiplicities by Frobenius reciprocity and Artin formalism are orders of finite-order Hecke functions over the fixed field, holomorphic in the open strip. Hence $`|\Theta(g)|\le\Theta(1)`$ for all $`g`$. If the degree is zero the character is zero. If the degree is one, orthogonality and integral multiplicities force exactly one constituent, linear with coefficient one. It is real by conjugation at the real point and nontrivial since the Riemann zeta function does not vanish there. It is therefore a nontrivial quadratic character.

For a point stabilizer $`H`$, the order of $`\zeta_{F^H}`$ at $`\beta`$ is $`\langle\Theta,\operatorname{Ind}_H^{G_F}1\rangle`$. This is zero in both cases by the determinant argument. Thus any real zero of $`\zeta_K`$ in the strip forces a zero of $`\zeta_F`$ of multiplicity at least two.

For completeness, such a double zero cannot be arbitrarily close to one relative to the discriminant. The logarithmic derivative of the completed Dedekind zeta function for real $`1<\sigma\le2`$ gives
```math
\sum_\rho \Re\frac1{\sigma-\rho}
           \ \le\ \frac1{\sigma-1}
                     +\tfrac12\log|\Delta_F|+C n_F ,
```
with the nontrivial zeros counted with multiplicity. Indeed use the Hadamard product of the completion multiplied by $`s(s-1)`$, paired by the functional equation. The gamma derivatives and $`1/\sigma`$ cost $`O(n_F)`$ and $`\zeta'_F/\zeta_F(\sigma)\le0`$. Put $`U=1+\tfrac12\log|\Delta_F|+C n_F`$, increasing $`C`$ if necessary, and take $`\sigma=1+1/(4U)`$. A real double zero with $`1-\beta\le1/(16U)`$ would contribute at least $`32U/5`$ to the left, while the right is at most $`5U`$. All other terms on the left are nonnegative. This contradiction and (5) prove (6). This proof uses no signed exceptional-zero term in a class-counting formula.

## 4. Applying the prime ideal estimates

For a number field $`K`$, let $`\pi_K(x)`$ count prime ideals of norm at most $`x`$.

### Unconditional estimate

We use the classical effective Chebotarev theorem of Lagarias and Odlyzko, Theorem 1.3, in the special case of the identity extension $`K/K`$. In a sufficient range
```math
\log x\ge C n_K(\log(3|\Delta_K|)+n_K)^2
```
the prime ideal estimate used is
```math
|\pi_K(x)-\operatorname{Li}(x)|
          \ \le\ \operatorname{Li}(x^{\beta_K})+
                    Cx\exp(-c\sqrt{\log x/n_K}),
```
with the first term omitted unless there is an exceptional real zero $`\beta_K`$ of $`\zeta_K`$ close to one. For $`K=\mathbb Q`$ use the ordinary prime number theorem with its classical zero-free-region error.

The range for $`x=Y,2Y`$ holds uniformly since the right side of the range condition is $`O_E(d^6\log^2(2d))`$, by (5) and $`n_K\le d^2`$. By (6) the possible exceptional term costs
```math
O_E\left(Y\exp\left(-\frac{c L}{d^6\log(2d)}\right)\right).
```
The other error is $`O(Y\exp(-c\sqrt L/d))`$. For $`d\le m\le L^{1/6-\epsilon}`$ the two positive exponents in these savings are respectively $`\gg_{E,\epsilon} L^{6\epsilon}/\log(2L)`$ and $`\gg L^{1/3+\epsilon}`$. The prime ideals of residue degree at least two removed from this count cost $`O(n_K\sqrt Y)`$, since they lie over primes at most $`\sqrt{2Y}`$. No ramified primes occur in the interval for $`Y`$ large.

Sum over all orbits and all $`d\mid m`$ in (3). The number of terms is at most $`\sum_{d\mid m}d^2\le\zeta(2)m^2`$. Divide by the number of rational primes in the interval, using the same prime number theorem for the denominator. The main term is (4), and the factors polynomial in $`L`$, including $`m^2`$ for the second estimate, are absorbed with $`\eta=\min(3\epsilon,1/3)`$. This proves (1).

### Conditional estimate

For each point field use only the classical prime ideal theorem under Dedekind ERH in the form
```math
\psi_K(x)=x+
        O\left(\sqrt x\log(2x)
                \big(\log|\Delta_K|+n_K\log(2x)\big)\right).
```
Here prime ideal powers of norm at most $`x`$ are weighted by the logarithm of the norm of the underlying prime ideal. The use of this estimate on affine division sets also occurs in [`torsor-duality.md`](torsor-duality.md) §7. The contribution of prime powers or residue degrees at least two is $`O(n_K\sqrt x\log(2x))`$, by summing over rational primes at most $`\sqrt x`$. Partial summation on $`[Y,2Y]`$, using (5), gives the degree-one prime count with error $`O_E(n_K\sqrt Y\log(2mY))`$. Apply the same estimate for the rational denominator. The total degree for each $`d`$ is $`d^2`$, so division by the number of rational primes and summation over $`d\mid m`$ give the first estimate of (2), as claimed. No Artin holomorphy assumption or ERH for the compositum of the affine fields is required.

## 5. A common finite test for every pair of arrays

For an odd $`m>1`$ put
```math
Q(m)=\max_{\ell^a\Vert m}\ell^a .
```
For all sufficiently large $`Y`$, the localization map
```math
S_m\longrightarrow
               \prod_{Y<p\le2Y} E(\mathbb Q_p)/mE(\mathbb Q_p)      \tag{7}
```
is injective in either of the following ranges.

* Unconditionally $`Q(m)\le L^{1/6-\epsilon}`$, for $`0<\epsilon<1/6`$.
* Under the point-field ERH input of (2) for the prime-power factors, $`Q(m)\le Y^{1/4-\epsilon}`$, for $`0<\epsilon<1/4`$.

Indeed at a single level $`q=\ell^a`$ in the respective range, the first estimate of (1) or (2) gives $`\mathbb E_Y D_{q,p}(0)=1+o(1)`$, whereas every nonzero class has mean $`o(1)`$, uniformly. Its localizations therefore cannot all be zero. For $`m`$ composite apply this to each image under multiplication by $`m/q`$ on torsion. These maps give the primary decomposition of $`E[m]`$ up to automorphisms of the components, hence detect the zero cohomology class. This argument needs only the prime-power bounds and no effective theorem for the full joint extension at level $`m`$.

In particular, use the arrays $`D,D'`$ of [`incidence-character-pencil-modular-divisors.md`](incidence-character-pencil-modular-divisors.md) and any displacement $`P\in G`$. In the ranges of (7), a global completion with this displacement exists if and only if
```math
R_p(D')-R_p(D)-P=0
                    \quad\text{in }E(\mathbb F_p)/mE(\mathbb F_p)
                    \quad\text{for every }Y<p\le2Y.                 \tag{8}
```
Here $`R_p`$ is the sum of the local coordinates defined in §4 of the completion note. That section identifies these differences with localizations of a single class in $`S_m`$, so (7) applies. The threshold in $`Y`$ is independent of both arrays, their field discriminants, their height cutoff and $`P`$. The original everywhere local solubility conditions on the two arrays remain part of the hypotheses. This test concerns their prescribed-displacement completion, which has finite structural group $`E[m]`$.

## 6. A product of prime-power means

Write $`[u]_0^1=\max(0,\min(1,u))`$, and take
```math
W_{m,Y}=\prod_{q=\ell^a\Vert m}
                                  [q^2\mathbb E_Y g_{q,p}]_0^1.
```
The truncation retains the range of the target $`1/x_q`$. Since $`x_m=\prod_{q=\ell^a\Vert m}x_q`$, the absolute error from $`1/x_m`$ is bounded by the sum of the individual errors. Consequently
```math
W_{m,Y}=\frac1{x_m}+
  \begin{cases}
     O_{E,\epsilon}(\exp(-c L^\eta)),
                     & Q(m)\le L^{1/6-\epsilon},\\
     O_E(Q(m)^5 Y^{-1/2}\log^2(2Y)),
                     & Q(m)<Y\ \text{under point-field ERH}.
  \end{cases}                                                       \tag{9}
```
Use (1) for the first line, absorbing at most $`Q(m)`$ factors into a decrease of $`c`$. For the second sum (2) and use $`\sum_{q\le Q(m)}q^4=O(Q(m)^5)`$. The second error tends to zero for $`Q(m)\le Y^{1/10-\epsilon}`$. No independence of the different prime-power observations at the same prime $`p`$ is invoked. This is a product of separate means.

For a concrete unconditional sequence take
```math
Y=2^n,\qquad u_n=\lfloor(\log Y)^{1/8}\rfloor,\qquad
       m_n=\operatorname{lcm}\{j\le u_n:\ j\text{ odd}\}.
```
Then $`Q(m_n)\le L^{1/8}`$, and $`m_n`$ exhausts all odd levels by divisibility. The prime number theorem gives $`\log m_n\sim u_n`$, so $`\log m_n=o(n)`$ and $`m_n/n\to\infty`$. In particular these levels meet the scale requirements in the divisor note as well as the exact local test (8). Put $`A_n`$ equal to the finite rational point and local-order statistic in §5 of the completion note. With $`\epsilon=1/24`$ in (9), hence $`\eta=1/8`$, we obtain
```math
A_n W_{m_n,2^n}
              =\frac{\pi^3}{2\sqrt{17}}
                        \frac{\mathcal B_E}{x_{m_n}}
                           +O_E(\exp(-c n^{1/8})).                 \tag{10}
```
Here $`\mathcal B_E=C_Ed_E^2/(\Omega_E c_E R_E)`$, with $`C_E=L''(E,1)/2,\ d_E=4,\ c_E=16`$, and $`c_E`$ denotes the product of the finite Tamagawa numbers. Indeed the completion note gives the same main term without $`1/x_{m_n}`$ for $`A_n`$, with exponential error. Equation (10) uses only finitely many auxiliary primes at each scale. If $`g_{q,p}`$ is computed instead from the positive array sums (8) in that note, their height limit must still be taken for each such $`q,p`$. No rate for that height limit follows here.

Since $`\mathcal X`$ has zero two-primary part on this curve by the descent in [`cassels-full-two.md`](cassels-full-two.md) §5, the limit in (10) is the same as (1) in the divisor note. The estimate makes the prime averaging simultaneous with the rational scale. It does not evaluate the limit independently of $`C_E,R_E`$ and the torsor multiplicity. In particular replacing $`g_{q,p}`$ by the number of primitive characters annihilating just the rational image removes the factor $`1/x_{m_n}`$, by (10) of the completion note and the same averaging proof applied to the Kummer subgroup of $`S_q`$.

## 7. Checks

The [companion program](../checks/incidence-character-pencil-modular-uniform-check.py) enumerates the linear stabilizers of all vectors at $`m=3,5,9,15`$ and checks that every determinant occurs. It compares the fixed-point expansion (3) against exact character sums by cyclotomic polynomial reduction, with six linear actions and every affine offset at each level. It also tests the elementary error bound for the truncated product on rational data. These checks do not test the analytic prime ideal estimates.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
