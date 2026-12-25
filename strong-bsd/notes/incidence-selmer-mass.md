# Finite Selmer characters in the three angular residues

Use the original family $`\mathcal H[f]`$ from [`incidence-tube.md`](incidence-tube.md) and $`T_f,N_f,R_f`$ from [`affine-residues.md`](affine-residues.md), with $`R_f`$ at the symmetric exponents $`a=b=u/2`$. We insert finite angular characters **before** taking any continuations. The twists give a relative torsor mass with a uniform formula on both sides of the scale $`k^2u=1`$. They leave one absolute comparison open.

Fix $`E/\mathbb Q`$ with a rational $`D\ne O`$. Take the first pencil $`x`$ of $`2[O]`$ and the second pencil $`y`$ of $`[O]+[D]`$. Their product embeds $`E`$ as a smooth $`(2,2)`$ curve by §1 of [`incidence-tower.md`](incidence-tower.md). We can take $`x(O)=\infty`$. Write
```math
G_k=\operatorname{Sel}_k(E/\mathbb Q),\quad
 A_k=\kappa_k E(\mathbb Q)\subseteq G_k,\quad
 b_k=|\operatorname{Sha}(E/\mathbb Q)[k]|,\qquad k\ge2
```
for the finite descent data, with rational Kummer map $`\kappa_k`$. Write $`h=2\widehat h`$, let $`M`$ be the free Mordell–Weil lattice with squared norm $`h`$, and put $`r=\dim M_{\mathbb R}`$, $`R_E=\det M`$ in the Gram determinant convention, $`d=|E(\mathbb Q)_{\rm tors}|`$. Write $`M^*`$ for the dual lattice. For $`\chi\in\widehat G_k`$ put
```math
\theta_\chi(a,b)=\sum_{P\in E(\mathbb Q)}
     \chi(\kappa_k P)L_1(P)^{-2a}L_2(P)^{-2b},
```
using primitive Euclidean lengths. The trivial character has subscript $`1`$.

## 1. Simultaneous masks

Enlarge the exceptional set $`S`$ separately at each level. There is a finite union of angular cells $`U_k`$ and a labeling $`j_k:U_k\to G_k`$ such that
```math
f_\chi=\mathbf 1_{U_k}\chi(j_k),\qquad
 \begin{split}
 P_1P_2 f_\chi &=\mu_k\,\mathbf1_{\chi=1},\\
 (P_2 f_\chi)(x(P))&=\rho_k
   \frac{\chi(\kappa_k P)+\chi(-\kappa_k P)}2,\\
 f_\chi(x(P),y(P))&=\chi(\kappa_k P)
 \end{split}                                                        \tag{1}
```
for all $`P\in E(\mathbb Q)`$. Here $`P_i`$ denotes angular probability averaging. The constants are positive and explicit, with $`\mu_k=|G_k|\rho_k`$ for one choice. The same support and labeling work for all characters at the given level. At each place used for the labels the pair reduces to an incidence point whose Kummer class modulo $`k`$ is the localization of its assigned label. At the auxiliary prime below the pair need only satisfy incidence modulo that prime, even though finer angular cells are used.

The construction uses the finite Selmer groups and local data. It needs no list of $`A_k`$, no assumption of injective localization of $`G_k`$, and no lifts of all its elements to higher Selmer groups. This last detail matters because a class in $`\operatorname{Sha}[k]`$ need not be divisible by a given integer in $`\operatorname{Sha}`$.

**Witness primes.** Use §§8 and 10 of [`kummer-reflections.md`](kummer-reflections.md) and §1 of [`finite-kummer.md`](finite-kummer.md). We recall the input and argument to specify the sign convention. Let $`L_0`$ be supported on the primes dividing $`k`$, divisible by every one, and sufficiently deep that the scalars $`1+L_0`$ and $`1+kL_0`$ occur in the joint torsion image at those primes. This uses the scalar homothety theorem as there. Set
```math
n=k^2L_0,\qquad L=kL_0,\qquad \gamma:G_n\to G_k
```
with $`\gamma`$ induced by $`[L]`$. Choose a finite Galois extension defining $`E[n]`$ and representatives of all cocycles for $`G_n,G_k`$. By Chebotarev choose good odd primes $`\Sigma`$ outside the initial exceptional set, prime to $`n`$, unramified in the extension and meeting every conjugacy class. Include these primes in $`S`$. At a prime $`p`$ so chosen write $`c_p(\eta)`$ for the localized class in $`E(\mathbb F_p)/nE(\mathbb F_p)`$ for $`\eta\in G_n`$. Good reduction identifies this group with the corresponding local quotient. Write $`c_{p,k}`$ for level $`k`$.

For $`\eta,\eta'\in G_n`$, equality $`c_p(\eta)=c_p(\eta')`$ at all witnesses implies $`\gamma\eta=\gamma\eta'`$. Equality up to a sign varying with $`p`$ implies $`\gamma\eta=\pm\gamma\eta'`$. For the first assertion the difference cocycle $`v`$ satisfies $`v(g)\in(g-1)E[n]`$ at each Galois element $`g`$, by the cyclic Frobenius test. It descends to the torsion image since it vanishes on the action kernel. At the central scalar $`1+L`$, subtract a coboundary to make $`v`$ vanish there. Commutation gives $`Lv=0`$.

For the second assertion take the two cocycles for the difference and the sum. At every element at least one passes the cyclic test. On the action kernel they are homomorphisms, so one of them vanishes there since two proper subgroups cannot cover a group. If its projection is nonzero it must fail the cyclic test at both central scalars, by the preceding commutation argument. The other cocycle therefore passes at every lift of both. Comparing its values at the lifts of $`1+L`$ shows that on the action kernel it takes values in $`LE[n]`$. Multiplication by $`k`$ makes it descend to the torsion image on $`E[n]`$, now with values in $`E[kL_0]`$. It passes the test at $`1+L_0`$ there. Subtracting a coboundary and commuting gives zero after a further multiplication by $`L_0`$, as required.

**Balancing each first direction.** Choose a large odd auxiliary prime $`q\notin S`$ of good reduction, prime to $`n`$ and split completely in the chosen extension. Add $`q`$ to $`S`$. In particular every element of $`G_n,G_k`$ has zero local Kummer class at $`q`$. Work with pairs of angular directions modulo $`p`$ at the witnesses and modulo $`q^3`$ at the auxiliary prime. Each direction has
```math
W=C(q+1)q^2,\qquad C=\prod_{p\in\Sigma}(p+1)
```
equally likely values by the projective probability convention. Call a first direction a row, a second direction a column. The test is constant in all other angular variables.

In any row, consider the column classes taken modulo $`p`$ for each witness and only modulo $`q`$ at the auxiliary prime. Retain for now those classes for which the pairs of directions give
```math
\begin{array}{ll}
 (x(Q_p),y(Q_p)),\quad Q_p\in E(\mathbb F_p),&
   [Q_p]_n=c_p(\eta)\quad(p\in\Sigma)
     \quad\text{for one common }\eta\in G_n,\\
 (x(Q_q),y(Q_q)),\quad Q_q\in E(\mathbb F_q),&
   [Q_q]_n=0 .
 \end{array}                                                        \tag{2}
```
The embedding and the first witness assertion give each retained class a well-defined label $`\gamma\eta`$. In one row the possible labels are a singleton fixed by negation or a pair $`\{\xi,-\xi\}`$. Indeed the fibers of $`x`$ are opposite points, so the second witness assertion applies. Simultaneously negating the points and $`\eta`$ realizes the other sign. A row with at least one retained class is called active. Every rational incidence pair has a retained class, with its true Kummer label, by taking $`\eta=\kappa_n P`$.

For each retained class keep every lift of its column modulo $`q^3`$ satisfying incidence modulo $`q^3`$ with the given row. There are at most $`2q`$ such lifts. The second variable gives a nonzero binary quadratic modulo $`q`$, since the first projection is finite. Simple roots lift uniquely. At a double root choose an affine chart with unit leading coefficient and complete the square. A square congruence modulo $`q^3`$ above the zero root has at most $`2q`$ solutions, by factoring $`q^2`$ after the substitution $`z=qz'`$. The number of retained classes per row is at most $`2^{|\Sigma|+1}`$. Put
```math
B=2^{|\Sigma|+3}q,\qquad \rho_k=B/W .
```
Thus the mandatory lifts together number at most $`B/2`$. For $`q`$ large, each retained class has $`q^2\ge B`$ available lifts without the deeper incidence condition. Fill from the retained classes to exactly $`B`$ columns in each active row, half per label when there are two, keeping all mandatory lifts. This yields the last two lines of (1) on every rational incidence pair, including branch points.

**Balancing the total counts.** There are at most $`BW`$ chosen cells per label so far. Bring each label $`\xi\in G_k`$ up to exactly $`BW`$ cells as follows. Choose points at the witnesses with $`[Q_p]_k=c_{p,k}(\xi)`$. At $`q`$ choose a fixed nonzero class
```math
\delta\in\ker\left(E(\mathbb F_q)/nE(\mathbb F_q)
                    \to E(\mathbb F_q)/kE(\mathbb F_q)\right).
```
It exists because $`E[n]`$ splits there, so the two quotient orders are $`n^2,k^2`$. Take all local point tuples using the chosen witness points and $`[Q_q]_n=\delta`$, and allow both angular coordinates at $`q`$ to lift freely from $`q`$ to $`q^3`$. Every such row is inactive, since its first coordinate at $`q`$ has only $`Q_q,-Q_q`$ as possible preimages, neither with zero class modulo $`n`$. In particular no rational incidence pair has this first direction. The label $`\xi`$ is permissible modulo $`k`$ at every chosen prime.

For each label this gives
```math
\frac{|E(\mathbb F_q)|}{n^2}q^4
```
available cells by the embedding. This exceeds $`|G_k|BW`$ for sufficiently large split $`q`$ by Hasse's bound, since $`k,\Sigma`$ were fixed first. Even if the pools for different labels overlap, successive filling is therefore possible. The final density is $`\mu_k=|G_k|B/W`$, and character orthogonality proves the first line of (1). This completes the construction.

There is a choice in this last step. For any fixed integer $`a\ge1`$ take the same $`q`$ large enough for $`a|G_k|BW`$ cells per pool. One may then use $`j BW`$ cells per label for any $`1\le j\le a`$, without changing $`\rho_k`$ or the last two lines of (1). Thus even masks obeying local Kummer compatibility, positivity at the trivial character and pointwise character multiplication on their support allow variation of the unnormalized ambient mass.

## 2. The character sum

Write $`N,T,R`$ for the three residues with constant test, at the same exceptional set as the masks. Subscripts $`N_\chi,T_\chi,R_\chi`$ will refer instead to $`f_\chi`$, so that $`N_1,T_1,R_1`$ use the indicator $`f_1`$. Equations (15), (18) of the tube note and (2) of the affine residues note give
```math
\frac{T_\chi}{T}=\mu_k\,\mathbf1_{\chi=1},\qquad
 \frac{N_\chi}{N}=\rho_k\frac{\theta_\chi(u,0)}{\theta_1(u,0)},\qquad
 \frac{R_\chi}{R}=\frac{\theta_\chi(u/2,u/2)}{\theta_1(u/2,u/2)}.     \tag{3}
```
For the middle identity change $`P`$ to $`-P`$ in half of the sum, using $`L_1(-P)=L_1(P)`$. Start where the residue identities hold, then take separate meromorphic continuation. At exceptional values of the scalar factors use cancellation in the quotients.

Set
```math
\begin{split}
 F_u(P)&=L_1(P)^{-2u},\qquad
 H_u(P)=L_1(P)^{-u}L_2(P)^{-u},\\
 \mathcal M_k(u)&=\frac{\sum_{\chi\in\widehat G_k} N_\chi R_{\bar\chi}}
                             {N_1 R_1}.
 \end{split}
```
No complex conjugation of the parameter is used. For real $`u>0`$ equation (3) gives
```math
\boxed{\displaystyle
 \mathcal M_k(u)=|G_k|\,
 \frac{\sum_{P-Q\in kE(\mathbb Q)} F_u(P)H_u(Q)}
      {\sum_P F_u(P)\sum_Q H_u(Q)} .}                              \tag{4}
```
All point sums are over $`E(\mathbb Q)`$. This is character orthogonality and the injection of $`E(\mathbb Q)/kE(\mathbb Q)`$ into $`G_k`$. In particular (4) is positive, and independent of every choice made to extend the labels. The torsor count will come from the difference between the character group size and the size of the rational image.

## 3. A uniform transition

For some $`c>0`$ depending on the fixed height lattice, as $`u\downarrow0`$ and uniformly in all $`k\ge2`$,
```math
\boxed{\displaystyle
 \mathcal M_k(u)=
    b_k \sum_{\nu\in M^*}\exp\!\left(-\frac{\pi^2\|\nu\|^2}{k^2u}\right)
               \bigl(1+O_E(u)\bigr).}                             \tag{5}
```
The error is relative to the full main term. Constants in the height comparisons may also depend on the fixed pencils. There is no bound on the size of the chosen test spaces implicit in this statement. Their contribution canceled exactly in (4).

For the proof let $`d_k=|E(\mathbb Q)_{\rm tors}/kE(\mathbb Q)_{\rm tors}|`$. First use $`e^{-2u h}`$ for both weights in (4). The unrestricted denominator is
```math
d^2\frac{(\pi/(2u))^r}{R_E}
                       (1+O_E(e^{-c/u}))
```
by Poisson summation. The constrained numerator before multiplication by $`|G_k|`$ is
```math
\begin{split}
 W_k(u)&=\frac{d^2}{d_k}\sum_{v\in kM}e^{-u\|v\|^2}
                  \sum_{m\in M}e^{-4u\|m-v/2\|^2}\\
  &=\frac{d^2}{d_k}\frac{(\pi/(4u))^{r/2}}{\sqrt{R_E}}
            \sum_{v\in kM}e^{-u\|v\|^2}
                          (1+O_E(e^{-c/u})).                      \tag{6}
 \end{split}
```
Indeed the torsion difference must belong to the image of multiplication by $`k`$ on the torsion group. Complete the square on the free part and use Poisson summation for the translate. The omitted dual characters have absolute value bounded by the same Gaussian tail for every translate.

To justify the weight replacement, the degree-two height formulas give
```math
\log L_1(P)=h(P)+O_E(1),\qquad
 \log L_2(P)=h(P)-\langle P,D\rangle+O_E(1).
```
For the second formula translate the degree-two class by a half of $`D`$ over a finite extension, use the bounded difference of the standard degree-two height and $`2\widehat h`$, and expand the quadratic form. Euclidean and maximum norms differ by a bounded logarithm. Both the unrestricted and constrained pair sets are invariant under simultaneous negation. After averaging the two signs, the exact summand is bounded above and below by
```math
e^{-2u(h(P)+h(Q))}\cosh(u\langle Q,D\rangle)e^{\pm C_E' u}.
```
For $`u`$ sufficiently small, Cauchy–Schwarz and $`\cosh z-1\le z^2 e^{|z|}`$ for real $`z`$ bound the excess over the Gaussian, in absolute value, by
```math
O_E(u)e^{-u(h(P)+h(Q))}.
```
Here one absorbs $`u h(Q)\exp(u\sqrt{h(D)h(Q)})`$ into a constant times $`e^{u h(Q)}`$. The Gaussian mass at $`u/2`$ is $`O_E(1)`$ times that at $`u`$ for either pair set, uniformly in $`k`$. For (6) this follows from
```math
\sum_{v\in kM} e^{-u\|v\|^2/2}\le
                     2^{r/2}\sum_{v\in kM}e^{-u\|v\|^2}
```
by Poisson summation on $`kM`$. This proves the claimed relative $`O_E(u)`$ error. Finally $`|G_k|=b_k d_k k^r`$ by Kummer exactness. Inserting (6) into (4) and applying Poisson summation once more gives (5). In rank zero the two lattice sums are both one.

For $`k^2u\le1`$ and $`k^2u\ge1`$, respectively, the two forms are
```math
\begin{split}
 \mathcal M_k(u)&=b_k
       \left(1+O_E(u+e^{-c/(k^2u)})\right),\\
 \frac{\mathcal M_k(u)}{|G_k|}&=
       \frac{\sqrt{R_E}}{d_k}\left(\frac{u}{\pi}\right)^{r/2}
       \left(1+O_E(u+e^{-c k^2u})\right).
 \end{split}                                                       \tag{7}
```
The second follows directly from (6). At fixed $`u>0`$ there is also an exact diagonal limit
```math
\lim_{m\to\infty}\frac{\mathcal M_{m!}(u)}{|G_{m!}|}
     =\frac{\theta_1(3u/2,u/2)}
            {\theta_1(u,0)\theta_1(u/2,u/2)}.                     \tag{8}
```
Indeed $`\bigcap_m m! E(\mathbb Q)=0`$ for the finitely generated group, and absolute convergence permits the decreasing limit in (4).

## 4. A test without a rank or zero-location assumption

Put $`V=\Omega_E\prod_p c_p(E)`$ with the minimal differential convention. Write $`e,\kappa`$ as in the affine residues note and set
```math
\begin{split}
 J_{\rm all}(u)&=\prod_{m\ge1}
              \frac{L(E,1+2mu)}{L(E,1+(2m-1)u)},\\
 \ell_S(u)&=\prod_{p\in S}\left(
    \prod_{m\ge1}\frac{L_p(E,1+2mu)}{L_p(E,1+(2m-1)u)}\right)^2 .
 \end{split}
```
The completed quotient of the three masked residues is
```math
\mathcal Q(u)=
 \ell_S(u)\frac{\kappa^3}{2e^3}
       \frac{\rho_k}{\mu_k^2}\frac{T_1(u)^2}{N_1(u)R_1(u)}
       =\frac{J_{\rm all}(u)^2}{\theta_1(u,0)\theta_1(u/2,u/2)} .    \tag{9}
```
This follows from (3) and (5) of the affine residues note. In particular the omitted-prime correction must be taken at the actual parameter $`u`$. The entire right side is independent of $`S`$ and $`k`$.

Let $`r_a=\operatorname{ord}_{s=1}L(E,s)`$ and $`C_E=L^{(r_a)}(E,1)/r_a!`$. Choose a fixed ray $`u=e^{i\alpha}t`$, $`t>0`$, $`|\alpha|<\pi/2`$, on which $`L(E,1+u)`$ has no zeros. Such rays exist arbitrarily close to the positive real axis by discreteness of zeros. In any smaller closed sector $`|\alpha|\le\alpha_0<\pi/2`$ there are only finitely many forbidden angles by absolute Euler convergence for $`\Re u>1/2`$. If the positive axis itself is zero-free away from the center one can take $`\alpha=0`$.

On this ray,
```math
J_{\rm all}(u)^2=
       C_E^{-1}\left(\frac{\pi}{2u}\right)^{r_a}(1+O_{E,\alpha}(t)).
                                                                    \tag{10}
```
Indeed divide $`L(E,1+e^{i\alpha}v)`$ by $`\phi(v)^{r_a}`$, where $`\phi(v)=v/(1+v)`$ for $`v>0`$. The quotient extends smoothly and without zeros to $`v=0`$, with value $`C_E e^{i\alpha r_a}`$. Its continuous logarithm $`g`$ tending to zero at infinity has integrable first and second derivatives by the Taylor expansion at zero and exponential convergence of the Dirichlet series and its derivatives at infinity. Thus
```math
\sum_{m\ge1}\bigl(g(2mt)-g((2m-1)t)\bigr)
                 =-\tfrac12 g(0)+O(t\|g''\|_1).
```
Integrate $`g'`$ on the second halves of the successive intervals of length $`2t`$ and compare with half the full integral by translating the first halves by $`t`$. For the model, with $`z=1/(2t)`$,
```math
\prod_{m\ge1}\frac{\phi(2mt)}{\phi((2m-1)t)}
   =\prod_{m\ge1}\frac{m(m-1/2+z)}{(m-1/2)(m+z)}
   =\frac{\Gamma(1/2)\Gamma(1+z)}{\Gamma(1/2+z)}
   =\sqrt{\frac{\pi}{2t}}(1+O(t)).
```
The gamma ratio follows by taking partial products and then using Stirling's formula. Squaring removes the logarithm choice and gives (10).

The Gaussian proof in §3 applies along the ray in each of the two limiting regimes $`k^2t\to0`$ and $`k^2t\to\infty`$. Explicitly, the absolute error in replacing the two heights by their Gaussian weights is bounded by $`O_{E,\alpha}(t)`$ times the corresponding real Gaussian mass at $`t\cos(\alpha)/2`$, using simultaneous negation as before. For $`k^2t\to0`$, apply Poisson summation to both sums in (6). Every nonzero dual term has exponential decay with $`\Re(1/u)=\cos(\alpha)/t`$. For $`k^2t\to\infty`$, use only the inner Poisson formula, then retain $`v=0`$ in the outer sum, whose other terms decay with $`\Re u=t\cos(\alpha)`$. In either regime the real error bound is $`O_{E,\alpha}(t)`$ times the modulus of the respective complex main term. The same proof applies to the unrestricted denominator. Thus both estimates (7) apply in their respective limits with $`u`$ in the main terms, $`t`$ in the errors, and constants depending also on $`\alpha`$. Complex powers use the right half-plane branch. No relative claim at possible complex zeros in the transition range is needed.

In particular (9) gives
```math
\mathcal Q(u)=
    \frac{R_E}{d^2 C_E}
         \left(\frac{\pi}{2u}\right)^{r_a-r}(1+O_{E,\alpha}(t)).
                                                                    \tag{11}
```
For factorial levels $`k=m!`$ choose
```math
t_k=\frac{1}{k^3(1+|G_k|)},\qquad u_k=e^{i\alpha}t_k .
```
Then
```math
\boxed{\displaystyle
  \lim_{m\to\infty} V\,\mathcal Q(u_k)\mathcal M_k(u_k)=1}             \tag{12}
```
is equivalent to all three assertions of strong BSD for $`E`$, namely $`r_a=r`$, finiteness of $`\operatorname{Sha}`$, and $`C_E=R_E V|\operatorname{Sha}|/d^2`$. Indeed $`k^2t_k\to0`$, $`t_k b_k\to0`$, and $`b_{m!}`$ increases to $`|\operatorname{Sha}|`$, allowing infinity, since every torsor has finite order. If $`r_a<r`$ the product tends to zero. For $`r_a>r`$ the modulus tends to infinity. With ranks equal and $`\operatorname{Sha}`$ infinite the modulus also tends to infinity. The remaining case gives exactly the asserted constant.

At the opposite scale, along factorial levels with $`t\to0`$ and $`k^2t\to\infty`$, eventually $`d_k=d`$. Equations (7) and (11) then give
```math
\left(\frac{\pi}{u}\right)^r
 \frac{(\mathcal M_k(u)/|G_k|)^2}{\mathcal Q(u)}
     =C_E\left(\frac{2u}{\pi}\right)^{r_a-r}
          (1+O_{E,\alpha}(t+e^{-c k^2t})).                         \tag{13}
```
Thus with ranks equal one can isolate the absolute analytic coefficient from these residues by the opposite limit. Here the factor containing it is still $`J_{\rm all}`$ in (9). Equations (4) and (8) evaluate the two rational incidence sums using the finite labels. Neither supplies an independent evaluation of $`J_{\rm all}`$ from the local and torsor masses. In particular the freedom in the ambient counts in §1 has canceled exactly in (9). Proving (12) independently remains necessary.

## Finite checks

The companion script [`incidence-selmer-mass-check.py`](../checks/incidence-selmer-mass-check.py) checks the square congruence bound at seven odd primes through 19, the mixed character identity on a synthetic rank-one lattice with torsion of order six at seven levels on two rays, and four gamma ratios from (10). The synthetic weights include a linear perturbation and a bounded term. These checks do not certify a Selmer computation or the missing comparison.
