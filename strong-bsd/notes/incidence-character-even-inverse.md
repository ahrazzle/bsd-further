# Reciprocal central moments and small real coefficients on the rank-two prime family

Use $`E:y^2=x(x-10)(x-17)`$ and the family $`\mathcal D(X)`$ of [`incidence-character-even.md`](incidence-character-even.md). Put $`T=\log X,\ V=\log T`$, and
```math
L_D(s)=L(E_D,s),\qquad
 C_D=L_D''(1)/2,\qquad
 B_D=T^2L_D(1+1/T),\qquad
 C_D^*=\sup_{0\le s\le1/T}L_D(1+s)/s^2,
```
where the term at zero is $`C_D`$. Expectations $`\mathbb E_X`$ are uniform on this family.

The argument has two parts. The arithmetic assertion (3) below uses fixed-system prime counting as in the even note and elementary finite estimates, with **no RH, rank, or Tate–Shafarevich hypothesis**. It transfers a class of short polynomials to the prime tuples with asymptotically correct mean. The application to $`C_D`$ and $`B_D`$ assumes the twist RH and analytic rank hypotheses of [`incidence-character-even-moments.md`](incidence-character-even-moments.md). It uses no leading formula on the twists.

## 1. Results

For every fixed $`k>0`$,
```math
\boxed{\displaystyle
    \mathbb E_X[C_D^{-k}]\ \ge\ \mathbb E_X[(C_D^*)^{-k}]
                                \gg_k T^{k(k-1)/2}.}                \tag{1}
```
In particular the mean reciprocal at the actual center stays bounded below by a positive constant when $`k=1`$. We do not claim an upper bound for that reciprocal. For every fixed $`A>0`$ the family contains many twists with small real leading coefficient,
```math
\Pr_X\big(C_D\le T^{-A}\big)
                            \ge T^{-(A+1/2)^2/2-o(1)}.              \tag{2}
```
For the shifted quantity we obtain $`\mathbb E_X[B_D^k]\asymp_k T^{k(k+1)/2}`$ for each fixed $`k>0`$. Section 6 gives the versions with prescribed signs, a lower bound at every real tilted exponent, and the limitation in passing to a lower bound for $`C_D`$ itself.

## 2. Arithmetic transfer of a short polynomial

Keep $`S=\{2,3,5,7,17\}`$, $`a_p=p+1-\#E(\mathbb F_p)`$, $`m_p=-a_p/(p-3)`$, and $`\chi_D(p)=(D/p)`$ for $`p\notin S`$. Write $`\nu`$ for the product law on the signs with means $`m_p`$. Take $`z=X^{1/1000}`$. For squarefree $`n`$ supported outside $`S`$ let
```math
H_n(D)=\prod_{p\mid n}(\chi_D(p)-m_p),\qquad H_1=1.
```
For arbitrary real coefficients, possibly depending on $`X`$, with
$`|c_n|\le A^{1+\omega(n)}/\sqrt n`$ for a fixed $`A\ge1`$, we have
```math
\boxed{\displaystyle
             \mathbb E_X\sum_{n\le z}c_nH_n(D)=c_1+o_A(1).}        \tag{3}
```
We sum only over the indicated squarefree indices. In fact, for $`Y\ge2`$ the contribution from indices having **at least one** prime factor above $`Y`$ is
```math
O_A(Y^{-1/32}+X^{-1/32}).             \tag{4}
```
After this bound, the finitely many indices supported through fixed $`Y`$ have the required limits by fixed-modulus prime counting and (8) of the quartic note. This proves (3) by taking $`Y`$ arbitrarily large. There is no assertion of a uniform prime asymptotic for growing moduli.

### The four averages

On the progression $`u=29+57120\,a,\ v=4561+57120\,b`$, let
```math
\ell_1=u,\quad \ell_2=v,\quad \ell_3=9v-10u,\quad
       \ell_4=(9v-17u)/4.
```
Write $`f_i=T\mathbf1_{\ell_i\text{ prime},\ cX\le\ell_i\le CX}`$ for fixed bounds containing their values on the polygon (1) of the even note. Extend each centered sign to all pairs by
```math
X_p(a,b)=
 \begin{cases}
       (\ell_1\ell_2\ell_3\ell_4/p)-m_p,&p\nmid\ell_1\ell_2\ell_3\ell_4,\\
        0,&\text{otherwise}.
 \end{cases}
```
The symbol in parentheses is the Legendre symbol. This agrees on the prime tuples for all $`p\le z`$ when $`X`$ is large.

Use directions
```math
d_1=(0,1),\quad d_2=(1,0),\quad d_3=(9,10),\quad d_4=(9,17)
```
and set $`(a,b)=\sum_i t_i d_i`$. Take $`t_3,t_4`$ independently uniform in $`[1,\lfloor X\rfloor]`$, and $`t_1,t_2`$ independently uniform in $`[-KX,KX]\cap\mathbb Z`$ for a sufficiently large fixed $`K`$. Each pair in the polygon occurs $`\lfloor X\rfloor^2`$ times, since $`t_1,t_2`$ are then uniquely determined by $`t_3,t_4`$. Each $`f_i`$ is independent of the variable $`t_i`$ as a function. Let $`P(a,b)`$ be the polynomial in (4), with $`X_p`$ replacing the centered signs, and $`W`$ its product with the polygon indicator. By (2) of the even note it suffices to bound $`\mathbb E W\prod_i f_i`$ by the right side of (4).

For integers $`n`$ put
```math
R_p(n)=\frac{1-p\mathbf1_{p\mid n}}{p-1},\quad
 R_d(n)=\prod_{p\mid d}R_p(n),\qquad
 g=\sum_{d\le z}\frac1{\varphi(d)},\qquad
 w(n)=\frac1g\left(\sum_{d\le z}R_d(n)\right)^2.
```
Use the same squarefree support outside $`S`$, and $`\varphi`$ is Euler's totient. We have $`g\gg\log z`$ by summing $`1/d`$ on this support, which has positive density by elementary squarefree counting. At a prime $`n>z`$, $`w(n)=g`$. Thus $`f_i\le C' w(\ell_i)`$ on the whole box, for an absolute constant depending on the fixed cutoff exponent.

Double each variable, writing $`\omega\in\{0,1\}^4`$ for a choice of copies and $`(a_\omega,b_\omega)=\sum t_i^{\omega_i}d_i`$. The eight variables are independent. Write $`\ell_{i,\omega}`$ for the affine form at this pair, which is unchanged on flipping $`\omega_i`$. Four applications of Cauchy–Schwarz give
```math
\left|\mathbb E W\prod_i f_i\right|^{16}
      \ll \mathbb E
         \left[\prod_{\omega} W(a_\omega,b_\omega)
               \prod_{i,\ \omega_i=0} w(\ell_{i,\omega})\right].    \tag{5}
```
At step $`i`$ take the product of the copies of $`f_i`$ outside the average in $`t_i`$. Apply weighted Cauchy–Schwarz with this nonnegative product. Its mean is bounded as proved below. In the remaining term this product multiplies a squared average, so it may be majorized by the corresponding $`w`$'s **before** expanding the square. The previous majorants are inside that average and get duplicated. This gives the 16 copies and 32 weights in (5).

### Local estimates for the expanded average

Replace each periodic term of (5) by its complete residue average, leaving the common real volume fraction of the intersection of the polygons. This costs $`O_A(X^{-1/2})`$. Indeed after expanding all squares there are at most $`z^{16+64}`$ terms, each of period at most $`z^{16+64}`$. Their absolute sizes including coefficients are $`O_A(1)`$, since $`|R_d|\le1`$ and
$`\sup_{n\ {\rm squarefree}}(2A)^{\omega(n)}/\sqrt n<\infty`$.
Tiling the box by cells of the period gives error $`O(b/X)`$ per bounded term of period $`b`$ from the finitely many flat faces, in dimension at most eight. Thus $`z^{160}/X`$ suffices. The same calculation covers the intermediate majorant averages with fewer forms. We may work with independent uniform residue variables for each prime through $`z`$ by the Chinese remainder theorem.

At one such prime $`p\notin S`$, take the $`R\le32`$ divisibility bits of the distinct forms in the average. Their coefficient vectors are pairwise nonproportional over $`\mathbb F_p`$. Indeed a form of type $`i`$ omits the $`i`$-th direction, and has nonzero coefficient in exactly the selected copy of every other direction, since all the relevant two-by-two determinants have prime divisors only in $`S`$. This also applies to each group of forms at the intermediate Cauchy–Schwarz steps. The bits have probabilities $`1/p`$ and are pairwise independent. Their joint distribution thus differs from the product $`\eta_p`$ of independent Bernoulli bits by total absolute mass $`O_R(p^{-2})`$. To see it, the probability of at least two ones is $`O_R(p^{-2})`$ for either distribution. The one-bit marginals then control the probabilities of each singleton and the all-zero vector.

For any set $`I`$ of corners define a signed measure on the bits by weighting the residue average with $`\prod_{\omega\in I}X_p(a_\omega,b_\omega)`$. Denote it $`\lambda_{p,I}`$. In addition to the preceding bound we have
```math
\begin{split}
   \|\lambda_{p,\varnothing}-\eta_p\|_1&\ll p^{-2},\\
   \|\lambda_{p,I}\|_1&\ll p^{-1}\quad (|I|=1,2),\\
   \|\lambda_{p,I}\|_1&\le 2^{16}\quad (|I|\ge3).                    \tag{6}
 \end{split}
```
For the middle bound the measure has total signed mass zero. A single $`X_p`$ is centered by construction. Two corners differing in at least two coordinates give independent uniform pairs of parameters, since the differences in those directions span $`\mathbb F_p^2`$. Corners differing only in coordinate $`i`$ are independent uniform points on a common line conditional on the shared value of $`\ell_i`$. On the zero fiber $`X_p`$ is zero. On each nonzero fiber the conditional expectation is zero, since scaling $`u,v`$ by a unit preserves the four nonvanishing tests and the sign of their product, and is transitive on the nonzero fiber labels. This proves the cancellation. The entire variation away from the all-zero bit vector is $`O(1/p)`$ by the union bound and $`|X_p|\le2`$, so the variation at that vector satisfies the same bound.

Under the independent bit measures $`\eta_p`$, the expectation of a single $`w`$ is one. In fact $`R_p`$ is centered with second moment $`1/(p-1)`$, so the $`R_d`$ are orthogonal with squared norms $`1/\varphi(d)`$. If all bits on a set of $`l`$ primes are prescribed, the expectation of this $`w`$ is at most $`4^l`$. Group the sum over $`d`$ by the part of $`d`$ away from the fixed primes. Each resulting coefficient is at most $`2^l`$ in absolute value, and the remaining $`R_d`$ stay orthogonal. Therefore the expectation of a product of $`R`$ weights, when the remaining primes have independent bit measures, is at most $`4^{Rl}`$ under arbitrary prescriptions.

First apply this bound with $`I=\varnothing`$ everywhere. Expand the actual bit laws into product laws plus errors. On the primes where the errors were chosen use their total variation and the preceding conditional bound. The result is at most $`\prod_p(1+C p^{-2})`$, including for each intermediate set of weights. This proves the bounded means needed in (5).

Now expand the 16 polynomials in (5). A selection of the 16 squarefree indices is given by subsets $`I_p`$ of corners at each prime. The indices with nonempty $`I_p`$ have coefficient bound contributing at most $`(A/\sqrt p)^{|I_p|}`$ there, apart from one fixed overall factor. At these primes use $`\lambda_{p,I_p}`$ directly. At the others expand $`\lambda_{p,\varnothing}`$ as above. If $`I_p\ne\varnothing`$, summing the costs over all its choices in (6), including the conditional factor $`4^R`$, costs $`O_A(p^{-3/2})`$ in total. The bounds on product-law averages still apply since they were proved for arbitrary prescriptions at the exceptional primes.

The sum of the resulting nonnegative bounds can be enlarged by dropping the index length constraints. There must still be at least one nonempty $`I_p`$ at $`p>Y`$. The bound for (5) is therefore
```math
O_A\!\left(\prod_p (1+C_A p^{-3/2})
                      \sum_{p>Y} p^{-3/2}+X^{-1/2}\right)
                               \ll_A Y^{-1/2}+X^{-1/2}.
```
Taking the sixteenth root proves (4). This argument uses pairwise cancellation at the 16 copies before taking absolute values for the individual prime errors.

## 3. A polynomial carrying a tilted logarithmic average

We now prepare the application of (3). To allow sign conditions fix $`Y\ge2`$ and a pattern $`\epsilon`$ through $`Y`$ outside $`S`$, independently of $`X`$. Use the notation $`\mathcal E_\epsilon,N_\epsilon,S_{L,b}`$ of the even-moments note. Explicitly
```math
\begin{split}
 \mathcal E_\epsilon(U)&=\mathbb E_X[\mathbf1_{\chi_D|_{\le Y}=\epsilon}U]
                                      /\nu(\epsilon),\\
 N_\epsilon&=\sum_{p\le Y}(a_p/p)(\epsilon_p-m_p),\\
 S_{L,b}&=\sum_{p>Y}c_p(\chi_D(p)-m_p),\qquad
 c_p=\frac{a_p}{p} e^{-b\log p/L}(1-\log p/L)_+ .
 \end{split}
```
All good prime sums omit $`S`$. For $`Y=2`$ no pattern is specified. Fix a real $`k\ne0`$, and $`b=1`$ or $`4`$. Here $`k`$ may be negative. Choose a sufficiently small positive $`a`$ depending only on $`k`$. As in the block argument of the even-moments note let $`\alpha_i=2^{i-1}/V^2`$ up to the last $`J`$ with $`\alpha_J\le a`$. Put $`L_i=\alpha_i T,\ L_0=0,\ L=L_J`$. Write $`S_i`$ for the part of $`S_{L,b}`$ with $`L_{i-1}<\log p\le L_i`$, and $`S'=S_{L,b}=\sum_i S_i`$.

Write $`W=\log(L/\log(2Y))`$. It tends to infinity for fixed $`Y`$. Under the independent model set
```math
M_k=\nu(e^{kS'}),\qquad
      P_i=\left(\sum_{j=0}^{m_i}\frac{(kS_i/2)^j}{j!}\right)^2,
      \qquad m_i=\lceil C_k\alpha_i^{-3/4}\rceil,\qquad
      P=\prod_i P_i .
```
By the fixed-curve estimate (6) of the even-moments note and the centered log moment expansion there,
```math
\log M_k=\tfrac12 k^2 W+O_k(1).                 \tag{7}
```
The constants can be taken independent of the fixed pattern and $`Y`$ once $`X`$ is sufficiently large in terms of them.

We will use the two estimates
```math
\nu(P)\asymp_k M_k,\qquad
          \mathcal E_\epsilon(P)=\nu(P)+o_{k,Y}(M_k).              \tag{8}
```

For the first, put $`V_i=\sum_{p\ {\rm in\ block}\ i} c_p^2`$, so $`V_1\ll V,\ V_i\ll1`$ for $`i>1`$. The centered exponential bound in §4 of the even-moments note gives
$`\nu(e^{tS_i})\le e^{Ct^2 V_i}`$.
On $`|kS_i|\le m_i/100`$ the polynomial is $`e^{kS_i}(1+O(e^{-m_i}))`$, and globally $`P_i\le e^{|kS_i|}`$. The expectations of either expression on the excluded event are at most
$`O_k(\exp(C_k'V_i-c_k m_i^2/V_i))`$ by Cauchy–Schwarz and the tail estimate, with a zero block immediate. Thus the block expectations agree up to relative $`O_k(e^{-c_k' m_i})`$ by taking $`C_k`$ large and $`a`$ small. The errors sum to as little as desired since $`m_i`$ increase geometrically in reverse order. Independence proves the first bound.

For the second we need a coefficient bound after reducing the polynomial on sign vectors. For $`Z_p=\chi(p)-m_p`$ put $`Z_p^j=A_{p,j}+B_{p,j}Z_p`$. Here $`A_{p,0}=1,\ A_{p,1}=0,\ A_{p,2}=1-m_p^2`$, and $`B_{p,0}=0,\ B_{p,1}=1`$. Both coefficient sequences are $`O(2^j)`$ by the two sign evaluations. In the expansion of $`P_i`$ the coefficient of $`(k S_i)^j`$ is between zero and $`1/j!`$. Thus an absolute majorant for a reduced coefficient comes by using the full exponential series with absolute values on the local $`A,B`$ coefficients. Each unselected prime contributes at most
```math
1+\tfrac12 k^2 c_p^2(1-m_p^2)+O_k(|c_p|^3)
```
and each prime selected for a centered variable contributes $`O_k(|c_p|)`$. Since $`\sum |c_p|^3\ll1`$, division by $`M_k`$ leaves the bound $`A_k^{1+\omega(n)}/\sqrt n`$ required in (3). Multiplication by the fixed pattern indicator divided by $`\nu(\epsilon)`$ merely changes this constant in terms of the pattern. The variable sets are disjoint. The support has log length at most
$`2\sum m_i L_i+O_Y(1)\ll_k a^{1/4}T+O_Y(1)`$,
which can be made less than $`T/1000`$. The constant coefficient in the centered basis equals the model expectation. Formula (3) proves the remaining assertion of (8).

## 4. Keeping the mass on a usable set

Let
```math
U=\sum_{p>Y} c_p\frac{\log p}{L}(\chi_D(p)-m_p).
```
For a constant $`K_k`$ independent of $`Y,\epsilon`$, take the event
```math
\mathcal G=\left\{\ |kS_i|\le m_i/100\ \text{for all }i,\quad
                 |S'-kW|\le K_k\sqrt W,\quad |U|\le K_k\ \right\}.
```
We claim
```math
\mathcal E_\epsilon(\mathbf1_\mathcal G P)\gg_k M_k,
     \qquad P\asymp_k e^{kS'}\quad\text{on }\mathcal G .            \tag{9}
```
The pointwise statement follows from the block approximations. For the mass we detail the error control. We can use the nonnegative polynomial upper estimate (3) in the even-moments note for all the polynomials below. Indeed a power $`j`$ of $`S_i`$ has coefficient norm $`\le e^{C jL_i}`$ and monomial support through $`e^{jL_i}`$. The same bound with $`L`$ works for $`S'`$ and $`U`$. Including the Taylor polynomials and extra moments below, the log costs are $`O_k(\sum m_i L_i+L)+O_k(\log(2+V))`$, made smaller than $`T/100`$ by choice of $`a`$.

For the first exclusion use $`P(100 k S_i/m_i)^{2m_i}`$. Independently on block $`i`$, the expectation of $`P_i`$ times this power is at most
```math
\exp(C_k' V_i)
                         \left(\frac{C_k'' V_i}{m_i}\right)^{m_i}
```
by Cauchy–Schwarz and the even moment bound in the even-moments note. This is exponentially small in $`m_i`$. All blocks together can be made to cost an arbitrarily small fraction of $`M_k`$, by the same choices as before. The cumulative $`J X^{-1/2}`$ sieve error is negligible.

For the other two exclusions use $`P(S'-kW)^2`$ and $`P U^2`$. Under the model their expectations are $`O_k(W M_k)`$ and $`O_k(M_k)`$, respectively. To verify these bounds let $`B=S'`$ or $`U`$, and take real $`|h|\le1`$. The block proof of (8) gives
```math
\nu(P e^{hB})\ll_k \nu(e^{kS'+hB}).
```
Indeed on an excluded block the extra exponential costs at most an additional $`e^{O_k(V_i)}`$ by Hölder's inequality, since the corresponding block of $`B`$ has coefficient squared sum at most $`V_i`$. The comparison on the retained event is unchanged, and every centered exponential expectation in the denominator is at least one. For $`B=S'`$ use (7) with exponent $`k+h`$, uniformly on this compact interval, and put $`h=\pm W^{-1/2}`$ after centering at $`kW`$. For $`B=U`$ take $`h=\pm1`$. The log moment then differs from $`\log M_k`$ by $`O_k(1)`$, because
$`\sum c_p^2\log(p)/L\ll1`$
by Hasse and Chebyshev. Bounding the squares by the two exponentials proves the claimed model estimates. The polynomial upper bound and a sufficiently large $`K_k`$ now discard at most a small fraction of $`M_k`$. Together with (8) this proves (9).

All results through (9) use the fixed-curve prime sums, the prime tuple theorem and elementary estimates. The twist zero hypotheses enter in the next step.

## 5. Conversion to real $`L`$-values

For $`b=1`$, (4) in the even-moments note gives on the specified pattern
```math
\log C_D^*\le\tfrac12\log T+N_\epsilon
                                               + S'+O_k(1).         \tag{10}
```
Here $`T/L`$ is bounded in terms of $`k`$. For $`b=4`$ the shifted expression has a two-sided estimate on $`\mathcal G`$,
```math
\log B_D=\tfrac12\log T+N_\epsilon
                                               + S'+O_k(1).         \tag{11}
```
For clarity, with $`v=4/L`$ the smoothed logarithmic derivative $`P_1(v)/L`$ of (5) in that note is $`U+O(1+\sqrt Y/L)`$ by summing the mean and higher powers as in its §6. Consequently on $`\mathcal G`$ the smoothed estimate gives $`v\mathcal Z(v)=O_k(1)`$, where $`\mathcal Z(v)=\sum_\gamma v/(v^2+\gamma^2)`$ includes both central zeros. The completed product divided by the central square changes by $`O_k(1)`$ in its logarithm between $`v`$ and $`1/T`$ because $`vT`$ is bounded and the zero contribution is $`O_k(v\mathcal Z(v))`$. The smoothed logarithm formula (7) there proves (11). This step uses the paired-zero product at **positive** shifts.

For $`k<0`$ choose $`b=1`$ and use (10). For $`k>0`$ choose $`b=4`$ and use (11). Positivity and (9) give
```math
\mathcal E_\epsilon(D_k)\gg_k
       e^{kN_\epsilon} T^{k/2}
               (T/\log(2Y))^{k^2/2},
       \qquad
       D_k=\begin{cases}
           (C_D^*)^k&k<0,\\ B_D^k&k>0.
       \end{cases}                                                  \tag{12}
```
The use of the reciprocal of the supremum for $`k<0`$ is deliberate. It supplies the same lower bound for the reciprocal of every value divided by the shift squared in the interval, including the coefficient at zero.

Recall that $`\nu_k`$ is the product with local probabilities proportional to
$`\nu_p(\varepsilon)\ell_p(\varepsilon)^k`$, where
$`\ell_p(\varepsilon)=p/(p+1-\varepsilon a_p)`$.
The proof of (12) in the even-moments note is unchanged for every real $`k`$, giving
```math
\nu_k(\epsilon)\asymp_k
           \nu(\epsilon)e^{kN_\epsilon}(\log(2Y))^{-k^2/2}.
```
Thus for every fixed nonnegative function $`F`$ of finitely many prime signs,
```math
\boxed{\displaystyle
       \liminf_{X\to\infty} T^{-k(k+1)/2}
                       \mathbb E_X[F(\chi_D)D_k]\gg_k\nu_k(F).}    \tag{13}
```
The comparison constant is independent of the fixed test. The threshold for convergence in (8) may depend on the test. The assertion is obtained by summing the fixed-pattern bounds, with no estimate for tests changing with $`X`$. Taking $`F=1`$ and changing $`k`$ to $`-k`$ proves (1). For $`k>0`$ the matching upper bound for $`B_D^k`$ follows from (1) of the even-moments note since $`B_D\le C_D^*`$.

## 6. Small coefficients and the remaining comparison

Take no prescribed signs. On $`\mathcal G`$ we have $`P\ll_k \exp(k^2 V+O_k(\sqrt V))`$ since $`W=V+O_k(1)`$. From (7) and (9),
```math
\Pr_X(\mathcal G)\gg_k
                         \exp(-k^2 V/2-O_k(\sqrt V)).               \tag{14}
```
With $`b=1`$ and $`k<-1/2-A`$, (10) gives $`C_D\le T^{-A}`$ on this set for all sufficiently large $`X`$. Letting the fixed $`k`$ approach $`-1/2-A`$ proves (2). With $`b=4`$ one gets a set of at least the size (14) on which $`\log B_D=(1/2+k)V+O_k(\sqrt V)`$ for either sign of $`k`$. Formula (11) gives no such lower bound for $`\log C_D`$ because of the near-zero sum in §6 of the even-moments note.

One application of (13) is a lower bound with a base-curve factor. Under the extra base hypotheses in §7 of that note, use its positive weight $`G_Y`$ with $`\theta=(\log Y)^{-1/2}`$ and write $`C_E=L''(E,1)/2`$. The model calculation (15) there also works at $`k=-1`$, since it uses only local log expansions and positive probabilities. Taking $`X`$ first and then $`Y`$, with its notation $`J_k,B^S,L_S`$, we obtain
```math
\liminf_{Y\to\infty}\liminf_{X\to\infty}
    \frac{\mathbb E_X[G_Y(\chi_D) C_D^{-1}]}{\mathbb E_X[G_Y(\chi_D)]}
     \gg
       \frac{J_{-1}}{B^S(1)}
           \left(\frac{\prod_{p\in S}(1-1/p)}2\right)^{-2}
                                \frac{L_S(1)}{C_E}.                \tag{15}
```
Indeed for fixed $`Y`$ the denominator tends to $`\nu(G_Y)`$, and the model quotient $`\nu_{-1}(G_Y)/\nu(G_Y)`$ tends to the expression on the right. The implicit constant is positive for this family. Its value is not determined by this argument.

For the real quotient $`M_D=\sqrt D C_D/(256\Omega_E^+R_D)`$ in the even-moments note, the elementary regulator bound $`R_D\gg T^2`$ on the rank-two twists also gives
```math
\mathbb E_X[(\sqrt D/M_D)^k]\gg_k T^{k(k+3)/2}
                       \qquad(k>0).
```
If the strong formula holds on the twists, $`M_D`$ is their Tate–Shafarevich order. The results here concern the real quotient without that identification. Neither (15) nor the moment inequalities compare $`C_E/\Omega_E^+`$ to the full regulator times the arithmetic order on the original curve.

The companion [`incidence-character-even-inverse-check.py`](../checks/incidence-character-even-inverse-check.py) checks all 32 coefficient vectors and 120 corner pairs at ten primes, the centered sums on every line fiber at those primes, the orthogonal majorant on 243 conditional bit configurations, and one exact centered polynomial expansion.
