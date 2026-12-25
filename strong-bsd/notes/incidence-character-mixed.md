# A complete weighted mean of rank-two leading terms over one real quadratic field

Take
```math
\begin{split}
    A&:y^2=x(x-10)(x-17),\qquad
    B=A^{(101)},\qquad K=\mathbb Q(\sqrt{101}),\\
    S&=\{2,5,7,17,101\},\qquad T=\log X .
 \end{split}
```
Use the quadratic twist convention $`A^{(D)}:y^2=x(x-10D)(x-17D)`$. The conductor of $`A`$ is $`19040`$ and its root number is $`+1`$. Since $`101`$ is a positive prime congruent to 1 modulo 4, prime to this conductor, and $`(19040/101)=1`$, the conductor of $`B`$ is $`19040\cdot101^2`$ and its sign is also positive. The finite check in §8 gives
```math
2.81<L(B,1)<3.17.
```

The family used here differs from the four-prime family of [`incidence-character-even-edge.md`](incidence-character-even-edge.md). Here the two factors having odd sign make a complete calculation possible, including the range beyond short Dirichlet polynomials. The ground field $`K`$ stays fixed. The rank-two coefficient on the **untwisted** curve over $`K`$ still contains the leading coefficient of the single rational curve $`A`$.

## 1. The family and the theorem

Let $`d>0`$ run through squarefree integers with
```math
d\equiv7\bmod 8,\qquad (-d/p)=+1
                                 \quad(p\in S,\ p\ne2).
```
Thus $`-d`$ is a fundamental discriminant and is a square at the places of $`S`$. Let $`\mathbb E_X`$ be the normalized average on this family with weights $`\Phi(d/X)`$, where $`\Phi\ge0`$ is fixed, smooth, compactly supported in $`(1,2)`$ and of positive integral. Write
```math
J_d=J^{(-d)},\qquad L_{J,d}(s)=L(J_d,s),\qquad
     \chi_d(p)=(-d/p)\quad(J=A,B).
```
The conductor of $`J_d`$ is $`N_J d^2`$ and the sign is negative. The functions have center 1. The product of the central first derivatives is exactly
```math
L'_{A,d}(1)L'_{B,d}(1)
                    =\frac{L''(A_d/K,1)}2                          \tag{1}
```
by quadratic base change, including when the expression vanishes.

For $`p\notin S`$ use the law on $`\{0,1,-1\}`$ given by
```math
\nu_p(0)=\frac1{p+1},\qquad
              \nu_p(\pm1)=\frac p{2(p+1)}.
```
Write $`\nu`$ for the independent law, and for $`Y>1,\ \theta=(\log Y)^{-1/2}`$ put
```math
F_Y(\xi)=\prod_{\substack{p\le Y\\p\notin S}}
        \left(1-p^{-\theta}+
                   p^{-\theta}\frac{\mathbf1_{\xi(p)=1}}{\nu_p(1)}\right).
                                                                    \tag{2}
```
The factors change the local law to a mixture of $`\nu_p`$ and the point mass at $`+1`$, with respective probabilities $`1-p^{-\theta},p^{-\theta}`$.

**Analytic hypotheses.** Assume RH for the elliptic $`L`$-functions of all rational quadratic twists of $`A`$, including positive and negative fundamental discriminants and the untwisted curve. This covers $`B`$ and the auxiliary twists in the proof. We need the uniform estimates proved below from this hypothesis. We use standard modularity and local twisting, the completed product, and the following standard Rankin–Selberg facts for these two fixed newforms. In unitary normalization the incomplete symmetric squares and the incomplete Rankin product of $`A,B`$ have holomorphic continuation on a neighborhood of $`\Re s\ge1`$, nonzero values at 1, and polynomial growth in vertical strips there. The product of the two distinct forms has no pole because they have different conductors. We use these facts only for the fixed forms. No uniform subconvexity assumption is used. Assume analytic rank two on $`A`$ for the specialization in (3).

With $`C_A=L''(A,1)/2`$, the result is
```math
\boxed{\displaystyle
     \lim_{Y\to\infty}\lim_{X\to\infty}
      \frac{\mathbb E_X[F_Y(\chi_d)L'_{A,d}(1)L'_{B,d}(1)]}
           {4T^2\theta^2}=C_A L(B,1)=\frac{L''(A/K,1)}2.}          \tag{3}
```
The inner limit is a complete asymptotic for each fixed test. Its constants can depend on the test, in particular on its set of primes. No bound for simultaneous growth of $`Y`$ and $`X`$ is claimed. All $`L`$-values in (3) are derivatives or values **at** the center.

For interpretation, let $`\mathcal B(J/F)`$ denote the arithmetic BSD expression over the number field $`F`$, including the discriminant factor with the full periods, component factors, regulator, Tate–Shafarevich order and torsion denominator. Section 8 specifies the extra hypotheses under which (3) gives
```math
\boxed{\displaystyle
     \lim_{Y\to\infty}\lim_{X\to\infty}
       \frac{\mathbb E_X[F_Y(\chi_d)
         \mathbf1_{\operatorname{rank} A_d(K)=2}\mathcal B(A_d/K)]}
               {4T^2\theta^2\,\mathcal B(A/K)}
               =\frac{C_A}{\mathcal B(A/\mathbb Q)}.}             \tag{4}
```
The expression on the left uses only arithmetic leading expressions. Showing independently that this arithmetic limit is one would give the strong formula for $`A`$. The evaluation here does not assume or prove that last equality.

## 2. The fixed-test formula

Write $`a_p(J)=p+1-\#J(\mathbb F_p)`$ at good primes, $`\lambda_J(n)=a_n(J)/\sqrt n`$ for the normalized Fourier coefficients, and $`L_{J,S}`$ for the product of Euler factors in $`S`$. For $`p\notin S`$ put
```math
\ell_{J,p}(z,e)=(1-e\,a_p(J)p^{-1-z}+e^2p^{-1-2z})^{-1},\qquad
  D_p(z_1,z_2)=\nu_p(\ell_{A,p}(z_1,\xi)\ell_{B,p}(z_2,\xi)).
```
In particular at $`e=0`$ the factor is one. Write $`B_J^S`$ for the incomplete unitary symmetric-square product, and $`R^S`$ for the incomplete unitary Rankin product of $`A`$ and $`B`$. At good primes their parameter sums are $`\lambda_J(p)^2-1`$ and $`\lambda_A(p)\lambda_B(p)`$, respectively. Define
```math
\begin{split}
     P(z_1,z_2)&=B_A^S(1+2z_1) B_B^S(1+2z_2)R^S(1+z_1+z_2),\\
     D(z_1,z_2)&=L_{A,S}(1+z_1)L_{B,S}(1+z_2)
              P(z_1,z_2)\prod_{p\notin S}
                       \frac{D_p(z_1,z_2)}{P_p(z_1,z_2)} ,
 \end{split}                                                       \tag{5}
```
with $`P_p`$ the local product. The residual factors are $`1+O(p^{-2})`$ uniformly for $`\Re z_i\ge0`$. Indeed the odd total degrees have zero mean, and the three degree-two terms in the expansion are
```math
\begin{split}
       (\lambda_A(p)^2-1)p^{-1-2z_1},\qquad
       (\lambda_B(p)^2-1)p^{-1-2z_2},\qquad
       \lambda_A(p)\lambda_B(p)p^{-1-z_1-z_2}
 \end{split}
```
up to the common multiplier $`p/(p+1)`$. These are the first terms of $`P_p`$. All remaining terms are bounded by the divisor bound for the normalized coefficients. At $`z_1=z_2=0`$ the product in (5) is strictly positive.

For any fixed bounded function $`F`$ of finitely many signs, define $`D_F`$ by replacing the factors $`D_p`$ at the tested primes by the joint expectation of their local products with $`F`$ inserted. Use the definition by multiplication with the omitted factors removed, so zeros of local means away from the real point require no division. Then
```math
\boxed{\displaystyle
         \mathbb E_X[F(\chi_d)L'_{A,d}(1)L'_{B,d}(1)]
                           =4T^2 D_F(0,0)+o_F(T^2).}              \tag{6}
```
We prove this in §§3–6.

For the deduction of (3), put $`x=p^{-\theta}`$,
$`P_{J,p}^0(x)=1-a_p(J)x/p+x^2/p`$.
Changing the law by (2) multiplies $`D_p(0,0)`$ by
```math
U_p(x)=1-x+x\,
            \frac{\ell_{A,p}(0,1)\ell_{B,p}(0,1)}{D_p(0,0)} .
```
The quotient in this formula equals
$`1+(\lambda_A(p)+\lambda_B(p))/\sqrt p+O(p^{-3/2})`$,
since its second-order terms cancel. It follows that
```math
U_p(x) P_{A,p}^0(x)P_{B,p}^0(x)P_p(\theta,\theta)
                                  =1+O(p^{-3/2}) .                \tag{7}
```
Indeed the coefficient of $`x^2/p`$ before multiplication by $`P_p`$ is $`2-\lambda_A(p)^2-\lambda_B(p)^2-\lambda_A(p)\lambda_B(p)`$. At $`x=1`$ the left side of (7) is exactly $`P_p(0,0)/D_p(0,0)`$. The omitted $`P`$ tail beyond $`Y`$ tends to one by absolute summation since $`\theta\log Y=\sqrt{\log Y}`$. For $`J=A,B`$ the product of $`P_{J,p}^0(p^{-\theta})`$ through $`Y`$ outside $`S`$ is asymptotic to $`L_{J,S}(1)/L(J,1+\theta)`$. This follows by the elliptic RH prime-sum argument of §5 of [`incidence-character-quartic.md`](incidence-character-quartic.md) applied to each fixed curve. Thus every extracted and residual factor in (5) cancels, and
```math
D_{F_Y}(0,0)\sim L(A,1+\theta)L(B,1+\theta)
                                \sim C_A L(B,1)\theta^2 .
```
This proves (3) given (6).

## 3. The uniform moment estimates used in the proof

For any fundamental discriminant $`e`$ use $`J^{(e)}`$ for the primitive quadratic twist, allowing the trivial twist. Two estimates suffice. First, for each fixed $`k>0`$, $`Z\ge2,\ 0\le u\le1/4`$ and real $`t`$,
```math
\sum_{|e|\le Z}^{\rm fund}
            |L(J^{(e)},1+u+it)|^k
            \ll_k Z\,[\log(2Z)(1+|t|)]^{C_k}.                      \tag{8}
```
Here and in these bounds the fixed curves may enter the constants. Second, for $`u=1/T`$, all real $`t_1,t_2`$,
```math
\begin{split}
   \sum_{|e|\le 2X}^{\rm fund}
       |L(A^{(e)},1+u+it_1)L(B^{(e)},1+u+it_2)|
      \ll X (1+|t_1|+|t_2|)^C
              \prod_{i=1}^2(1+T |t_i|)^{1/2}.                    \tag{9}
 \end{split}
```
The absence of a $`\log X`$ power at bounded $`T|t_i|`$ in (9) is important. A separate second-moment bound on each curve with Cauchy–Schwarz would lose such a power.

### Polynomial transfer and a crude moment

We give the argument to make the uniformity of the RH input clear. At primes outside $`S`$, replace $`(e/p)`$ by independent variables $`\xi(p)`$ with masses $`1/p,(1-1/p)/2,(1-1/p)/2`$ at $`0,+1,-1`$. Call this model $`\nu^\circ`$, distinct from the squarefree law of §1. A nonnegative polynomial $`U`$ on these three-valued signs with monomial support and coefficient norm at most $`Z^{1/100}`$ satisfies
```math
\frac1Z\sum_{|e|\le Z}^{\rm fund} U((e/p))
                       \ll \nu^\circ(U)+Z^{-1/2}.                 \tag{10}
```
Here monomial support is measured by the product of the distinct primes in a monomial and the norm by the sum of absolute coefficients. Enlarge to all integers in the interval by nonnegativity, and use full residue averages for each monomial with error at most twice its period divided by $`Z`$. The full averages are independent by the Chinese remainder theorem.

Suppose first $`|t|\le Z`$ and let $`T_0=\log Z,\ V_0=\log T_0`$, taking $`Z`$ sufficiently large. For $`V_0\le L\le T_0/100,\ v=\max(u,1/L)`$ the triangular Perron estimate under RH gives
```math
\log |L(J^{(e)},1+u+it)|
                   \le \Re P_{0,J}(v+it)+O(T_0/L),                \tag{11}
```
where
```math
P_{0,J}(v+it)=
      \sum_{2\le n\le e^L}
        \frac{\Lambda_{J^{(e)}}(n)}{n^{1+v+it}\log n}
                                          (1-\log n/L).
```
The coefficients here are those of the negative logarithmic derivative. This is (9) of [`incidence-character-even-edge.md`](incidence-character-even-edge.md), with the same proof. The conductor of $`J^{(e)}`$ is $`O_J(Z^2)`$ even when $`e`$ meets the old bad primes. The real logarithmic derivative of the completion has the nonnegative zero sum under RH. In the upper bound at $`v`$ its coefficient after the Perron integration is at most $`(-1+e^{-vL}/(vL))/L<0`$. The gamma and conductor terms cost $`O(T_0/L)`$ also when decreasing the shift to $`u`$. This proves (11).

At the fixed places and at powers beyond squares the total cost is $`O(1)`$. At $`p\notin S`$ the first and second powers in the real part are
```math
b_{J,p}\xi(p)+c_{J,p}\xi(p)^2,\quad
   b_{J,p}=\frac{\lambda_J(p)\cos(t\log p)}{\sqrt p}\,h(p),\quad
   c_{J,p}=\frac{(\lambda_J(p)^2-2)\cos(2t\log p)}{2p}\,h(p^2),
   \quad h(n)=n^{-v}(1-\log n/L)_+ .
```
These formulas include the zero coefficient at ramified good primes. The first powers have model mean zero, and the second powers have absolute sum $`O(V_0)`$. A centered sum of the displayed terms has model even moment of degree $`2r`$ at most $`(C r D)^r`$, with $`D=\sum(b_{J,p}^2+c_{J,p}^2)`$, by the bounded independent exponential estimate and integration of its tail. The same bounds hold for the combined coefficients of both forms. Here $`D\ll V_0`$. A power of degree $`j`$ costs at most $`e^{C jL}`$ in norm and support.

For completeness, at $`L=V_0`$ the absolute bound in (11) is $`O(T_0/V_0)`$. At any threshold $`W\ge K V_0`$ up to this bound, set $`L=C_0 T_0/W`$ with $`C_0`$ sufficiently large and then $`K`$ large. The centered sum must exceed $`W/2`$. Take $`r=\lfloor cT_0/L\rfloor`$ with small absolute $`c`$ in (10). The proportion divided by $`Z`$ is at most
```math
O\big((C' V_0/W)^r+Z^{-1/2}\big).
```
For $`K`$ large enough in terms of $`k`$, the first term is at most $`e^{-(k+1)W}`$. Integration proves (8). For $`|t|>Z`$ the usual polynomial bound in conductor and height from the functional equation suffices after increasing $`C_k`$.

### The mixed absolute moment

For (9) take initially $`|t_i|\le2X`$, apply (11) with $`Z=2X`$ to each term and combine at common $`L`$, so $`v=1/L`$. Write $`D_0`$ for the model mean of the prime and square terms, $`b_p=b_{A,p}+b_{B,p}`$, with arguments $`t_1,t_2`$ respectively. By the local expansion the log of the model exponential mean of the combined terms equals
```math
D_0+\tfrac12\sum b_p^2+O(1).
```
Indeed the $`p^{-1}`$ mass of zero changes the quadratic term by $`O(p^{-2})`$, and all cubic errors are summable. Remove the triangular weights at $`O(1)`$ cost by Chebyshev and $`vL=1`$, retaining $`p^{-v}`$. For each $`J`$ at its argument $`t`$, the individual contribution to this log up to $`O(1)`$ becomes
```math
\sum_{p\notin S}\frac{p^{-2v}}p\left(
          \frac{\lambda_J(p)^2}4+
          \left(\frac{3\lambda_J(p)^2}4-1\right)
                                           \cos(2t\log p)\right).
```
The first sum is $`\frac14\log(1/v)+O(1)`$ by Rankin–Selberg. At sufficiently small $`|t|`$, the second is $`-\frac14\log(1/|v+it|)+O(1)`$ by the pole of $`\zeta^S`$ and the nonvanishing of $`B_J^S`$ at one. At larger $`|t|`$, use the log of the symmetric-square product for the $`3(\lambda_J^2-1)/4`$ part to bound it above by $`O(\log(2+|t|))`$. The remaining $`-1/4`$ part is at most $`\frac14\log(1/v)+O(1)`$ by absolute summation. Together these estimates give the upper bound
```math
\tfrac12\log(1+T|t|)+O(\log(2+|t|)).
```
The cross term is the sum of half the logs of the moduli of $`R^S`$ at $`1+2v+i(t_1\pm t_2)`$, up to $`O(1)`$. It is bounded above by $`O(\log(2+|t_1|+|t_2|))`$. This controls the full model mean by the right side of (9) divided by $`X`$.

We spell out how this estimate passes through (10). Take blocks $`\alpha_i=2^{i-1}/V_0^2,\ L_i=\alpha_i T_0`$, ending with $`a/2<\alpha_J\le a`$ for sufficiently small fixed $`a>0`$, with $`L_0=0`$. Let $`S_{i,j}`$ be the centered part on $`L_{i-1}<\log p\le L_i`$ at the combined cutoff $`L_j,\ j\ge i`$. Its squared coefficient sum is $`O(V_0)`$ for $`i=1`$ and $`O(1)`$ thereafter. A block is bad if any such sum exceeds $`\alpha_i^{-3/4}`$ in absolute value. On good blocks use the nonnegative polynomial
```math
P_i(x)=\left(\sum_{l=0}^{m_i}(x/2)^l/l!\right)^2,\qquad
                         m_i=\lceil C_1\alpha_i^{-3/4}\rceil
```
at $`x=S_{i,j}`$. For $`C_1`$ large the relative error from $`e^x`$ is $`O(e^{-m_i})`$ there. The model expectation is at most $`1+O(e^{-c_1 m_i})`$ times the model exponential expectation by Cauchy–Schwarz, $`P_i(x)\le e^{|x|}`$, and the subgaussian bound with squared coefficient sum $`o(m_i)`$ on block one and $`O(1)`$ thereafter. The errors are geometrically summable in reverse block order. The polynomial costs fit (10) because $`\sum m_i L_i\ll a^{1/4}T_0`$.

Use the final cutoff on the event of no bad block. At first bad block $`i\ge2`$ stop at $`L_{i-1}`$ in (11), multiplying the earlier polynomials by the nonnegative witness $`(\alpha_i^{3/4}S_{i,j})^{2r_i}`$ with $`r_i=\lfloor c_2/\alpha_i\rfloor`$. For small $`c_2`$ it fits the remaining budget in (10). Its model mean is at most $`(C r_i\alpha_i^{3/2})^{r_i}`$ independently of the earlier blocks. Even with the factor $`e^{O(1/\alpha_i)}`$ from (11), these terms sum to a bounded amount over $`i`$ and its $`O(1+\log(1/\alpha_i))`$ possible witnesses. The sieve errors only gain factors $`e^{O(V_0^2)}`$. For the first block itself use $`r_1=\lfloor c_2 V_0^2\rfloor`$, giving probability $`O(e^{-c_3 V_0^2})`$ by the same moment bound with the extra variance factor $`V_0`$. Apply Hölder and (8) to discard this event. This proves (9). When either $`|t_i|>2X`$, the polynomial bound in conductor and height gives (9) by increasing its absolute exponent.

## 4. Shortening the two complete derivative sums

For $`J=A,B`$ write $`Q_J=\sqrt{N_J}/(2\pi)`$. Set
```math
W(x)=\frac1{2\pi i}\int_{(1)}
                      \Gamma(1+z)x^{-z}\frac{dz}{z^2},\qquad
      A_{J,U}(d)=2\sum_{n\ge1}\frac{\lambda_J(n)\chi_d(n)}{\sqrt n}
                                                             W(n/U).
```
Here $`\chi_d(n)=(-d/n)`$ is the Kronecker symbol. The series will also be used for imprimitive $`d`$ prime to the old conductor. The weight satisfies $`W(x)=\int_x^\infty e^{-y}\log(y/x)\,dy`$, by Mellin inversion. It and each fixed logarithmic derivative have rapid decay for $`x\ge1`$ and are $`O_j(1+|\log x|)`$ below one. For $`d`$ in the family the exact equation is
```math
L'_{J,d}(1)=A_{J,Q_J d}(d).             \tag{12}
```
Indeed move the contour of the completed odd function divided by $`z^2`$ to the opposite line. The residue is its derivative at zero and the two halves agree, giving the factor 2.

Choose $`U=X/T^{B_0}`$ for a sufficiently large **fixed** exponent $`B_0`$. We claim
```math
\mathbb E_X[F L'_{A,d}(1)L'_{B,d}(1)]
             =\mathbb E_X[F A_{A,U}(d)A_{B,U}(d)]+o_F(T^2).       \tag{13}
```
The weighted family size is a positive constant times $`X`$ asymptotically as evaluated below. On the Mellin lines $`z=1/T+it`$ the factors $`U^z,(Q_Jd)^z`$ are bounded, and their difference is
```math
O_{B_0}\big(\min(1,|z|\log T)\big)
```
by $`X<d<2X`$. Multiply out the difference of products using one difference at a time, and apply (9) before integrating. The single absolute integral of the full kernel, including $`(1+T|t|)^{1/2}`$ and fixed polynomial growth in $`t`$, is $`O(T)`$ by the gamma decay and $`|z|^{-2}`$. With the additional difference it is $`O_{B_0}(\sqrt{T\log T})`$, by splitting at $`1/T,1/\log T,1`$. The error in (13) is thus $`O_{B_0,F}(T^{3/2}\sqrt{\log T})`$. This is the estimate controlling the end of the full derivative sums.

## 5. Möbius inversion, Poisson summation and the zero frequency

Work for now with the unnormalized sum on the right of (13). Put $`R=8\prod_{p\in P,\ p\ne2}p`$, where $`P`$ is the union of $`S`$ with the primes tested by $`F`$. The progression restrictions and $`F`$ together form a bounded function of $`d\bmod R`$ invariant under multiplication by unit squares. The weighted family size without $`F`$ is asymptotic to
```math
c_S X\widehat\Phi(0),\qquad
       c_S=\frac18
            \prod_{p\in S,\ p\ne2}\frac{p-1}{2p}
            \prod_{p\notin S}(1-p^{-2})>0.                        \tag{14}
```
Here $`\widehat\Phi(z)=\int\Phi(x)e^{-2\pi i zx}\,dx`$. This is elementary squarefree counting in fixed progressions by Möbius inversion. Conditional on the restrictions, the additional fixed odd prime signs have independent law $`\nu`$, by counting residues modulo $`p^2`$ off zero.

Write the squarefree indicator as $`\sum_{a^2\mid d}\mu(a)`$, with $`\mu`$ the Möbius function, and first restrict to $`a\le Y_0=T^D`$ for a large fixed $`D`$ chosen before $`B_0`$. The discarded terms are $`o_F(X T^2)`$ for sufficiently large $`D`$. Indeed write $`d=(ab)^2 e`$ with $`e`$ squarefree. The progression ensures that $`-e`$ is fundamental and prime to $`S`$. The series for $`A_{J,U}(d)`$ on $`\Re z=1/T`$ uses
```math
L_{J,e}(1+z)
             \prod_{p\mid ab}\!
             \left(1-\frac{\lambda_J(p)\chi_e(p)}{p^{1/2+z}}
                          +\frac{\chi_e(p)^2}{p^{1+2z}}\right).
```
Indeed the extra primes merely remove coefficients. These finite products cost $`O_\epsilon((ab)^\epsilon)`$ for any fixed $`\epsilon>0`$. By (8), Cauchy–Schwarz on the two functions, and the absolute gamma integrals on these lines, the cost summed over $`e\le2X/(ab)^2`$ is
$`O_\epsilon(X T^C/(ab)^{2-\epsilon})`$.
For bounded ranges of $`e`$ this follows also by the fixed-function bound. Here $`C`$ is independent of $`B_0`$, since $`U^{1/T}\le\exp(1)`$. The sum over $`a>Y_0,b\ge1`$ is as claimed.

For $`a\le Y_0`$ write $`d=a^2 l`$, and in the two Dirichlet sums write $`n_i=r_i m_i`$ where $`r_i`$ is supported on $`P`$ and $`(m_i,R)=1`$. Put $`n=m_1m_2`$, so $`n`$ is odd. Terms with $`(a,n)>1`$ vanish. Handle the two symbols at $`r_i`$ together with the test and progression by a function $`f(l\bmod R)`$ of norm $`O_F(1)`$. It depends on $`a,r_1,r_2`$, but is always invariant under unit squares. The remaining character is $`(-1/n)(l/n)`$. For any residue $`b\bmod R`$, Poisson summation gives
```math
\sum_{l\equiv b\bmod R}\left(\frac l n\right)\Phi(a^2 l/X)
     =\frac{X}{a^2 R n}\sum_{k\in\mathbb Z}
       \widehat\Phi\!\left(\frac{kX}{a^2 R n}\right)
       \mathrm e\!\left(\frac{k b\bar n}{R}\right)
       \left(\frac R n\right)\tau_k(n),                           \tag{15}
```
where $`\mathrm e(t)=e^{2\pi i t}`$, $`\bar n`$ denotes the inverse modulo $`R`$, and
$`\tau_k(n)=\sum_{v\bmod n}(v/n)\mathrm e(kv/n)`$.
This follows by decomposing a class modulo $`Rn`$ into its two residues. The sign outside (15) and the sum over $`b`$ with $`f(b)`$ must still be included.

### The zero frequency

At $`k=0`$, $`\tau_0(n)`$ vanishes unless $`n`$ is a square, in which case it is $`\varphi(n)`$. We can extend the $`a`$-sum of this term to infinity at cost $`O_F(X T^C/Y_0)`$ with $`C`$ independent of $`B_0`$. To see this, bound $`W(n_i/U)\ll T n_i^{-1/T}`$, by its elementary integral, using $`U^{1/T}\le\exp(1)`$. With $`m_1m_2`$ square the absolute sums of the resulting coefficients are bounded by a fixed power of $`T`$. Outside $`P`$ the Euler factors are $`1+O(p^{-1-2/T})`$ by the absence of degree one, and the fixed-prime sums converge absolutely. The remaining $`a^{-2}`$ gives the stated bound.

For each fixed pair $`n_1,n_2`$, the extended zero-frequency factor is precisely $`c_S X\widehat\Phi(0)`$ times the independent expectation of the corresponding character product times $`F`$, with sign $`+1`$ at $`S`$. Indeed before the $`a`$-sum, the zero frequency is the full periodic average in $`l`$, including the factor $`X\widehat\Phi(0)/a^2`$. Summing $`\mu(a)`$ imposes exactly the squarefree densities, as is also seen by full averages modulo each $`p^2`$. This gives the law in (14), with no uniform equidistribution assertion on growing moduli.

After dividing by $`c_S X\widehat\Phi(0)`$, the extended contribution is thus
```math
\frac4{(2\pi i)^2}
             \int_{(1/T)}\!\int_{(1/T)}
             \frac{\Gamma(1+z_1)\Gamma(1+z_2) U^{z_1+z_2}}
                         {z_1^2 z_2^2}\,
                              D_F(z_1,z_2)\,dz_1dz_2 .             \tag{16}
```
The model coefficient series converges absolutely on these lines by the same square condition. On rescaling $`z_i=(1+i y_i)/T`$, division by $`4T^2`$ gives limit $`D_F(0,0)`$. Indeed the vertical polynomial bound in (5) is absorbed by the gamma factors uniformly in $`T`$, leaving an integrable multiple of $`\prod_i(1+y_i^2)^{-1}`$. Use $`\log U/T\to1`$ and $`(2\pi i)^{-1}\int_{(1)} e^z\,dz/z^2=1`$. This calculates the entire leading term if the remaining frequencies are negligible.

## 6. Estimating all nonzero frequencies

Write $`\varepsilon_n=1`$ for $`n\equiv1\bmod4`$ and $`i`$ for $`n\equiv3\bmod4`$, and $`G_k(n)=\tau_k(n)/\varepsilon_n`$. For odd $`n`$, $`G_k`$ is multiplicative in $`n`$ by quadratic reciprocity. For $`k\ne0,\ h=v_p(k)`$ and $`l\ge1`$,
```math
G_k(p^l)=
 \begin{cases}
   \varphi(p^l),&l\le h,\ l\ {\rm even},\\
   0,&l\le h,\ l\ {\rm odd},\\
   -p^{l-1},&l=h+1,\ l\ {\rm even},\\
   \big(\frac{k/p^h}p\big)\,p^{l-1/2},&l=h+1,\ l\ {\rm odd},\\
   0,&l>h+1.
 \end{cases}                                                       \tag{17}
```
The symbol in the fourth line is the Legendre symbol of $`k/p^h`$ modulo $`p`$. For even $`l`$ this is the Ramanujan sum. For odd $`l`$ group the residues by their class modulo $`p`$ and use the usual quadratic Gauss sum.

The factor
```math
(-1/n)(R/n)\varepsilon_n
              \sum_{b\bmod R} f(b)\mathrm e(k b\bar n/R)
```
is a linear combination of quadratic characters $`\omega(n)`$ modulo $`R`$, including possibly the principal character, with coefficients $`O_{F,R}(1)`$. Indeed it is unchanged on multiplying $`n`$ by a unit square modulo $`R`$, by a change of $`b`$ in the sum. The characters of the quotient by squares have order dividing two. In particular the dual twists below are still rational quadratic twists. A restriction to a single arbitrary residue modulo the odd part of $`R`$ would require a different justification.

For fixed $`k\ne0,a,\omega`$, define
```math
Z_{k,a,\omega}(z_1,z_2)=
   \sum_{\substack{m_1,m_2\ge1\\ (m_1m_2,aR)=1}}
      \frac{\lambda_A(m_1)\lambda_B(m_2)
              \omega(m_1m_2)G_k(m_1m_2)}
           {m_1^{3/2+z_1}m_2^{3/2+z_2}}.                           \tag{18}
```
It converges absolutely initially for positive real parts. Let $`\eta_k`$ be the primitive quadratic character inducing the product of $`\omega`$ and the symbol $`(k/\cdot)`$ off $`2Rk`$, allowing the trivial character. On $`\Re z_i\ge-1/2+1/T`$, we have a holomorphic factorization
```math
\begin{split}
 Z_{k,a,\omega}(z_1,z_2)
    &= L(A\otimes\eta_k,3/2+z_1)
       L(B\otimes\eta_k,3/2+z_2)\,V_{k,a,\omega}(z_1,z_2),\\
 |V_{k,a,\omega}|&\ll_{\epsilon,R}
           a^\epsilon b^\epsilon[T\log(2+|k|)]^C,\qquad
                 |k|=b^2 k_0,\quad k_0\ {\rm squarefree}.          \tag{19}
 \end{split}
```
Here the twisted $`L`$-functions use center 1, so the normalized coefficients $`\lambda_J(m)`$ occur with denominator $`m^{1+z_i}`$.

We verify the local bounds. At $`p\nmid 2aRk`$ only total degrees 0 and 1 appear in (18) by (17). Multiplication by the two inverse twist factors cancels degree one, leaving $`1+O(p^{-1-2/T})`$. Their product is $`O(T^C)`$. At $`p\mid aR`$ only the inverse factors enter, costing $`O_{\epsilon,R}(a^\epsilon)`$ in total. At $`p\mid k,\ p\nmid aR`$ with $`h=1`$, the first nonconstant term has degree two with $`G_k(p^2)=-p`$, so it costs $`O(1/p)`$, and the twists are ramified. These factors cost at most $`O((\log(2+|k|))^C)`$ by Mertens' bound. At $`h\ge2`$ use $`|G_k(p^l)|\le p^l`$, the divisor bound and $`l\le h+1`$ to bound the full corrected factor by $`O((h+2)^4)`$. Their product is $`O_\epsilon(b^\epsilon)`$ by the divisor bound, since the corresponding exponent of $`b`$ is $`\lfloor h/2\rfloor`$. This proves (19).

For $`Z_0\ge1`$ and $`\Re z_i=-1/2+1/T`$, (8) and (19) imply
```math
\sum_{0<|k|\le Z_0}|Z_{k,a,\omega}(z_1,z_2)|
           \ll_{\epsilon,R} a^\epsilon Z_0
             [T\log(2+Z_0)(1+|\Im z_1|+|\Im z_2|)]^C.            \tag{20}
```
For fixed $`b`$ in (19), the primitive discriminants have size $`O_R(Z_0/b^2)`$ and multiplicity bounded in terms of $`R`$, since $`k_0`$ is determined away from $`2R`$ by the ramified primes. Use (8) twice and Cauchy–Schwarz, then sum $`b^{-2+\epsilon}`$. The estimates also allow the bounded coefficients of the finite character expansion, by summing over all $`\omega`$ first.

We finish with details of the length accounting. Fix $`a\le Y_0,r_1,r_2`$ and restrict $`m_i`$ in (18) by a smooth dyadic partition to $`m_i\asymp M_i`$, $`M_i\ge1/2`$. Put
```math
H=a^2 R M_1 M_2/X .
```
After removing the coefficients of (18) at $`z_i=0`$, the weight is the product of the cutoffs, $`W(r_i m_i/U)`$ and $`\widehat\Phi(kX/(a^2 R m_1m_2))`$. Its double Mellin transform in $`m_i/M_i`$, on any fixed vertical strips, is
```math
\ll_{L,F,\Phi} T^2
    \prod_{i=1}^2(1+r_i M_i/U)^{-L}
      (1+|k|/H)^{-L}
      (1+|\Im z_1|+|\Im z_2|)^{-L}                                \tag{21}
```
for every fixed $`L>0`$, using fixed orders of integration by parts and the smooth weight estimates. The $`T^2`$ accounts for the two logarithms at small arguments. The bounded support of each rescaled dyadic cutoff keeps its argument away from zero and infinity.

Insert Mellin inversion and move both lines to $`-1/2+1/T`$ using (19), without crossing poles. The vertical integrals are justified for each $`k`$ by the ordinary polynomial bounds on these $`L`$-functions. After the move use (20) dyadically with (21). The $`k`$-sum gains at most
```math
O_{\epsilon,R}\left(a^\epsilon H
                    [T\log(2+H)]^C\right)
```
apart from the polynomial dependence on the two imaginary parts, absorbed by (21). This holds also for $`H<1`$, using the decay for all $`k\ne0`$. The outside factor is $`O_R(X/a^2)`$ from (15), along with the two fixed-prime coefficients $`\lambda_J(r_i)/\sqrt{r_i}`$. Thus the bound per box is
```math
\ll_{\epsilon,R} a^\epsilon [T\log(2+H)]^C
         (M_1M_2)^{1/2+1/T}
        \prod_{i=1}^2\frac{\tau(r_i)}{\sqrt{r_i}}\,
                            (1+r_i M_i/U)^{-L},                    \tag{22}
```
where $`\tau(r)`$ denotes the divisor function. Here $`XH/a^2=R M_1M_2`$ and the negative half powers come from the new lines. In summing, $`\log(2+H)`$ is bounded by $`O_R(T)`$ times a fixed polynomial in $`1+r_iM_i/U`$, absorbed by increasing $`L`$. The dyadic sums each cost $`O((U/r_i)^{1/2+1/T})`$ after omitting the outside divisor factors. Since $`\sum_{r\ {\rm supported\ on}\ P}\tau(r)/r<\infty`$, (22) gives the overall nonzero-frequency bound
```math
O_{F,\Phi}(T^C Y_0^2 U).               \tag{23}
```
The exponent $`C`$ is fixed independently of the shortening exponent $`B_0`$. First choose $`D`$ large enough to handle both tails in §5, then $`B_0>C+2D+2`$ in $`U=X/T^{B_0}`$. This makes (23) $`o_F(XT^2)`$. Combined with (13)–(16) this proves (6) and (3).

## 7. Which twists carry the mean?

There is a quantitative consequence for actual central derivatives. For every fixed $`r,t>0`$,
```math
\mathbb E_X\big[ |L'_{A,d}(1)|^r |L'_{B,d}(1)|^t\big]
                          \ll_{r,t} T^{(r(r+1)+t(t+1))/2}.         \tag{24}
```
To see this, at the cutoff $`L`$ in (11) take $`v=1/L`$ and use the upper bound for the derivative obtained by multiplying the shifted bound by $`L\exp(O(T/L))`$. Indeed the odd completed function divided by the displacement from one is increasing on the positive real axis by its paired zeros under RH. A higher-order central zero gives derivative zero. Removing the completion costs at most the indicated exponential factor. Apply the block proof of (9) at the real arguments, now multiplying the two prime polynomials by $`r,t`$. The log model mean at each cutoff is
```math
\left(\frac{r(r-1)}2+\frac{t(t-1)}2\right)\log L
                                                    +O_{r,t}(1),
```
by the same square, variance and cross terms at zero imaginary argument. Including $`L^{r+t}`$ gives the power in (24), bounded by the same power of $`T`$. The first bad block is discarded as before using (8) at $`u=1/T`$ and the derivative bound there. This proves (24).

Both derivatives are nonnegative by RH and positivity to the right of the center. Under the probability proportional to $`F L'_{A,d}(1)L'_{B,d}(1)`$ for a nonnegative fixed test with $`\nu(F)>0`$, we therefore have, simultaneously,
```math
L'_{A,d}(1)=T^{3/2+o_{\mathbb P}(1)},\qquad
          L'_{B,d}(1)=T^{3/2+o_{\mathbb P}(1)}.                   \tag{25}
```
For example, insert the powers $`r=1\pm h,\ t=1`$ in (24) and divide by (6). The normalized $`h`$-th and negative $`h`$-th moments of $`L'_{A,d}(1)/T^{3/2}`$ under this probability are $`O_{h,F}(T^{h^2/2})`$ for $`0<h<1`$. Markov's inequality and then the same argument for $`B`$ give (25). The probability assigns zero mass to vanishing derivatives. Taking $`F=1`$, (6) and the resulting upper cutoff $`T^{3+o(1)}`$ on the product show that simultaneous simple zeros occur with ordinary family probability at least $`T^{-1-o(1)}`$. Since $`\Phi`$ is bounded this also gives at least $`X T^{-1-o(1)}`$ such squarefree $`d`$ in $`(X,2X)`$. This is a lower bound, without a positive proportion assertion.

## 8. Arithmetic comparison and checks

For (4) assume finiteness of the rational Tate–Shafarevich groups involved, equality of the analytic and arithmetic ranks on the rational curves, and the rational rank-zero and rank-one leading formulas as in [`twists.md`](twists.md). Use the quadratic isogeny comparison of §7 of [`incidence-character-derivative.md`](incidence-character-derivative.md) and §5 of [`incidence-character-overlap.md`](incidence-character-overlap.md). With these hypotheses finiteness ascends to the quadratic field by the sum isogeny. For $`J=A`$ or $`J=A_d`$ put $`J'=J^{(101)}`$ and write
```math
W(J/F)=\operatorname{Reg}(J/F)
             \#\operatorname{Sha}(J/F)/\#J(F)_{\rm tors}^2.
```
Use the full logarithmic $`x`$-height over the field, scaled by the field degree relative to absolute height. The isogeny comparison gives
```math
W(J/K)=2^{\Delta}W(J/\mathbb Q)W(J'/\mathbb Q),
```
where $`\Delta`$ is the sum of local binary norm codimensions. We give the local factors explicitly.

Write $`J=A^{(D_0)}`$ with $`D_0=1`$ or $`-d`$. Both $`D_0`$ and $`101D_0`$ are 1 modulo 4. At two the substitution $`y=y'+x`$ gives even Weierstrass coefficients with $`a_2=-27D_0-1`$ divisible by four, $`a_4=170D_0^2`$ and $`v_2(b_8)=2`$. This gives type III with two components by Tate's algorithm, also after unramified extension and with $`101D_0`$ in place of $`D_0`$. At $`5,7,17`$ the type is multiplicative $`I_2`$ with component number two, unchanged under unramified twists. At every odd prime of $`D_0`$ the new type is $`I_0^*`$ with four rational components in the component group by full rational two-torsion and the split residual cubic. This holds also at 3 when it divides $`d`$. At 101 the first curve has good reduction and the second has this same $`I_0^*`$ type.

The field $`K`$ is inert at $`2,7`$, split at $`5,17`$, and ramified at 101. Let $`j`$ be the number of inert primes dividing $`D_0`$. At unramified nonsplit primes the norm is onto the identity component by the finite-field norm and the trace on formal quotients. On the indicated constant component groups it is doubling. Thus $`2,7`$ contribute one each and the moving inert primes contribute two each. At 101 the norm reduces to doubling on good reduction and the formal kernel is uniquely two-divisible, giving codimension two. The real place splits. We obtain
```math
\Delta=4+2j,\qquad
        \frac{\prod_{v<\infty} c_v(J/K)}
         {\prod_p c_p(J)\prod_p c_p(J')}=2^{-4-2j}.
```
For the latter equality each inert old bad prime loses a factor two, each inert moving prime loses four and 101 loses four. The minimal differential remains minimal over $`K`$, since the only ramified prime is good. The full period over $`K`$, including the discriminant factor, is $`(\Omega_J^+)^2/\sqrt{101}`$, equal to $`\Omega_J^+\Omega_{J'}^+`$ by positive twist scaling on the explicit minimal models. Consequently
```math
\mathcal B(J/K)
                         =\mathcal B(J/\mathbb Q)\mathcal B(J'/\mathbb Q).
```
For $`J=A_d`$ the two ranks are positive odd. Their sum is two precisely at simultaneous simple zeros, and the low-rank leading formulas then identify (1) with $`\mathcal B(J/K)`$. At all other indices (1) vanishes. For $`J=A`$ use $`L(B,1)=\mathcal B(B/\mathbb Q)`$. Equation (4) follows exactly.

The companion [`incidence-character-mixed-check.py`](../checks/incidence-character-mixed-check.py) verifies the sign symbol and the auxiliary central nonvanishing with integer bounds. For the latter it computes the coefficients through $`24000`$ by finite point counts and Hecke recurrences and uses
```math
L(B,1)=2\sum_{n\ge1}a_n(B)q^n/n,\qquad
                           q=\exp(-2\pi/(101\sqrt{19040})).
```
This is the even functional-equation formula by splitting the Mellin integral at the fixed point. Machin's formula and alternating arctangent bounds, integer square root and alternating exponential bounds enclose $`q`$ with denominator $`10^{18}`$. Round outward at each power and signed summand. The remaining absolute tail is at most $`4 q^{24001}/(1-q)`$ by $`|a_n(B)|\le\sqrt n\,\tau(n)\le2n`$. The script returns the interval stated at the start. It also checks 30 local sign laws and 360 prime-power Gauss identities exactly by reduction at primitive roots of unity. These checks do not verify the RH or low-rank hypotheses.

The completed arithmetic mean (4) concerns twists of one fixed field whose rational constituents have odd sign. It does not evaluate the remaining four-prime sum (17) of the edge note, whose rational twists have even sign. The separate equality of the arithmetic mean in (4) to one, or an independent proof of the rational coefficient on $`A`$, remains open.
