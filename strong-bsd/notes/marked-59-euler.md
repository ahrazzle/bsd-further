# Integral Frobenius matrices and a Dirichlet series of rational torsion norms

Keep $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, the ordered free basis $`P_1=(1,12),P_2=(8,12)`$ modulo torsion, and $`H,R_E=\det H,\Omega_E`$ in the full abscissa and full real period conventions of [`marked-59-norm.md`](marked-59-norm.md). Set
```math
S=\{2,3,5,7,11,17\},\qquad
      h_q=\#E(\mathbb F_q)=q+1-a_q \quad(q\notin S).
```
We give a Dirichlet series made from **one finite choice of torsion norms at each integer**, with no intervening limit in the torsion order. Its real evaluation has double-pole coefficient $`-R_E/L''(E,1)`$ at zero. The finite evaluations give the actual integral tame determinant at 11, even when some $`11\mid h_q`$. We include a version using just one conductor at each integer and a version with the exact inverse local $`L`$-factors.

There are two distinct assertions. The finite arithmetic lift uses the point lattice and the norms of [`marked-59-norm.md`](marked-59-norm.md). The analytic continuation is a Dirichlet series calculation with controlled errors. It does not independently evaluate the resulting Laurent coefficient. We need no Riemann hypothesis, ordinary convergence of an Euler product at the center, or equality between tame determinants and modular symbols. We state the consequence of the proposed tame comparison separately.

## 1. Integral matrices with the prescribed characteristic polynomials

Identify the free point lattice with $`\Lambda=\mathbb Z^2`$ via $`v\mapsto P(v)=\sum_i v_iP_i`$. For every squarefree $`M`$ supported outside $`S`$, put $`h_M=\prod_{q\mid M}h_q`$ and
```math
L_M=\{v\in\Lambda:P(v)\equiv O\bmod q\ (q\mid M)\}.
```
There is a product of integral matrices
```math
B=\prod_{q\mid M}(1-F_q),\qquad
            \det(X-F_q)=X^2-a_q X+q,
               \qquad B\Lambda\subset L_M,\quad \det B=h_M.         \tag{1}
```
The factors are chosen successively in a specified prime order. They depend on the preceding sublattice. They realize the Frobenius polynomials on an auxiliary rank-two integral lattice. No Galois action on $`E(\mathbb Q)`$ with these polynomials is asserted.

Indeed suppose $`B_0`$ is the preceding product, initially the identity. Write $`d\mid e`$ for the elementary divisors of $`E(\mathbb F_q)`$, so $`de=h_q`$. The full $`d`$-torsion is rational over the finite field, hence $`d\mid q-1`$ by the Weil pairing. Here $`q\nmid d`$, also clear from $`d^2\le h_q<q^2`$. Thus $`d\mid t=2-a_q=h_q-(q-1)`$. The image of
```math
v\longmapsto P(B_0v)\bmod q
```
has elementary divisors $`d'\mid e'`$ with $`d'\mid d,\ e'\mid e`$. This follows prime by prime from the subgroup structure of two cyclic factors. Take $`C\in\operatorname{GL}_2(\mathbb Z)`$ with the kernel of this map equal to $`C\operatorname{diag}(d',e')\Lambda`$. Put
```math
1-F_q=C\begin{pmatrix}t&-d\\ e&0\end{pmatrix}C^{-1}.
```
The image of this matrix is $`C\operatorname{diag}(d,e)\Lambda`$. Its determinant is $`h_q`$ and trace $`t`$, giving (1) after the update $`B_0\mapsto B_0(1-F_q)`$. The earlier conditions persist under right multiplication by integral matrices.

This construction is intentionally order-dependent. In fact a commuting rational family with even the two characteristic polynomials at $`13,29`$ is impossible. The traces are $`-2,-6`$, and the two discriminants $`-48,-80`$ have different square classes. The centralizer over $`\mathbb Q`$ of the first matrix is its quadratic field, which cannot contain the other field.

For computation use a column Hermite basis $`B_M`$ of the final lattice, with positive determinant and both column lengths $`O(h_M)`$. Take $`B_1=1`$ in matrix notation. Relative to an oriented basis $`U`$ of the full kernel $`L_M`$ one has $`B_M=U C_M`$ with
```math
\det C_M=I_M=h_M/\det U .
```
In particular a determinant of the reduced torus entries at these columns absorbs the entire index in [`tame-border.md`](tame-border.md) (1). This change requires no division by that index in an augmentation quotient.

## 2. A finite choice with controlled real error

For $`j\ge1`$ put
```math
M=M(j)=\prod_{\substack{q\mid j\\q\notin S}}q,\qquad
       M_1=M_1(j)=\prod_{\substack{q\parallel j\\q\notin S}}q .
```
Let $`t_j`$ be the prime-to-11 part of $`2M h_M`$. Take $`n=n_j`$ to be the least integer $`>j^{10}`$ satisfying
```math
n\equiv1\bmod t_j,\qquad n\equiv2\bmod11,
                 \qquad k=k_j=n^2-1.
```
Then $`n`$ is odd and prime to $`M h_M`$, and $`k`$ is a unit at 11. We have $`h_M\le M^2`$ by Hasse, hence $`n\le j^{10}+22j^3`$. The polynomial size in $`j`$ is a bound on the index of the norm. Computing all the rational numbers could still require very large integers.

For each $`D\mid M`$, take the two columns of $`B_D`$, and denote the corresponding points by $`Q_b`$, $`b=1,2`$. This use of $`D`$ denotes the actual conductor of the columns. At entry $`(a,b)`$ take the median of the three positive rational values
```math
|V_T(P_a,Q_b;n)|,\qquad
                    T\in E[2](\mathbb Q)\setminus\{O\},
```
with $`V_T`$ defined by (2) of [`marked-59-norm.md`](marked-59-norm.md). Write $`V_{ab}(j,D)`$ for the result and $`\mathfrak D(j,D)`$ for its integral multiplicative determinant,
```math
V_{11}(j,D)\odot V_{22}(j,D)
                  -V_{12}(j,D)\odot V_{21}(j,D).
```
Here $`\odot`$ is the symmetric tensor product with the convention of §4 of that note, and signs are immaterial. Both the choice of $`n`$ and the median use only rational data.

Let $`\ell^{(2)}(x\odot y)=\log|x|\log|y|`$ and
```math
b(j,D)=\frac{\ell^{(2)}(\mathfrak D(j,D))}{4 k_j^2}.
```
Then uniformly in $`D\mid M`$ and in all the choices of (1),
```math
b(j,D)=h_D R_E+O_E(j^{-14}).                 \tag{2}
```
We give the details, since the real selection here is different from the equidistribution choice of [`marked-59-norm.md`](marked-59-norm.md) §2.

For an entry $`P=P_a,\ Q=Q_b`$, let $`G`$ be the elliptic mean-zero Green function, $`U_\pm=P\pm(Q+T)`$, $`g_T=G(U_-)-G(U_+)`$, $`g_{n,T}=G(nU_-)-G(nU_+)`$. For all three $`T`$ one has $`|g_T|\ll_E 1+h_D^2`$. Indeed the canonical heights of $`U_\pm`$ are $`O_E(1+h_D^2)`$ by the column length bound. Their finite Néron functions are nonnegative at good primes and uniformly bounded below at the finitely many bad ones. Thus the Archimedean functions are bounded above by a constant plus half the full height and bounded below by compactness away from their positive singularity.

There is an absolute bound depending only on $`E`$ such that at most one $`T`$ makes $`g_{n,T}`$ larger than that bound, and at most one makes it smaller than the negative of the bound. In fact for a fixed sign the three arguments $`n(P\pm Q)\pm T`$ differ by nonzero two-torsion, so at most one lies in a fixed sufficiently small disk about $`O`$. The Green function is bounded below everywhere and above outside that disk. Therefore by (3) of the norm note the median satisfies
```math
-\frac{\log V_{ab}(j,D)}{2k_j}
                     =H(P_a,Q_b)+O_E((1+h_D^2)/k_j).
```
This uses the monotonicity of the logarithm. Both extreme errors can occur on different translates, which is why a median is useful. No separation of $`nP_a`$ from torsion is required. Since $`h_D\le j^2`$ and $`k_j\ge j^{20}`$, the entrywise error is $`O_E(j^{-16})`$. The main matrix is $`H B_D`$, with entries $`O_E(j^2)`$. Taking its determinant proves (2).

The same positive rationals have a period-area expression for each fixed $`j,D`$ by (4) of [`marked-59-norm.md`](marked-59-norm.md), with the translate realizing the median. The approximation in (2) uses their ordinary real logarithms directly.

## 3. Finite evaluations

Write $`J_D`$ for the augmentation ideal of the group ring over $`\mathbb Z_{11}`$ of the 11-primary quotient of the units modulo $`D`$. Use $`\delta_D^{(2)}`$ of [`marked-59-norm.md`](marked-59-norm.md) §4, so that
```math
\delta_D^{(2)}(x\odot y)
                       =([x]-1)([y]-1)\bmod J_D^3.
```
The norm entries for this conductor are units at $`D`$. For each translate the reductions before killing signs agree up to sign, by (6) there. The median therefore gives the same determinant. In the convention of [`tame-border.md`](tame-border.md) (1) we get
```math
\boxed{\displaystyle
                    \delta_D^{(2)}\mathfrak D(j,D)= k_j^2 R_D .}     \tag{3}
```
Indeed changing columns from the full strict basis to $`B_D`$ multiplies the determinant by $`\det C_D=I_D`$, by bilinearity of the normalized Poincaré lifts up to sign. This proves (3) integrally even if 11 divides $`h_D`$. For $`D=1`$ the target is zero.

There are two ways to use the collection in (3). The first uses just the full conductor $`M(j)`$. The second forms the signed sum over $`D=M/d'`$ for $`d'\mid M_1`$ with signs $`\mu(d')`$. For this second evaluation take the direct sum of the integral tensors, one at each indicated conductor. Let $`\iota_D^M`$ denote the map on augmentation quotients from including the unit-group factors at $`D`$, using identity in the other prime coordinates. The signed evaluation of (3) is exactly
```math
k_j^2\sum_{d'\mid M_1}\mu(d')\iota_{M/d'}^M R_{M/d'}.     \tag{4}
```
In particular under the proposed comparison of [`tame-border.md`](tame-border.md) (2), and only with its hypotheses, (4) becomes
```math
\frac{4 k_j^2(-1)^{\omega(M)}}{c_{11}}
                     \sum_{d'\mid M_1}\iota_{M/d'}^M A_{M/d'} .     \tag{5}
```
The signs cancel since $`M`$ is squarefree. The conventions here use the connected real period for the $`A_D`$. The inclusion in (4)–(5) is the stated coordinate map. A rational entry for a smaller conductor is tested only at its own conductor before inclusion. We make no assertion that its reductions at the missing primes are trivial. The rational normalizations in the next section apply to the real evaluation only.

## 4. Exact local inverse factors

Put $`x=q^{-s}`$. For a good prime define
```math
c(q,0)=1,\qquad
       c(q,1)=(h_q-1)/q,\qquad
       c(q,r)=h_q/q\quad(r\ge2).
```
Here $`h_q=q+1-a_q`$ also at the two omitted good primes 3 and 11. For a bad prime put $`c(q,0)=1,\ c(q,r)=1-a_q/q`$ for $`r\ge1`$. At a good prime the numerator of the single-exponent coefficient counts all points except the origin. For $`r\ge2`$ the coefficient is $`\#E(\mathbb Z/q^r)/q^r`$, by smooth lifting. At a bad prime the numerator $`q-a_q`$ counts the nonsingular points on the reduced cubic. Direct multiplication gives
```math
(1-x)\sum_{r\ge0} c(q,r)x^r
           =\begin{cases}
                  1-a_q x/q+x^2/q & q\nmid N,\\
                  1-a_q x/q & q\mid N .
             \end{cases}                                            \tag{6}
```
These are the exact inverse $`L_q(E,1+s)`$ factors. Here are all the omitted primes explicitly. The entries $`a_q`$ use the additive factor at 2, nonsplit multiplicative reduction at $`5,7,17`$, and ordinary point counts at the two other primes.

| $`q`$ | $`a_q`$ | $`c(q,1)`$ | $`c(q,r)`$, $`r\ge 2`$ | $`L_q(E,1)^{-1}`$ |
|---|---:|---:|---:|---:|
| 2 | 0 | 1 | 1 | 1 |
| 3 | 0 | 1 | $`4/3`$ | $`4/3`$ |
| 5 | $`-1`$ | $`6/5`$ | $`6/5`$ | $`6/5`$ |
| 7 | $`-1`$ | $`8/7`$ | $`8/7`$ | $`8/7`$ |
| 11 | $`-4`$ | $`15/11`$ | $`16/11`$ | $`16/11`$ |
| 17 | $`-1`$ | $`18/17`$ | $`18/17`$ | $`18/17`$ |

Write
```math
g_S(j)=\prod_{q\in S} c(q,v_q(j)),\qquad
   c_j=\prod_q c(q,v_q(j)),\qquad
   b_j=\frac{g_S(j)}{M(j)}
              \sum_{d'\mid M_1(j)}\mu(d') b(j,M(j)/d').
```
Then
```math
b_j=R_E c_j+O_E(j^{-14}),\qquad
        \sum_{a\mid j}\frac{a_a(f)}{a} c_{j/a}=1 .                 \tag{7}
```
The first equality follows from (2) since $`\sum_{d'\mid M_1}\mu(d')h_{M/d'}`$ is the product of the $`h_q-1`$ at exact single exponents and the $`h_q`$ at higher exponents outside $`S`$. There are at most $`M`$ summands and $`g_S`$ is bounded. The second equality is the coefficient identity from (6). For clarity, $`a_a(f)`$ denotes the coefficient of index $`a`$ of the elliptic newform.

One consequence at every integer relates these real evaluations to the same absolute angular periods as in [`marked-59-theta.md`](marked-59-theta.md). Indeed
```math
\sum_{a\mid j}\frac{b_{j/a}}{a}
               \int_{\phi^!\gamma^+}\omega_a(3)
                   =-16\pi c_\phi R_E+O_{E,\epsilon}(j^{-1/2+\epsilon}).
                                                                        \tag{8}
```
The absolute integral is $`-16\pi c_\phi a_a(f)`$ by (1) and §1 of that note. Now use (7) and the usual coefficient bound $`a_a(f)\ll_\epsilon a^{1/2+\epsilon}`$. This comparison uses a divisor convolution and does not assert equality of a height determinant with an individual modular symbol.

## 5. Continuation and the remaining scalar

For $`\operatorname{Re}s>1`$ the Dirichlet series
```math
\mathcal Z(s)=\sum_{j\ge1} b_j j^{-s}
```
is absolutely convergent. For example $`c_j\ll_\epsilon j^\epsilon`$ by Hasse and the divisor bound. The exact factorization (6) and the first equality of (7) give
```math
\boxed{\displaystyle
           \mathcal Z(s)=R_E\frac{\zeta(s)}{L(E,1+s)}+\mathcal E(s),
                   \qquad \mathcal E\text{ holomorphic for }
                                            \operatorname{Re}s>-13 .}    \tag{9}
```
The equality continues meromorphically there by modularity. Since $`\zeta(0)=-1/2`$ and the analytic order is two, the pole at zero has order two with
```math
\boxed{\displaystyle
                \lim_{s\to0}s^2\mathcal Z(s)=-\frac{R_E}{L''(E,1)} .} \tag{10}
```
In particular if $`\mathcal B=L''(E,1)/(2\Omega_E R_E)`$ then the coefficient is $`-1/(2\Omega_E\mathcal B)`$. No parameter tending to infinity in (2) needs to be taken at a fixed $`j`$. The error from making the finite choices is holomorphic at the point of interest.

This isolates a concrete remaining problem. To get the real identity one needs to show independently that the series of these normalized logarithmic determinants has Laurent coefficient $`-1/(2\Omega_E)`$. In (9) the coefficient is obtained by inserting the height estimate and then multiplying the inverse Euler factors. It is therefore not an independent arithmetic evaluation of (10). In particular (3) and (5), which concern augmentation quotients, cannot be substituted for the real logarithms in (9).

## 6. A version with a single conductor at each integer

There is also a formula which needs only $`\mathfrak D(j,M(j))`$ at each $`j`$. Set
```math
b_j^0=\frac{b(j,M(j))}{M(j)},\qquad
       \mathcal Z_0(s)=\sum_{j\ge1}b_j^0 j^{-s},\qquad
       D_S=\prod_{q\in S}L_q(E,1)^{-1}=\frac{18432}{6545}.
```
The last equality is the product of the last column of the table, including both omitted good primes. Then
```math
\boxed{\displaystyle
                \lim_{s\to0}s^2\mathcal Z_0(s)
                               =-\frac{2 R_E}{D_S L''(E,1)} .}       \tag{11}
```
For the calculation write $`L^S,\zeta^S`$ for products with these primes omitted. The coefficients up to an $`O_E(j^{-14})`$ error are $`R_E h_{M(j)}/M(j)`$. Their series divided by $`R_E`$ is
```math
\zeta(s)\prod_{q\notin S}(1+(1-a_q)q^{-1-s})
          =\frac{\zeta(s)}{L^S(E,1+s)}
                  \frac{\zeta^S(1+s)}{\zeta^S(1+2s)}\prod_{q\notin S}G_q(s)
```
at first to the right of one, where
```math
G_q(s)=\frac{(1+(1-a_q)x/q)(1-x/q)}
                        {(1-a_q x/q+x^2/q)(1-x^2/q)},\qquad x=q^{-s}.
```
There is a simple cancellation here. Subtracting the denominator from the numerator leaves
```math
\frac{(a_q-1)x^2-a_q x^3+x^4}{q^2}.
```
By Hasse the product converges locally normally near zero, for instance on $`|s|<1/8`$, and the same argument continues it from the right. The denominators have no zero there by the Euler root bound. Also $`G_q(0)=1`$ at every retained prime. The zeta ratio tends to two and
$`L^S(E,1+s)\sim D_S L''(E,1)s^2/2`$, giving (11). The extra factor two relative to (10) before the finite correction $`D_S`$ is essential.

## 7. Finite checks

Run the companion script with cypari2.

```sh
python3 -B marked-59-euler.py
```

The two orders of $`13,19,23,29,331`$ both give strict image lattices of determinant $`90832896`$. The Hermite bases in the replay are different. The script takes the ten successive matrices of $`1-F_q`$ as certificates. It checks their trace and determinant and tests both columns at the new prime after each multiplication, then checks every reduction again after Hermite normalization. The program also checks all six omitted traces, the local signed combinations of §4, the torsion-index congruences, and the integer form of the divisor convolution
```math
\sum_{a\mid j} a_a(f)\,(j/a)c_{j/a}=j
                                     \qquad(1\le j\le4096).
```
Only the finite reduction lattices and the arithmetic coefficients are computed by this script. It does not construct the large torsion norms at all those indices or check the equality asked for after (10). The smaller torsion-norm computations are in [`marked-59-norm.py`](../checks/marked-59-norm.py).

The companion calculation is in [`marked-59-euler.py`](../checks/marked-59-euler.py).
