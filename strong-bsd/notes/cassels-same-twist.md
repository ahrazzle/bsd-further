# The twist and its own quadratic field in one real average

Proof attempt. The count in §1 applies to arbitrary mod-two image, including curves with rational two-torsion. It does not require finiteness of Sha. The average uses the actual twist of the central value also in the finite Selmer test. It needs the progression estimate of [`progression.md`](progression.md), plus the rank-zero and rank-one formulas for analytic ranks zero and one as in [`cassels-divisors.md`](cassels-divisors.md). It uses neither a prime-twist estimate nor a distribution theorem for higher pairings. All arguments and cited local paper inputs still need independent review.

## 1. The count, including rational torsion

Let $`A/\mathbb Q`$ be an elliptic curve and $`n>1`$ squarefree, $`n\equiv1\bmod H`$ with $`24N_A\mid H`$. Put $`K=\mathbb Q(\sqrt n)`$, $`B=A_n`$, $`M=A[2]`$, $`u=\#A(\mathbb Q)[2]`$, and
```math
k(n)=\sum_{p\mid n}\dim_{\mathbb F_2} A(\mathbb F_p)[2],
 \qquad
       \bar S_h(E/F)=
            \frac{\#\operatorname{Sel}_h(E/F)}{\#E(F)[h]}
            =h^{\operatorname{rank}E(F)}\#\mathrm{Ш}(E/F)[h].
```
Use $`\bar S_1=1`$ and suppress $`\mathbb Q`$ in the notation. Put $`V_i(E)=2^{i-1}\operatorname{Sel}_{2^i}(E)`$ inside the ordinary two-Selmer group by coefficient multiplication. Write $`B_{i,E}`$ for the pairing of [`cassels-higher.md`](cassels-higher.md) §1, on the full preimage of $`\mathrm{Ш}(E)[2]\cap 2^{i-1}\mathrm{Ш}(E)`$. The preimage formula holds also with rational two-torsion: the rational point quotients modulo $`2^i`$ map onto those modulo two, and the image on Sha is that intersection. The arguments for alternation and the radical use only the pairing modulo divisibles.

For $`N\ge1`$ put $`j=1+v_2(N)`$ and write
```math
U_j=V_j(A)\cap V_j(B),\qquad
 C_j=\operatorname{rad}\big((B_{j,A}+B_{j,B})|_{U_j}\big).
```
The identifications use $`B[2]=M`$. I obtain the formula
```math
\boxed{\displaystyle
       \frac{\bar S_{2N}(A/K)}
                  {\bar S_N(A)\bar S_N(B)}
           =\frac{2^{k(n)}}{u^2}\,|U_j|\,|C_j| .}                  \tag{1}
```
In the three-cycle case with full mod-two image this reduces to (1) of [`cassels-quadratic.md`](cassels-quadratic.md). There is no rational two-torsion over either field there and odd torsion splits by the two traces.

## 2. Two isogenies and the local conditions

Let $`D=A\times B`$ and $`R=\operatorname{Res}_{K/\mathbb Q}A_K`$. Write $`f:D\to R`$ for addition after identification over $`K`$, and $`g:R\to D`$ for trace and anti-trace. Over the algebraic closure the block matrix for each map is the sum-and-difference matrix. Both composites are 2 and the maps are dual for the product principal polarizations. The two kernels identify with the common $`M`$, by the diagonal embedding on the two geometric factors. In particular $`R(\mathbb Q)[g]\subset fD(\mathbb Q)`$: for $`T\in A(\mathbb Q)[2]`$ use $`(T,0)`$.

In $`H^1(F,M)`$ over any local or global field $`F`$, the image of the connecting map for $`f`$ is the intersection of the two Kummer images for $`A,B`$. Indeed exactness describes it by vanishing in $`H^1(F,D)`$ under the diagonal inclusion of $`M`$. For $`g`$ the image is their sum. To see this, choose halves of the two coordinates of a point of $`D(F)`$, then apply $`f`$ to the pair of halves. This is a preimage by $`g`$ and its Kummer cocycle is the sum of the two cocycles under the identification of $`R[g]`$ with $`M`$. Thus the global isogeny Selmer groups $`\operatorname{Sel}_f(D)`$ and $`\operatorname{Sel}_g(R)`$ have respectively the local intersections and the local sums as conditions. The former group is $`U_1`$.

Off $`n`$ the local Kummer images agree by splitting or good odd unramifiedness. At each $`p\mid n`$ the images are transverse. A common class comes from a norm under the ramified quadratic extension by the matching-halves argument of [`double-theta.md`](double-theta.md) §1; the norm reduces to a double and the formal kernel is uniquely 2-divisible. The dimensions of the local Kummer groups equal $`\dim A(\mathbb F_p)[2]`$ since the original good two-torsion is unramified and the local point groups at an odd prime have an open pro-$`p`$ subgroup. By local duality these are complementary maximal isotropic subspaces. The two isogeny Selmer groups therefore differ by passing from zero to full conditions on $`n`$. Poitou–Tate for the self-dual conditions elsewhere gives a self-annihilating localization image of the relaxed group in $`\bigoplus_{p\mid n} H^1(\mathbb Q_p,M)`$, with kernel the strict group. Consequently
```math
\#\operatorname{Sel}_g(R)=2^{k(n)}|U_1| .             \tag{2}
```
No vanishing of global invariants is necessary for this comparison of the local images.

Write $`a=\#(R(\mathbb Q)/fD(\mathbb Q))`$ and $`b=\#(D(\mathbb Q)/gR(\mathbb Q))`$. Since $`R(\mathbb Q)[g]\subset fD(\mathbb Q)`$, applying $`g`$ identifies the first quotient with $`gR(\mathbb Q)/2D(\mathbb Q)`$. Hence
```math
ab=2^{r_D}u^2,\qquad
                r_D=\operatorname{rank}A(K).
                                                                    \tag{3}
```
Indeed $`D`$ and $`R`$ have the same rank and $`D(\mathbb Q)[2]`$ consists of two copies of $`A(\mathbb Q)[2]`$. This accounts for the square in (1).

## 3. The finite group calculation

Let $`P=\mathrm{Ш}(D)[2^\infty]`$, $`L=\mathrm{Ш}(R)[2^\infty]=\mathrm{Ш}(A/K)[2^\infty]`$ and use $`f,g`$ also on these groups. Put $`N_0=\ker f`$. The isogeny Kummer sequences give
```math
|N_0|=|U_1|/a,\qquad |\ker g|=2^{k(n)}|U_1|/b .
```
The surjection $`U_1\to N_0`$ is the pair of projections to the two Sha groups, with kernel the intersection of the two rational Kummer images, of order $`a`$. By adjunction
$`{\rm im}\,g=N_0^\perp`$ in $`P`$, since the two maps surject on the divisible parts by their composite identities and the finite quotient pairings are perfect.

Put $`h=2^{j-1}`$. The image of $`L[2h]`$ under $`g`$ is exactly the subgroup of $`N_0^\perp`$ consisting of $`x`$ with $`hx\in N_0`$, by $`fg=2`$. The kernel of this map is all of $`\ker g`$. The annihilator of $`P[h]`$ in $`P`$ is $`hP`$, again using the finite quotient and divisibility. Thus
```math
\frac{|L[2h]|}{|P[h]|}
   =\frac{|\ker g|}{|N_0|}\,
          |N_0\cap hP|\ |N_0\cap hN_0^\perp| .                    \tag{4}
```
Indeed the kernel of multiplication by $`h`$ on $`N_0^\perp`$ has order $`|P[h]|\cdot |N_0\cap hP|/|N_0|`$ by restriction of characters to $`N_0`$.

The preimage in $`U_1`$ of the first intersection in (4) is $`U_j`$. For an element there choose an $`h`$-division in $`P`$. It can be made orthogonal to $`N_0`$ precisely when it pairs trivially against $`N_0\cap hP`$, since the possible adjustments by $`P[h]`$ give all characters killing that intersection. This is the test defining $`C_j`$, so the second intersection has preimage $`C_j`$. Their sizes are $`|U_j|/a,|C_j|/a`$. Inserting these in (4) gives
```math
|L[2h]|/|P[h]|=2^{k(n)}|U_j|\,|C_j|/(ab).
```
On odd-primary parts $`f,g`$ are isomorphisms up to multiplication by two. The normalized Selmer counts supply the remaining rank factor $`2^{r_D}`$ by Kummer exactness. Equation (3) proves (1).

## 4. Twists with a shared two-Selmer class

Assume now the original algebraic and analytic ranks agree at $`r\ge1`$. Write $`e=r\bmod2`$, and use the nonnegative weights $`v(n)`$, support in $`Y<n<2Y`$, tests $`\Phi,w`$ and progression $`n\equiv1\bmod H`$ of [`cassels-divisors.md`](cassels-divisors.md) §1, including (1) there. These definitions work unchanged for any mod-two image. We need
```math
\sum_{n:\ U_1\ne0} v(n)
                         \ll (\log Y)^{-1/8+o(1)} .               \tag{5}
```
Here $`U_1\ne0`$ means the intersection contains a nonzero class.

Fix $`0\ne x\in\operatorname{Sel}_2(A)`$. Its restriction over the two-division field is a nonzero homomorphism to $`M`$ since $`H^1(G,M)=0`$ for all $`G\le S_3`$. For an order-two subgroup the norm kernel and the image of $`g-1`$ coincide, and for a subgroup containing the normal order-three subgroup use its zero invariants. A nonzero translation in the resulting affine Galois group detects $`x`$ locally at every good prime of that Frobenius class. Indeed its linear part is 1, and the nonzero translation is its unramified evaluation. By transversality no such prime can divide $`n`$ if $`x\in U_1`$.

One can choose a detecting set $`\mathcal Q_x`$ of density exactly $`1/8`$, a union of fixed Chebotarev classes away from $`H`$. Here are the sizes. For full or cyclic order-three image the translations are the entire plane by irreducibility, and the nonzero orbit gives density $`1/8`$ or $`1/4`$, respectively. For order-two image choose a nonzero fixed translation in the stable image, which has size 2 or 4. It is a singleton conjugacy class of density $`1/4`$ or $`1/8`$. For trivial image the singleton has density $`1/2`$ or $`1/4`$. Thin a larger class by an independent cyclotomic restriction at a fresh prime congruent to 1 modulo four. The new cyclotomic field is disjoint by total ramification there. No dependence on $`Y`$ occurs.

For squarefree $`l`$ supported in $`\mathcal Q_x`$ use
```math
\theta_p(s)=\frac{b_p/p}{D_p(s)},\qquad
   \theta_l(s)=\prod_{p\mid l}\theta_p(s)
```
in the notation of the divisors note §2. At zero $`0<\theta_p<1,\ \theta_p=1/p+O(1/p^2)`$, and $`|\theta'_p(0)|\ll(\log p)/p^2`$. With $`M_1`$ from that note, the progression estimate for $`l\mid n`$ gives
```math
\sum_{l\mid n} v(n)
     =\frac1{\Omega_A}\mathscr R_e\!\left(M_1(s)\theta_l(s)\right)
                 +O_\epsilon(Y^{-1/6+\epsilon}l^{1/3})             \tag{6}
```
for $`l\le Y^{1/10}`$, with $`l`$ fixed in the sum over $`n`$.

For clarity here is a direct upper sieve using (6). Put $`z=Y^{1/32}`$, restrict sieve indices to squarefree products from $`\mathcal Q_x`$ of total size at most $`z`$, and set
```math
g_p=\theta_p/(1-\theta_p),\quad
     g_l=\prod_{p\mid l}g_p,\qquad G(z)=\sum_{l\le z}g_l.
```
Then $`G(z)\ge(\log z)^{1/8+o(1)}`$. For instance extend the product first over all primes of $`\mathcal Q_x`$ up to $`z^\eta`$, with fixed small $`\eta>0`$. The total mass is $`(\log z)^{1/8+o(1)}`$ by Chebotarev and partial summation. The mean logarithm of the resulting product is $`\sum_{p\le z^\eta,\ p\in\mathcal Q_x}\theta_p\log p\le 2\eta\log z`$ for large $`z`$. Markov's inequality retains a fixed positive fraction below $`z`$.

Choose $`\lambda_l`$ by $`\sum_{l\mid a}\theta_a\lambda_a=\mu(l)g_l/G(z)`$ on the finite sieve set, the sum here over $`a`$. Inversion yields $`\lambda_1=1,\ |\lambda_l|\le1`$. Indeed for the latter bound one uses $`\prod_{p\mid l}(1+g_p)=g_l/\theta_l`$ and includes in $`G(z)`$ the products of every divisor of $`l`$ with the admissible indices at most $`z/l`$ coprime to $`l`$. Also
```math
\sum_{a,b}\lambda_a\lambda_b\theta_{[a,b]}=\frac1{G(z)}
```
by expanding $`1/\theta_{(a,b)}=\sum_{l\mid(a,b)}1/g_l`$ and completing squares. Here $`[a,b]`$ denotes the least common multiple.

The nonnegative square $`(\sum_{a\mid n}\lambda_a)^2`$ majorizes the indicator of no prime from $`\mathcal Q_x`$ dividing $`n`$. Sum against $`v(n)`$. The errors of (6) cost $`O_\epsilon(Y^{-1/6+\epsilon}z^{8/3})`$, a power saving. The terms from $`M_1(0)`$ and $`M_1'(0)`$ use the displayed quadratic form. The derivative of the local product, present for odd rank, costs at most a constant times
```math
\frac1{\log Y}\sum_{a,b}|\theta'_{[a,b]}(0)|
   \ll \frac1{\log Y}
         \prod_{\substack{p\le z\\p\in\mathcal Q_x}}(1+3\theta_p)
            \sum_{p\in\mathcal Q_x}3|\theta'_p(0)|
   \ll (\log Y)^{-5/8+o(1)} .
```
This uses three choices for membership of a prime in a pair with nonempty union. The sieve therefore gives the bound in (5) for this $`x`$. Take the union over the fixed finite list of nonzero classes. This proves (5).

## 5. A single arithmetic sum

Choose $`0<\gamma<1/8`$ and $`T=\gamma\log\log Y`$. For **any** positive integer $`N`$ let
```math
b_N(n)=\frac{2^{k(n)}}{u^2}
                     \frac{\bar S_N(A_n)}{\bar S_{2N}(A/K)} .
```
Use the local sign polynomial coefficients $`f_{n,1}`$ of the divisors note, so no primes of $`n`$ outside $`H`$ are deleted. Define
```math
\mathcal T_N(n)=
      \sum_l f_{n,1}(l)
       \sum_{P,Q\in A(\mathbb Q)}
        w\left(\frac{\log l+\pi h(P)/N^2+\pi h(Q)}T\right),\qquad
  \mathcal B_N(Y)=\frac1{P_A}\sum_n v(n)b_N(n)\mathcal T_N(n).      \tag{7}
```
The height $`h`$ is the full logarithmic $`x`$-height. This finite expression uses the twist $`A_n`$ and the field $`K=\mathbb Q(\sqrt n)`$ belonging to that **same index**. It makes no use of an auxiliary family with prescribed Frobenius on two-torsion.

Write $`H_N=\#\mathrm{Ш}(A)[N]`$ and $`t=\#A(\mathbb Q)_{\rm tors}`$. Under the inputs in the introduction, uniformly in $`N`$,
```math
\boxed{\displaystyle
         \mathcal B_N(Y)=
           \frac1{H_N}\left(\frac{C_A t^2}{\Omega_A R_A P_A}
                     +O_J(T^{-J})\right)
                        \qquad\text{for every fixed }J>0 .}       \tag{8}
```
In particular the arithmetic finite test $`\mathcal B_N(Y)`$ tends to one along any cofinal divisibility sequence $`N`$, for example factorials, **if and only if** Sha is finite and strong BSD holds for the original curve, given rank equality and these inputs. There is no assertion of an independent limit of one.

Indeed (1) gives
```math
N^r H_N\, b_N(n)=\frac1{|U_j|\,|C_j|}.
```
The latter is at most 1 and equals 1 whenever $`U_1=0`$, simultaneously for all $`j`$. The test $`N^{-r}|\mathcal T_N(n)|\ll_\epsilon T^r e^{(1+\epsilon)T}`$ by the height lattice count and the divisor bound on the multiplicative coefficients. Hence in $`H_N\mathcal B_N`$ replacing the displayed reciprocal by 1 costs
```math
O_\epsilon(T^r e^{(1+\epsilon)T}
                                      (\log Y)^{-1/8+o(1)})
                       =O_J(T^{-J})
```
by (5), taking $`\epsilon`$ small. This is why the smaller width $`T`$ was chosen.

For the remaining expression use (3) of the divisors note with $`d=1`$. Its total progression error after the height count and removal of $`N^r`$ is $`O_\epsilon(T^rY^{-1/6+\epsilon}e^{(7/3+\epsilon)T})`$. The Mellin calculation in §§3–4 there now gives the main term of (8). The extra derivative terms are $`O((1+T)/\log Y)`$ at this width and the smooth flat cutoff gives all the other inverse powers of $`T`$. The Gaussian estimate is uniform in $`N`$ since the dual frequency in the rescaled direction grows by $`N`$. This proves (8). If Sha is infinite then $`H_N\to\infty`$ along the indicated nested levels, since the group is torsion and each level is finite.

In fact the entire exceptional contribution of the surviving original classes in (7) is bounded by (5) and the short width. That part cannot supply the constant in (8). The normalized count outside the exceptional set carries the unknown factor $`H_N`$ exactly, by the isogeny calculation. This identifies what remains to be explained arithmetically.
