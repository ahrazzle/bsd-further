# Square frequencies and the constant term of the CM heights

**Research draft, 20 December 2026.** The proposed calculation isolates the square frequencies in the [transfer formula](dyadic-transfer.md). The analytic estimates are part of the argument for review. The note has no Lean verification or external review.

Keep $`N=389,\ a\ge3,\ D=2^{a-1}`$ and all the notation of [`dyadic-transfer.md`](dyadic-transfer.md). Write
```math
\lambda=\frac{20\deg\phi}{N+1}=\frac{80}{39},\qquad
  C_E=\lambda\left(\log\frac{2\sqrt N}{\pi}
                       -\gamma+\frac{B_0'(0)}{2B_0(0)}\right),
```
where $`B_0`$ is the explicit analytic function of §4 there and $`\gamma`$ is Euler's constant. Then
```math
H(R_a)=\lambda\log D+C_E+\delta_a,\qquad
                          \boxed{\ \sum_{a\ge3}|\delta_a|^2<\infty\ }. \tag{1}
```
In particular the error tends to zero. We also obtain a constant term for mixed heights and a much wider range for grouped determinants. These conclusions need no estimate of a spectral gap. The proof uses the particular square frequencies in the bounded functionals of [`dyadic-transfer.md`](dyadic-transfer.md). It does not prove decay on the entire Hilbert space.

## 1. Two Fourier projections have equal norms

Use the normalized mean square norm on each finite cover. In this section $`G`$ has the law of §1 of [`dyadic-transfer.md`](dyadic-transfer.md) at level $`4N`$, without an extra character. Write
```math
G_j(z)=G(z+j/4),\qquad
       P_rG(z)=\frac14\sum_{j=0}^3 i^{-rj}G_j(z) .
```
The projection retains Fourier indices $`r\bmod4`$. All four translates have the same law on $`\Gamma_0(32N)`$. Indeed for the translation $`t_j:z\mapsto z+j/4`$ and $`\sigma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$ there, $`t_j\sigma t_{-j}`$ is integral since $`a\equiv d\bmod4`$ and $`16\mid c`$. The new bottom row is $`c,d-cj/4`$. The second entry agrees with $`d`$ modulo eight and at every odd prime dividing $`c`$. Thus the quadratic symbol and epsilon factor agree, with identical denominator $`cz+d`$ at the translated argument.

We prove
```math
\|G\|_{\rm av}^2-\|V G\|_{\rm av}^2
              =2\|P_2G\|_{\rm av}^2=2\|P_1G\|_{\rm av}^2.         \tag{2}
```
The first equality is the defect identity of [`dyadic-transfer.md`](dyadic-transfer.md) §1. The alternating sum there is $`4(P_2G)(z/4)`$. The dilation preserves its normalized mean square by passage to a common finite cover, since its matrix is rational.

For the second equality put $`\tau=\left(\begin{smallmatrix}1&0\\8N&1\end{smallmatrix}\right)`$. Consider $`t_j\tau t_{-l}`$, whose entries are
```math
\begin{pmatrix}1+2Nj&(j-l-2Njl)/4\\
                  8N &1-2Nl\end{pmatrix}.
```
Choose $`l`$ to make this integral. In the law of $`G_j(\tau z)`$ the new denominator at $`t_lz`$ is $`8Nz+1`$. After removing its common unitary weight factor, the remaining multipliers are as follows.
```math
\begin{array}{c|c|c|c|c}
    j& l& d'=1-2Nl\bmod8 &(8N/d')&
                     \overline{v_\theta(t_j\tau t_{-l})}\\ \hline
    0&0&1&1&1\\
    1&3&3&-1&-i\\
    2&2&5&-1&-1\\
    3&1&7&1&i
 \end{array}
```
Here $`N\equiv5\bmod8`$, and $`(N/d')=(d'/N)=1`$ since $`N\equiv1\bmod4,\ d'\equiv1\bmod N`$. This applies also to negative $`d'`$. The remaining symbol is $`(2/d')`$, and the conjugate theta phase is $`\varepsilon_{d'}`$ times this symbol. Thus $`4P_2G`$ evaluated at $`\tau z`$ becomes
```math
G_0-iG_1-G_2+iG_3=4P_1G
```
after removing the common factor. Change variables on a common finite cover to get (2). In particular for every such $`G`$,
```math
\sum_{j\ge0}\|P_1 V^jG\|_{\rm av}^2
              =\sum_{j\ge0}\|P_2 V^j G\|_{\rm av}^2
                    \le\frac12\|G\|_{\rm av}^2.                    \tag{3}
```

## 2. Summing the off-diagonal

Write $`v=2^s u`$ with $`u>0`$ odd in the definition of $`\mathcal T`$ of [`dyadic-transfer.md`](dyadic-transfer.md) §2. Change variable to $`Y=4^s y`$. We have
```math
\widehat G_{4^s u^2}(y)
           =2^{-s/2}\widehat{V^sG}_{u^2}(Y),\qquad
                y^{-5/4}\,dy=2^{s/2}Y^{-5/4}\,dY.
```
Since $`u^2\equiv1\bmod4`$, we obtain
```math
\begin{split}
        \mathcal T(G)&=\sum_{s\ge0}\mathcal J_s(P_1 V^s G),\\
        \mathcal J_s(H)&=
           8\pi(-1)^{2^s}\int_0^\infty Y^{-5/4} B(Y/4^s)
              \sum_{\substack{u>0\\u\ {\rm odd}}}
                  e^{-2\pi u^2Y}\widehat H_{u^2}(Y)\,dY .
 \end{split}
```
On level $`32N`$ we have $`\|\mathcal J_s\|\ll_N 4^{-s}`$. In the strip proof of [`dyadic-transfer.md`](dyadic-transfer.md) §3 use $`|B(Y/4^s)|\le E_1(4^s\pi/(16NY))\le 16NY/(4^s\pi)`$. After taking out $`4^{-s}`$ the integrand for the squared bound is $`O_N(Y)`$ near zero, by the Gaussian sum estimate, and exponentially small at infinity. On each small dyadic strip $`(t/2,t]`$ the multiplicity is $`O_N(1/t)`$, so its norm contribution is $`O_N(\sqrt t)`$.

Minkowski's inequality and (3) give
```math
\left(\sum_{j\ge0}|\mathcal T(V^j F)|^2\right)^{1/2}
             \le 2^{-1/2}\|F\|_{\rm av}\sum_{s\ge0}\|\mathcal J_s\| .
                                                                    \tag{4}
```
For the diagonal in (4) of [`dyadic-transfer.md`](dyadic-transfer.md) the error after extracting the two main terms is $`O(1/\log D)`$. Indeed the boundary integrand after principal-part subtraction in §4 there has an integrable first derivative. Partial summation of the disk error remains valid after insertion of $`\log T`$, and the Dirichlet series bounds by partial summation allow one extra logarithm. The derivative of $`1/\zeta`$ has at most logarithmic powers of growth away from the origin by the same lower bound and the bound for $`\zeta'`$. Stirling's bounds including the logarithmic derivative retain the integrable bound $`O(|t|^{-3/2}\log^{C'}(2+|t|))`$ for a possibly larger constant $`C'`$. Near zero the subtracted function is analytic. Integrate by parts once against $`\exp(2it\log(2D\sqrt N/\pi))`$. The integral of the subtracted principal part after shifting to the left costs $`O(1/D)`$. Together with (4) and $`H(R_a)=4M(D)/\mathcal A_E`$, this proves (1).

## 3. The primitive twisted spaces

For $`b=2^e\ge16`$ and even primitive $`\eta\bmod b`$, use the law of [`dyadic-transfer.md`](dyadic-transfer.md) §5 at the final level $`bN`$, including $`\overline{\eta(d)}`$. Here the four translates $`G_j`$ are pairwise orthogonal in normalized mean square on a common cover. The pair differences of two were treated in §5.2 there. For pairs of opposite parity use $`\tau_b=\left(\begin{smallmatrix}1&0\\2bN&1\end{smallmatrix}\right)`$. Now $`t_j\tau_b t_{-j}`$ is integral with bottom row $`2bN,1-j bN/2`$. The second entry is $`1\bmod8`$ and $`1\bmod N`$, so the theta phase is one. The extra character is $`(-1)^j`$, since primitivity forces $`\eta(1+b/2)=-1`$. This proves orthogonality by the same finite-cover averaging as before. Consequently
```math
\|V G\|_{\rm av}=2^{-1/2}\|G\|_{\rm av}.
```
The common dilation $`z\mapsto z/4`$ again preserves normalized mean squares.

Return to (12) of [`dyadic-transfer.md`](dyadic-transfer.md), with $`m=\log_2(2D/b),\ j_0=\lceil\log_4(4b)\rceil`$. Assume $`b^2\le2D`$, so $`m\ge j_0`$. During the first $`j_0`$ applications of $`V`$ the norm factor is bounded by $`2^{j_0/2}`$, and at all later steps it is $`2^{-1/2}`$. Thus
```math
\|V^m F_\eta\|_{\rm av}\ll 2^{j_0-m/2}\ll b/\sqrt D .
```
The functional norm in §5.3 there is $`O(b)`$ for the normalized measure. Summing the characters in (12) and using orthogonality respectively gives
```math
\begin{split}
  \max_{w\ \mathrm{odd}\bmod b}|A_D(wD/b)|&\ll b^2/\sqrt D,\\
  \frac1{\varphi(b)}\sum_{w\ \mathrm{odd}\bmod b}|A_D(wD/b)|^2
                                 &\ll b^3/D .                      \tag{5}
 \end{split}
```

For $`b=8`$ the even primitive character is $`(2/\cdot)`$. After the fixed level lowering in [`dyadic-transfer.md`](dyadic-transfer.md) §5.2 let $`G`$ denote the resulting vector of level $`8N`$. Write $`V^j G=\sqrt2\, S V^{j-1}S G`$ for $`j\ge1`$, with $`S`$ as there. In $`\mathcal T_\eta`$ only odd $`v`$ occur. At such a frequency, $`\widehat{S H}_{v^2}(y)=\widehat H_{2v^2}(y/2)`$, so only $`P_2 H`$ contributes. The map $`H\mapsto\mathcal T_\eta(SP_2 H)`$ is bounded in the norm of $`P_2H`$ at level $`32N`$. This follows by changing $`y`$ to $`2Y`$ and applying the strip bound at the distinct indices $`2v^2`$, with all scales fixed. Since $`S G`$ has level $`4N`$ with no extra character, (3) yields
```math
\sum_{a\ge5}\max_{w\ {\rm odd}\bmod8}
                         |A_D(wD/8)|^2 <\infty .                  \tag{6}
```
The initial levels cost finitely many terms. The factor $`\rho`$ in the slope formula of [`dyadic-transfer.md`](dyadic-transfer.md) (12) can vary with $`a`$, since it enters only through a character value of absolute value one.

## 4. A growing determinant range

For $`b=4g\ge8,\ b^2\le2D`$, use $`m_r`$ and $`M_g`$ in §6 of [`dyadic-transfer.md`](dyadic-transfer.md). Let $`m_r^{(8)}`$ be the corresponding class mean at modulus eight, pulled back to the odd residues modulo $`b`$. Its geometric mean is $`M_2`$. In Fourier inversion the difference $`m_r-m_r^{(8)}`$ has precisely the frequencies of rotation orders $`16,32,\ldots,b`$. By (5) their sum of squares is $`O(b^4/D)`$. Hence
```math
\frac{2}{b}\sum_{r\ {\rm odd}\bmod b}|m_r-m_r^{(8)}|^2
         \ll b^4/D,\qquad \max_r|m_r-m_r^{(8)}|\ll b^{5/2}/\sqrt D .
```
The two distinct inverse pairs at order eight have means $`M(D)+o(1)`$ by (6), so each $`m_r^{(8)}\asymp a`$. If $`b=o((a^2D)^{1/5})`$, Taylor expansion of the logarithm within each class modulo eight gives
```math
\left|\log\left(\frac{M_g}{M_2}\right)^g\right|
                          \ll \frac{b^5}{a^2 D}=o(1).              \tag{7}
```
The linear terms vanish separately in those classes. In particular the Gram determinant of the rank-$`g`$ orbit of $`R_a`$ in [`dyadic-transfer.md`](dyadic-transfer.md) §6 is asymptotic to $`2^{g-1}(4M_2/\mathcal A_E)^g`$ throughout this range. For $`b=O(a^2)`$ one can replace $`M_2`$ by $`M(D)`$ using the same expansion and (6), since $`g|\log(M_2/M(D))|=o(g/a^2)`$. Square summability alone gives no such replacement uniformly at exponential ranks. For $`b=O(a)`$ formula (1) also allows $`4M_2/\mathcal A_E`$ to be replaced by $`\lambda\log D+C_E`$.

## 5. Mixed levels

Fix $`s,k\ge0`$. For any choice of rotations $`\gamma_n`$ of order $`2^k`$ at the available layers $`n`$, put
```math
q_{s,k}=\sum_{i\ge k}i\,t_{s+i}t_i
                  -(k-1)t_{s+k-1}t_{k-1},
```
using the $`t_i`$ in [`dyadic-transfer.md`](dyadic-transfer.md) §7 and omitting the last term when $`k=0`$. The mixed formula there refines to
```math
B_{\rm abs}(Y_{n+s},\gamma_nY_n)
     =\frac35F_{s+2k}(\lambda\log D_n+C_E)
           -\frac{\lambda\log2}{4}q_{s,k}
           +\delta_{n,s,k},\qquad \sum_n|\delta_{n,s,k}|^2<\infty.   \tag{8}
```
Indeed the terms with $`i<k-1`$ have order at least four and are square summable by (5), (6) and order-four vanishing, with finitely many initial terms irrelevant. For the rest use (1) at index $`n-i`$, with $`\log D_{n-i}=\log D_n-i\log2`$. The residual sequence is square summable by convolution with the absolutely summable sequence $`t_{s+i}t_i`$, changing the one sign at $`i=k-1`$. The initial layers and the cost of extending the geometric tails in the main terms have exponential decay up to a polynomial factor. This proves (8). In particular $`\sum_{i\ge0}i\,t_i^2=56/25`$, so
```math
H(Y_n)=\frac35\left(\lambda\log D_n+C_E
                               -\frac{14}{15}\lambda\log2\right)
                       +o(1).                                     \tag{9}
```

## 6. Petersson form of the constant

Define the level-one function and its Petersson average by
```math
b(z)=-\log(y^6|\Delta(z)|),\qquad
    \bar b_f=\frac{1}{(f,f)}\int_{\Gamma_0(N)\backslash\mathbb H}
                              b(z)|f(z)|^2\,dX\,dy,
```
where $`\Delta(z)=e(z)\prod_{n\ge1}(1-e(nz))^{24}`$. Thus $`\bar b_f`$ is the integral of $`b`$ for the probability measure $`\phi^*\mu_E/\deg\phi`$. Then
```math
\boxed{\displaystyle
      \frac{C_E}{\lambda}
       =2\gamma-1-2\frac{\zeta'(2)}{\zeta(2)}
            -\frac{16}{15}\log2-\frac{N-1}{2(N+1)}\log N
            +\frac{\bar b_f+b(i)}6 .}                              \tag{10}
```

For the derivation write $`c_f`$ for the constant term of $`R_f(s)`$ at one divided by its residue. In (7) of [`dyadic-transfer.md`](dyadic-transfer.md) the variable at $`s=1+w`$ is $`u=1+2w`$. The factor at $`N`$ cancels exactly in
```math
B_0(w)=\frac{R_f(u)}{\zeta(u)}
                      \frac{1+2^{-2u}}{1+2^{-u}}L(u,\chi).
```
Therefore
```math
\frac{B_0'(0)}{2B_0(0)}
       =c_f-\gamma-\frac{\log2}{15}+\frac{L'(1,\chi)}{L(1,\chi)} .
                                                                    \tag{11}
```

Here is the level-one limit formula in the required normalization. With $`\mathcal E(z,s)`$ as in [`dyadic-transfer.md`](dyadic-transfer.md),
```math
\mathcal E(z,s)=\frac3\pi
     \left(\frac1{s-1}+2\gamma-2\log2
            -2\frac{\zeta'(2)}{\zeta(2)}+\frac{b(z)}6\right)
                  +O_z(s-1).                                      \tag{12}
```
Indeed separate the horizontal row in the lattice sum $`2\zeta(2s)\mathcal E`$. For each positive lower coordinate $`c`$, sum over the other coordinate by Poisson summation. The constant frequency together with the horizontal row gives
```math
y^s+\frac{\sqrt\pi\,\Gamma(s-1/2)\zeta(2s-1)}
                       {\Gamma(s)\zeta(2s)}y^{1-s}.
```
The gamma logarithmic derivatives at $`1/2,1`$ differ by $`-2\log2`$ by duplication. At $`s=1`$ use the Fourier transform of $`(x^2+t^2)^{-1}`$, equal to $`(\pi/t)e^{-2\pi t|\xi|}`$. This gives the remaining part
```math
\frac{12}\pi\sum_{c,j\ge1}
                c^{-1} e^{-2\pi cjy}\cos(2\pi cjX).
```
Termwise evaluation follows also by two integrations by parts before passing to the limit. For $`s`$ near one the nonzero frequencies at $`j`$ are bounded by a constant times $`j^{-2}(cy)^{-1-2\Re s}y^{\Re s}`$. Expanding $`\log|\Delta|`$ now proves (12).

At $`z=i`$ we have $`\mathcal E(i,s)=2\zeta(s)L(s,\chi)/\zeta(2s)`$ by the four Gaussian units and class number one. Equating finite parts yields
```math
\frac{L'(1,\chi)}{L(1,\chi)}
                          =\gamma-2\log2+\frac{b(i)}6 .              \tag{13}
```
For the level-$`N`$ integral in (8) of [`dyadic-transfer.md`](dyadic-transfer.md) use
$`\mathcal E_N=(N^s\mathcal E(Nz,s)-\mathcal E(z,s))/(N^{2s}-1)`$.
The Petersson averages of $`b(z)`$ and $`b(Nz)`$ agree by the Fricke transformation, which preserves the measure and sends $`z`$ to $`-1/(Nz)`$. The disk bounds of that note justify integrating the finite parts. The logarithmic term from the ratio of the level factors is
```math
\left(\frac{N}{N-1}-\frac{2N^2}{N^2-1}\right)
                       \log N=-\frac{N}{N+1}\log N.
```
The gamma factor of (8) contributes $`\log(4\pi)-1+\gamma`$ on solving for $`R_f`$. This gives
```math
c_f=\log\pi-1+3\gamma
                    -2\frac{\zeta'(2)}{\zeta(2)}
                    +\frac{\bar b_f}{6}-\frac{N}{N+1}\log N .
```
Combining with (11) and (13) gives (10).

Let $`\bar b_n`$ be the average of $`b`$ on the CM orbit of conductor $`2^n`$. By the discriminant product recurrence of [`dyadic-siblings.md`](dyadic-siblings.md) §4,
$`\bar b_n=b(i)+6\log D_n+6\cdot 2^{-n}\log2`$.
Consequently (9) gives
```math
\begin{split}
    \lim_{n\to\infty}
       \left(\frac{N+1}{12\deg\phi}H(Y_n)-\frac{\bar b_n}{6}\right)
       =\frac{\bar b_f}{6}+2\gamma-1-2\frac{\zeta'(2)}{\zeta(2)}
                     -2\log2-\frac{N-1}{2(N+1)}\log N.             \tag{14}
 \end{split}
```
The initial CM value $`b(i)`$ cancels, and the two dyadic terms in (9) and (10) combine to $`-2\log2`$. This identifies the limiting difference using a Petersson integral, universal constants and the explicit level correction. It gives no independent value for a rational Mordell–Weil regulator, the order of a Tate–Shafarevich group or a primitive index at odd primes.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
