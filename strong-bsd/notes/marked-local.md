# The individual prime logarithms in the varying-level series

Use [`marked-spectrum.md`](marked-spectrum.md) (2). Let $`h>B`$ be an inert prime, $`h\nmid L`$, and $`p\in\{2,5,17\}`$, $`r=v_p(N)`$. Thus $`r=1`$ or 5. We give a Fourier coefficient formula for the projection producing $`c_{h,p}\log p`$. This is a local calculation for each fixed $`h`$.

Put $`M=N/p^r`$, $`X_0=\mathcal A\theta`$, $`Y_{0,p}=\mathcal B V_M\theta`$ and
```math
Z^1_{h,p}=(V_h X_0)Y_{0,p},\qquad
       Z^2_{h,p}=X_0(V_h Y_{0,p}).
```
These are cusp forms at level $`3M b_0 h`$, prime to $`p`$. Write $`Z^i_{h,p}(j)`$ for their coefficients. At level $`Lh`$ write $`J_r`$ for orthogonal projection onto all the newform blocks whose $`p`$-conductor exponent has parity opposite to $`r`$, including every degeneracy copy.

For $`0<n<h`$, put $`s=v_p(n)`$ and
```math
j=\min(\lfloor s/2\rfloor,(r-1)/2),\qquad
                 n'=n/p^{2j},\qquad s'=s-2j .
```
If $`s<r-1`$ is odd, $`(J_r H_h)_n=0`$. In every other case
```math
\boxed{\displaystyle
     \frac{(J_r H_h)_n}{2\log p}
        =p^{-(r-1-2j)}p^{-s'-1}
            \sum_{k\ge0}p^{-k} Z^{1+(k\bmod2)}_{h,p}(n' p^k).}      \tag{1}
```
This series is absolutely convergent for each fixed $`h`$. The rational number $`c_{h,p}`$ of [`marked-spectrum.md`](marked-spectrum.md) is obtained by applying $`T_B`$ to the left side and multiplying by two. Indeed the $`h`$-old projection of (3) there has no such term. The trace target $`Z_0`$ lies entirely in even-gap blocks at $`p`$ by the central vanishing of §4 there. Likewise (5) subtracts only a holomorphic product supported on even-gap blocks. All other odd gaps would kill the derivative. Thus $`J_r`$ isolates the logarithm in that note. Formula (1) gives no assertion of absolute summability over the moving primes $`h`$.

## 1. Lower levels and the two traces

Keep $`h,p`$ fixed. For $`a\ge0`$ put $`S_a=S_2(\Gamma_0(3M b_0 h p^a))`$ and define
```math
H_a=\operatorname{pr}_{S_a}\left(
           (V_h X_0)\mathcal B V_{M p^a}D
                   + X\mathcal B V_{Mh p^a}\theta\right).
```
Here and below the subscript $`a`$ indexes the exponent of $`p`$, so $`H_r`$ is the form denoted $`H_h`$ in [`marked-spectrum.md`](marked-spectrum.md). Denote by $`Z_a^1,Z_a^2`$ the corresponding two holomorphic products with $`D`$ replaced by $`\theta`$. In particular $`Z_0^i=Z^i_{h,p}`$. The projections $`J_a`$ at these levels are defined by the opposite-parity rule of (1), even for even $`a`$.

Use $`I,K:S_{a-1}\to S_a`$, with $`I F=F,\ K F=p V_p F`$, using the levels dictated by the composition. Their adjoints are taken with unnormalized Petersson integrals. Put $`W_a=W_{p^a}`$ at the corresponding level and $`W_0=1`$. Then $`W_a I=K W_{a-1}`$, by moving the diagonal matrix through the involution as in [`marked-spectrum.md`](marked-spectrum.md) §4. Hence $`K^*=W_{a-1} I^* W_a`$, where $`I^*`$ is the trace.

For $`a=1`$ the trace rules give
```math
I^* H_1=2\log p\, Z_0^1,\qquad
          K^* H_1=-2\log p\, Z_0^2 .                               \tag{2}
```
For $`a\ge2`$, (10) of [`marked-spectrum.md`](marked-spectrum.md) gives
```math
\begin{aligned}
     I^* H_a&=2\log p\, Z_{a-1}^1+p^{-1} I H_{a-2},\\
     K^* H_a&=-2\log p\, Z_{a-1}^2+p^{-1} K H_{a-2},\\
     I^* Z_a^i&=p^{-1} I Z_{a-2}^i,\qquad
     K^* Z_a^i=p^{-1} K Z_{a-2}^i .                                \tag{3}
 \end{aligned}
```
For example the second trace first exchanges the factor carrying $`p^a`$ at the cost of $`(-1)^a`$. In the derivative term one exchanges back at exponent $`a-1`$, and in the lower term at $`a-2`$, with signs $`(-1)^{a-1}`$ and $`(-1)^{a-2}`$ respectively. The extra $`K`$ in the lower term is from $`W_{a-1}I=K W_{a-2}`$. The identities hold with the split multipliers and the two placements of $`h`$, since all those dilations are prime to $`p`$.

## 2. The calculation for one power

The projection $`J_1`$ is onto the entire $`p`$-old space. Write $`J_1H_1=I U+K V`$, $`U,V\in S_0`$. With $`T=T_p`$ on $`S_0`$, the four adjoint compositions are the diagonal $`p+1,p+1`$ and the off-diagonal $`T,T`$. From (2), setting $`D_p=(p+1)^2-T^2`$, one obtains
```math
\begin{aligned}
   U/(2\log p)&=D_p^{-1}((p+1)Z_0^1+T Z_0^2),\\
   V/(2\log p)&=-D_p^{-1}(T Z_0^1+(p+1)Z_0^2).
 \end{aligned}
```
The Hecke recurrence gives the absolutely convergent expansions
```math
(p+1) D_p^{-1}
           =\frac1p\sum_{k\ge0,\ k\ {\rm even}}p^{-k}T_{p^k},
       \qquad
      T D_p^{-1}
           =\frac1p\sum_{k\ge0,\ k\ {\rm odd}}p^{-k}T_{p^k}.
```
Indeed use $`\sum_{k\ge0} x^k T_{p^k}=(1-x T+p x^2)^{-1}`$ at $`x=\pm1/p`$. Convergence follows from $`\|T_{p^k}\|\le(k+1)p^{k/2}`$ by the good-prime Hecke bound. The sums on the right of (1) also converge absolutely at fixed level by the same Hecke recurrence on oldforms.

Write $`Z_k=Z_0^{1+(k\bmod2)}`$ just for this calculation. At a fixed $`n`$ the coefficient of $`J_1H_1/(2\log p)`$ is
```math
\frac1p\sum_{k\ge0}p^{-k}
       \left((T_{p^k}Z_k)(n)-p(T_{p^k}Z_{k+1})(n/p)\right),
```
with the second term zero if $`p\nmid n`$. For any form $`Z`$,
```math
(T_{p^k}Z)(n)=
                  \sum_{i=0}^{\min(k,s)}p^i Z(n p^{k-2i}).
```
Reindex the first sum by $`m=k-2i`$, the second by $`m=k-1-2i`$. For $`m\ge0`$ the coefficient of $`Z_m(n p^m)`$ is
```math
p^{-m-1}\left(\sum_{i=0}^s p^{-i}
                                   -\sum_{i=0}^{s-1}p^{-i}\right)
                             = p^{-m-s-1}.
```
All terms with $`m<0`$ vanish since $`n<h`$ and the two products have no coefficients through $`h`$. This proves (1) in the case $`r=1`$.

## 3. Reducing odd exponents by two

Take $`a\ge3`$. The full projection onto the sum of the two old images at level $`a`$ is
```math
p^{-1} I I^* + p^{-1} K K^*
                               -p^{-2} I K K^* I^* .               \tag{4}
```
For a group verification write $`\Gamma_a=\Gamma_0(3M b_0 h p^a)`$, $`A=\operatorname{diag}(p,1)`$. The two larger groups $`\Gamma_{a-1}`$ and $`A^{-1}\Gamma_{a-1}A`$ have intersection $`\Gamma_a`$. They both lie in $`A^{-1}\Gamma_{a-2}A`$. The indices from the intersection to each of the two groups and from either to the top are $`p`$, by the level indices since $`a\ge3`$. Thus their products in either order cover the top group. Averaging in either order over coset representatives therefore projects to invariance under the top, with the two single projections commuting. The top-level image here is $`I K S_{a-2}`$. The normalized slash by $`A`$ is $`K`$ at weight two and $`I^* I=K^*K=p`$ in these steps. Inclusion-exclusion of the commuting projections proves (4).

The projection $`J_a`$ lies in the old image. At every level the Hecke blocks are preserved under all embeddings and traces. The holomorphic $`Z_{a-1}^i`$ have conductor parity $`a-1`$ by the odd-gap vanishing. At level $`a-2`$ the desired projection is exactly $`J_{a-2}`$. In the last term of (4), apply $`K^*`$ to the first line of (3), giving
```math
K^*I^*H_a=\frac{2\log p}{p}K Z_{a-3}^1
                         +p^{-1} U_p H_{a-2}.
```
Here $`K^* I=U_p`$ at a level divisible by $`p`$, with $`U_p F(n)=F(pn)`$ for Fourier coefficients. Indeed conjugating the higher subgroup by $`A`$ restricts the upper-right entry modulo $`p`$ inside the lower subgroup. Representatives for this trace are the $`p`$ translations. Evaluating the inverse slash by $`A`$ and this trace gives $`p^{-1}\sum_{b\bmod p} F((z+b)/p)`$. The operator preserves the conductor blocks.

At $`n<h`$ all the undifferentiated products just displayed and their embeddings have zero coefficient, since their $`h`$-dilated factor has zero constant and the other factor also has zero constant. Consequently for $`C_a(n)=(J_a H_a)_n/(2\log p)`$, (3)–(4) imply
```math
\begin{aligned}
       C_a(n)&=p^{-2}\left[(I^2+K^2)C_{a-2}
                                   -p^{-1} I K U_p C_{a-2}\right](n)\\
             &=p^{-2}\mathbf1_{p\nmid n}\,C_{a-2}(n)
                                          + C_{a-2}(n/p^2).       \tag{5}
 \end{aligned}
```
Again noninteger indices give zero. In the first line the operators act on the full projected form at level $`a-2`$. The final line uses $`I K U_p F(n)=p\,\mathbf1_{p\mid n}F(n)`$. Repeating (5) down to exponent one proves (1), including the zero case.

These series are obtained by a local projection of rational cusp forms. The formula does not turn a large partial sum over $`h`$ into an absolutely convergent double sum. In particular a cutoff in $`h`$ differs from first summing all $`h`$ for each fixed $`k`$. The latter inner sum is finite since $`Z^i_{h,p}(n'p^k)=0`$ for $`h\ge n'p^k`$.
