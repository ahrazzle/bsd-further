# Elementary divisors and restriction in the companion tower

Proof attempt. Keep the assumptions, indexing and notation of [`cassels-cyclotomic.md`](cassels-cyclotomic.md). The conclusions below depend on the same integral comparison, including the conductor-27 calculation. The group argument only needs (7), (8) and the first three primitive valuations in that note, together with its construction of local points.

Write $`G_m=\mathrm{Ш}(B/F_m)[3^\infty]`$, put $`r_0=0,\ r_i=W_i-1`$ for $`i\ge1`$ and write $`C_q`$ for a cyclic group of order $`q`$. Then the proposed answer as an abelian group is
```math
\boxed{\qquad G_m\simeq\bigoplus_{i=1}^m
                    C_{3^{m-i+1}}^{\,r_i-r_{i-1}}.\qquad}              \tag{1}
```
For example the first four nonzero groups are
```math
C_3^2,\qquad C_9^2,\qquad C_{27}^2\oplus C_3^6,\qquad
 C_{81}^2\oplus C_9^6\oplus C_3^{12}.
```
Restriction embeds $`G_{m-1}`$ as $`3G_m`$, and corestriction is surjective. The whole real Galois group fixes a cyclic subgroup of order $`3^{\lceil m/2\rceil}`$. The last subgroup of order three in the Galois group acts trivially at even $`m`$. At odd $`m`$ the image of its generator minus the identity has order three.

## 1. The two relations

Use the variable $`Z=g=1+X`$ in $`\Lambda`$. Abbreviate
```math
H_j=\Phi_{3^j}(Z),\qquad
 A_m=\prod_{\substack{1\le j\le m\\j\ {\rm odd}}}H_j,\qquad
 B_m=\prod_{\substack{1\le j\le m\\j\ {\rm even}}}H_j.
```
Here $`A_m,B_m`$ are polynomials, independent of the notation for the two curves. Thus $`\nu_m=A_m B_m`$. Use $`P_i=P_i(\operatorname{loc} w;Z)`$ of the preceding note. In particular $`P_0=0`$, as $`w_0`$ is finite. For $`i\ge2`$,
```math
P_i\equiv-H_{i-1}P_{i-2}\pmod{X\nu_{i-1}},\qquad P_1(1)=0 .           \tag{2}
```
Each $`P_i`$ vanishes at one. Inductively every positive-index opposite-parity factor below $`i`$ also divides $`P_i`$. Write
```math
P_{2a}=X A_{2a} u_{2a},\qquad
       P_{2a+1}=X B_{2a+1} f_{2a+1}.
```
These are factorizations in $`\mathbb Z_3[Z]`$. For $`j<i`$, $`v_i H_j(\xi_i)=\phi_j`$. The value $`W_2=3`$ shows $`u_2`$ is a unit of $`\Lambda`$, and $`W_3=9`$ shows that $`f_3\bmod3`$ starts in degree two in $`X`$, since $`9-1-\phi_2=2<\phi_3`$. Dividing (2) by the indicated factors gives
```math
u_{2a}\equiv-u_{2a-2}\pmod{B_{2a-1}}\quad(a\ge2),\qquad
 f_{2a+1}\equiv-f_{2a-1}\pmod{A_{2a}}\quad(a\ge1).
```
It follows that all $`u_{2a}`$ are units. The sequence $`(-1)^a f_{2a+1}`$ converges in $`\Lambda`$, since each factor in the growing modulus is in the maximal ideal. Its limit reduces to order two modulo three, because $`\deg A_4>2`$. By Weierstrass preparation it is a unit times
```math
f=X^2+b X+c,\qquad b,c\in3\mathbb Z_3.
```
The signed limit agrees with each signed term modulo $`A_{2a+1}`$, by the congruences and completeness. In particular $`v_1 f(\xi_1-1)=2`$, using $`W_1=3`$ and evaluating the polynomial in $`X`$. For every higher odd $`i`$ this valuation is also two with the corresponding $`v_i`$, by its initial degree. Hence $`f`$ and $`A_m`$ have no common root.

Let $`G_m^\vee`$ denote the Pontryagin dual. We claim an isomorphism of $`\Lambda`$-modules
```math
G_m^\vee\simeq\Lambda/(A_m,B_m f).                \tag{3}
```
In fact the point summand of the relaxed lattice in (8) of the previous note is exactly the span of $`\nu_m v,\nu_m w`$. Taking the direct limit in the finite Kummer sequences identifies $`G_m`$ with the kernel of (10) there tensored **as a map** with $`\mathbb Q_3/\mathbb Z_3`$. Duality gives the cokernel of its transpose. Pair the group ring with itself by the dot product of coefficient vectors. The dual of $`R_m/(\nu_m)`$ then identifies with the augmentation ideal $`XR_m`$, which is $`\Lambda/(\nu_m)`$ by division by $`X`$. The image of the point $`d_i`$ is
```math
(\nu_m/\nu_i) P_i/X\pmod{\nu_m}.
```
Indeed its coefficient vector before division repeats the pairings at level $`i`$ by corestriction, and a conjugate of the point gives the corresponding shift. By the point basis these vectors and their shifts generate the image. For $`i\ge2`$, multiplication of the $`i`$-th vector by $`H_i`$ gives minus the vector two levels below by (2), with the level-zero vector taken to be zero. Thus only the last two levels are needed. For even $`m`$ their generators are a unit times $`A_m`$ and $`B_m f_{m-1}`$. For odd $`m\ge3`$ they are $`B_m f_m`$ and a unit times $`A_m`$. Replacing the odd term by the signed limit and dropping the unit gives (3), since $`\nu_m`$ is already a multiple of $`A_m`$. At $`m=1`$ the sole generator is $`f_1`$ modulo $`A_1=\nu_1`$, with the same result. The trivial group at zero agrees with $`A_0=1`$.

## 2. Elementary divisors without the coefficients of the quadratic

For $`m=1`$ the module is $`\mathbb Z_3[\xi_1]/(f(\xi_1-1))`$, hence $`C_3^2`$ by valuation two. For even $`m\ge2`$ use the free ring $`\Lambda/(A_{m-1})`$ of rank $`\deg A_{m-1}`$. In this ring $`H_m=3`$, since $`Z^{3^{m-1}}=1`$. Thus (3) is the cokernel of multiplication by $`3 B_{m-1} f`$, while the preceding group dual is the cokernel of multiplication by $`B_{m-1} f`$ on the same lattice.

For odd $`m\ge3`$ use the free ring $`\Lambda/(B_{m-1} f)`$, of rank $`\deg B_{m-1}+2`$. In it put $`s=Z^{3^{m-1}}-1=X A_{m-1} B_{m-1}`$. Since $`X A_{m-1}`$ reduces modulo three to a power of $`X`$ of degree at least two, it belongs to $`(3,f)`$. Thus $`s\in3\Lambda/(B_{m-1} f)`$, and
```math
H_m=3+3s+s^2=3\cdot\text{unit}.
```
Here (3) is the cokernel of multiplication by $`3 A_{m-1}`$ up to an invertible factor, and the preceding group dual is the cokernel for $`A_{m-1}`$.

In either case the lattice rank is $`r_m`$, by the two starting values and the recurrence for $`W_m`$. Multiplication by three adds one to each Smith exponent, including zeros. Padding the preceding list to length $`r_m`$ and increasing every exponent by one proves (1). This is a second computation of the index in the preceding note, avoiding the trace discriminant and the evaluation index.

## 3. Maps and fixed classes

On the source $`R_m/(\nu_m)`$ of the local pairing, restriction from level $`m-1`$ is multiplication by $`H_m`$ on a lift, and corestriction is projection. Under the dot products, the transpose of repetition is projection and vice versa. Division by the common $`X`$ therefore identifies the dual of restriction on (3) with the natural quotient map. Its kernel is killed by three by the preceding presentations, and has order $`3^{r_m}`$. It equals the entire three-torsion subgroup, so restriction is injective with image $`3G_m`$.

In (3) the action of $`H_m`$ is in fact multiplication by three. This is immediate for even $`m`$, and true for $`m=1`$ by the exponent. For odd $`m\ge3`$, $`3A_{m-1}=0`$ in (3), whence $`3s=0`$, and $`s^2=0`$ because $`s`$ is divisible by three. Consequently restriction after corestriction is multiplication by three. This proves surjectivity of corestriction.

Taking the quotient by $`X`$ in (3) gives a cyclic group of order $`3^{\lceil m/2\rceil}`$, since $`H_j(1)=3`$ and $`c\in3\mathbb Z_3`$. Dualizing gives the stated fixed subgroup. At even $`m`$, $`s=0`$ in (3). At odd $`m\ge3`$, the image of $`s`$ has order exactly three. In the free ring $`\Lambda/(B_{m-1} f)`$, $`A_{m-1}`$ is a nonzero divisor because the polynomials have no common roots. Modulo $`3 A_{m-1}`$ the ideal it generates is therefore a copy of
```math
\mathbb F_3[X]/X^{\deg B_{m-1}+2}.
```
The image of $`s`$ in this copy corresponds to $`X B_{m-1}`$, the highest surviving monomial. The same order-three statement follows at $`m=1`$ from $`\mathbb F_3[X]/X^2`$. Duality preserves the image order.

## 4. A finite check

The exact coefficient comparison (5) of [`cassels-cyclotomic.md`](cassels-cyclotomic.md) was needed only at the level of valuations. For an arithmetic check one can construct a model sequence directly from the integral character sums $`U_i`$. Solve $`(Z-1)V_i=U_i`$ in the cyclic group ring with $`V_i(1)=0`$. The script [`cassels-cyclotomic-groups.py`](../checks/cassels-cyclotomic-groups.py) checks integrality, (2), all Smith exponents through layer four and both fixed-group tests. It uses the same output file as the earlier checker.

Run from the [checks directory](../checks/).

```bash
python3 -B cassels-cyclotomic-groups.py "$build/level-outputs"
```

The $`V_i`$ are test vectors with the required valuations and trace behavior. This test does not identify the unknown unit of the zeta comparison or determine the coefficients of $`f`$. Neither is needed for (1).
