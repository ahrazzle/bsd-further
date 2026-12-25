# An odd relative factor over the field of discriminant 15121

Calculation pending review. Put
```math
E:y^2=x(x-10)(x-17),\quad D=15121,\quad K=\mathbb Q(\sqrt D),\quad
 A=E_D:y^2=x(x-10D)(x-17D).
```
For the normalized real term $`B_F`$ of [`cassels-full-analytic.md`](cassels-full-analytic.md) I find
```math
\operatorname{rank} E(K)=\operatorname{ord}_{s=1}L(E/K,s)=2,\qquad
 B_K=9B_{\mathbb Q},\qquad \mathrm{Ш}(E/K)[2^\infty]=0.                 \tag{1}
```
In this example the twist has two-primary Sha of order sixteen. All sixteen classes disappear on passage to $`K`$. The odd part of the twist's Sha embeds in the field group by restriction.

## 1. The rational groups

The prime $`D`$ is a local square at $`2,5,7,17,\infty`$. Write $`V=\operatorname{Sel}_2(E)`$. By [`cassels-full-two.md`](cassels-full-two.md) §5 its ordered basis in the two Kummer coordinates is
```math
(170,-10),\quad(10,-70),\quad(1,-1),\quad(2,-2).
```
All four come from rational points. On $`A`$ append
```math
(170,-10D),\qquad (10D,-70)
```
to get a basis of $`\operatorname{Sel}_2(A)`$. The last two are twisted rational torsion. Indeed at $`D`$ both coordinates of each of the first four are local squares, and the last two span the local image by independence of their valuation vectors. At the other relevant places the local tests are unchanged. The enumeration in [`cassels-odd.py`](../checks/cassels-odd.py) verifies equality using the routines of [`cassels-period-field.py`](../checks/cassels-period-field.py).

Here are the points on the three conics used for the direct pairing on $`A`$, in the order and with the signs of [`cassels-period-field.md`](cassels-period-field.md) §1.

| Row | First | Second | Third |
|---:|---|---|---|
|1| $`(-1,403,319)`$ | $`(1,109,-18)`$ | $`(1,-24,73)`$ |
|2| $`(3,-68,-427)`$ | $`(1,-191,13)`$ | $`(-4,-193,171)`$ |
|3| $`(1,52923,-52924)`$ | $`(1,-151,484)`$ | $`(1,251,297)`$ |
|4| $`(-1,117,365)`$ | $`(-1,27,-358)`$ | $`(1,-23,274)`$ |

For the real Hilbert symbols the script uses $`x=D`$, lifting $`z_i^2=(x-e_i)/b_i`$ with both possible signs subject to the product convention at this place. An integer lower bound for each positive square root to 100 binary places determines the signs by an error bound on the linear forms. In upper triangular order $`12,13,14,23,24,34`$, the sets of places with odd local bit are
```math
\{2,7,\infty\},\quad\{\infty\},\quad\{2,5,\infty\},\quad
 \{7\},\quad\{5,7\},\quad\{2,\infty\}.
```
The program also computes the reverse entries and diagonal. The resulting restriction to $`V`$ is
```math
\begin{pmatrix}
   0&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0
  \end{pmatrix}.
```
Its radical is zero. Thus the radical on the whole twist space equals the last two dimensions. This forces rank zero and $`\mathrm{Ш}(A)[2^\infty]\simeq(\mathbb Z/2)^4`$ by the kernel theorem for the two-descent pairing. The torsion of $`A`$ is exactly its two-torsion. Inertia at $`D`$ acts by negation on prime-to-$`D`$ torsion and reduction at 3 has order four, excluding $`D`$-torsion.

## 2. The quadratic field

The rational point images have zero intersection since every nonzero twisted torsion class ramifies at $`D`$. The index of the two embedded groups is one by the Kummer sequence for their sum map. Hence the torsion has order four, the rank is two and $`R_K=4R_{\mathbb Q}`$.

In [`cassels-tower.md`](cassels-tower.md) (1) take $`n=1`$. The norm exponent is 2 at $`D`$ and zero elsewhere. We have $`t=2,\ u_1=4,\ c_1=0`$ by §1 since the form on $`E`$ vanishes. Thus
```math
\#\operatorname{Sel}_2(E/K)/\#E(K)[2]=2^{2-4+4}=4.
```
This is exhausted by rank. Equivalently every two-primary twist class is represented by an element of $`V`$, hence restricts to a point class. On odd-primary Sha the sum map gives an isomorphism from the two rational groups because its composite with the dual in both orders is multiplication by two.

## 3. The central term

Under the integral period argument in [`cassels-period-proof.md`](cassels-period-proof.md), the integer calculation of [`cassels-period-path.cc`](../checks/cassels-period-path.cc) at $`15121`$ gives
```math
\sqrt D L(A,1)/\Omega_E=576
```
using 15,120 units and 184,608 edges on the half list. The twist period is $`\Omega_E/\sqrt D`$. The finite product is $`16\cdot4=64`$, since at $`D`$ the good curve acquires split type $`I_0^*`$ and the three roots are distinct modulo $`D`$. Hence the normalized rank-zero term is $`576\cdot16/64=144`$.

Over $`K`$ the original bad primes split, the differential stays minimal, $`P_K=16^2`$ and $`\Omega_K=\Omega_E^2/\sqrt D`$. Factor the quadratic $`L`$-function and use the nonzero second derivative of [`cassels-full-analytic.md`](cassels-full-analytic.md). This gives analytic rank two and
```math
B_K/B_{\mathbb Q}=576/(4\cdot16)=9.
```
In particular $`|B_K-9|<9\cdot10^{-49}`$. Equality to nine still requires the unknown absolute real term. The calculation suggests a group of order nine in the odd part of the twist's Sha. Neither the period identity nor the two-descent proves that prediction.
