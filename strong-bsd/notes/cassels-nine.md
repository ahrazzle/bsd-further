# An element of exact order nine and the remaining common summand

Calculation pending review. Use the two octic fields of [`cassels-lines.md`](cassels-lines.md) for $`D=15121`$, with $`A=E_D`$, $`B=E_{-3D}`$. Keep the characters, polynomials, and two direct decompositions of [`cassels-incidence.md`](cassels-incidence.md). All groups are written additively.

## 1. The explicit element

Let $`\mathfrak p`$ be the prime of $`L'`$ at 787 for which $`t\equiv24`$. The class of $`16\mathfrak p`$, meaning $`16[\mathfrak p]`$, has exact order nine. The same holds in the minus part $`C'`$ after projecting away the plus part.

Indeed $`Q_1Q_2`$ is an odd scalar satisfying the reverse incidence cube condition, with valuations divisible by three and a local cube at three. Hence it represents a strict class on $`B`$. It is nonzero by the independent character rows at 787. Its ideal cube root $`I`$, defined by $`(Q_1Q_2)=I^3`$, represents a **nonzero** class in $`C'`$. This follows from injectivity of the ideal root map on $`B`$ proved in [`cassels-units.md`](cassels-units.md) §3.

The additional identity is
```math
[I]=48[\mathfrak p].                  \tag{1}
```
To verify it run

```bash
gp -f -q -s 220000000 cassels-nine.gp
```

The program first reads the preceding incidence verifier. It uses a reduced defining polynomial, checks where the original root goes and selects the prime by its residue. It searches for a product generating $`I\mathfrak p^{-48}`$. For each factor it computes the full prime ideal factorization and compares the sum with the factorization of the target fractional ideal. In a check using PARI/GP 2.19.1 this involved 582 factors and 532 prime ideals. Only the verified product is used. No certification of the octic class groups is required.

Since the left side of (1) has order three, $`16[\mathfrak p]`$ has order nine. Its triple lies in $`C'`$, hence its minus projection $`y_*`$ has the same triple. In fact the plus part at three vanishes because the quartic class number is eight. In particular $`C'`$ contains a subgroup of type $`(3,9)`$ since the separate summand $`\langle j\rangle`$ in the incidence note is detected by $`a_1`$ and $`3y_*`$ is killed by every cubic character.

## 2. Splitting under an upper bound on the rank-zero twist

In this section add the single input
```math
\dim\mathrm{Ш}(A)[3]\le2.                     \tag{2}
```
The lower bound is the explicit descent of [`cassels-three.md`](cassels-three.md). With (2), the remaining common part of the two groups has the following description:
```math
\boxed{\quad C\simeq(\mathbb Z/3)^2\oplus H,\qquad
          C'\simeq\mathbb Z/3\oplus\mathbb Z/9\oplus H,\qquad
          \dim H[3]=\dim\mathrm{Ш}(B)[3].\quad}                          \tag{3}
```
In particular exactness of the two proposed three-primary class groups is equivalent under (2) to trivial three-primary Sha on the **rank-two companion**. The weaker assumption (2) alone suffices for a direct summand of order nine.

Here is the proof. Adjust $`y_*`$ by a multiple of $`j`$ to obtain $`y\in C'_0=\ker a_1`$ with the same triple. Put $`x=\sigma y\in C_0`$. The second column at 787 of the reverse-transfer test in the incidence note gives $`b_1(x)\ne0`$. Indeed the slope 24 is second in increasing order, $`16\equiv1\bmod3`$, and $`\sigma j=0`$. We have
```math
\rho x=3y=[I],\qquad 3x=\sigma[I]=0.
```
The last equality follows from the reverse line condition on $`Q_1Q_2`$. Thus $`C_0=\langle x\rangle\oplus H`$ for $`H=C_0\cap\ker b_1`$, even without (2).

By (2) and §3 of the incidence note, $`\rho`$ is injective on $`C_0`$, and $`C'_0/\rho C_0`$ has order three by the strict quotient formula. For $`v\in C_0`$ we have $`b_1(\sigma\rho v)=b_1(3v)=0`$, while $`b_1(\sigma y)\ne0`$. Hence $`y`$ generates the quotient and
```math
C'_0=\langle y\rangle\oplus\rho H .
```
Indeed the intersection would have to lie in $`\langle3y\rangle=\rho\langle x\rangle`$ and is zero by injectivity. Also $`\sigma C'_0=\langle x\rangle\oplus3H`$. The second equality of the incidence note §3 therefore gives $`\dim H/3H=\dim\mathrm{Ш}(B)[3]`$, proving (3). No bound on the size of $`H`$ is assumed.

The conditional octic outputs of [`cassels-companion.md`](cassels-companion.md) suggest $`H=0`$. The order-nine calculation uses neither those outputs nor (2). Section 2 leaves (2) explicit so its use can be separated from the verification of any analytic or Euler system input.

The companion calculation is in [`cassels-nine.gp`](../checks/cassels-nine.gp).
