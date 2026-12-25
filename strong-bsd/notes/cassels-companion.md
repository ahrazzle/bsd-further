# Rank two on the other side of the incidence correspondence

Comparison pending review. Put $`D=15121,\ d=-3D=-45363`$. In the notation of [`cassels-lines.md`](cassels-lines.md) the original twist is $`A=E_D`$ and the companion is
```math
B=A_{-3}=E_d:\quad y^2=x(x-10d)(x-17d).
```
The arithmetic results here give
```math
\operatorname{rank} B(\mathbb Q)=2,\qquad
 \mathrm{Ш}(B)[2^\infty]=0,\qquad
 \dim\operatorname{Sel}_3(B)=1+\dim_{\mathbb F_3}(C/\sigma C').     \tag{1}
```
In particular that last quotient is nonzero. The calculation on $`A`$ gave the other quotient dimension at least two, coming entirely from Sha.

## 1. Points and the local images

The two points in [`cassels-companion.py`](../checks/cassels-companion.py) have abscissae
```math
-694525123277807699491417470/962684290738440803569,\qquad
 14139648000/49.
```
In the two coordinates $`x,x-10d`$, first take rational two-torsion at the roots $`0,10d`$ and then the two displayed points. This gives the following classes:
```math
(170,-10d),\quad (10d,-70),\quad(-30,-70),\quad (170,30).
```
They are independent. The valuations at $`15121`$ isolate the torsion coefficients and the remaining two classes are independent already by sign and a valuation at three.

All possible coordinates for the two-Selmer group are supported on $`-1,2,3,5,7,17,15121`$. Use the four classes themselves in each local group, supplementing them by the local points with the following abscissae.

| Prime | 2 | 5 | 7 | 17 |
|---|---:|---:|---:|---:|
| $`x`$ | 8 | 3 | 1 | 6 |

The Python script checks the local square conditions, the dimension at each place, and the kernel of the resulting binary equations. The two-Selmer group has order sixteen, so the four point classes exhaust it. The torsion contributes exactly two dimensions since the entire two-torsion is rational. This proves the rank and two-primary assertion in (1).

At three the curve has additive reduction of type $`I_0^*`$ by twisting a good curve with three distinct residue roots. In particular multiplication by four sends every point to the connected subgroup. Both displayed points double to points with abscissa $`1\bmod3`$ by direct substitution. These reduce to nonidentity points of the smooth additive group, so their doubles again have nonidentity reduction. Neither original point is three times a local point, since four times such a multiple would reduce to zero. The local Kummer line is therefore hit and (1) follows from [`cassels-lines.md`](cassels-lines.md) (1) and §4. In fact the strict group has a one-dimensional subspace coming from points and the quotient by that subspace is $`\mathrm{Ш}(B)[3]`$, by adjusting any lift using one point.

## 2. Numerical class group comparison

The class group orders in this section are conditional on the correctness of the two octic class group outputs. They are unnecessary for (1) and the two independent classes on $`A`$.

The common quartic subfield is the field of a root of the three-division polynomial. In the line description take the omitted abscissa. Its class number is eight, checked with PARI certification. Consequently both octic three-primary class groups are wholly in the minus parts, since the norm followed by extension is one plus negation. PARI gives the following candidate invariant factors in descending order.

| Field | All factors | Three-primary factors |
|---|---|---|
| Point | $`48,6,2`$ | $`3,3`$ |
| Line | $`144,6,2`$ | $`9,3`$ |

Use 787, which splits completely in both fields. The classes of the eight primes generate the reduction modulo three in each output. For each point prime reduce $`s`$ to its residue value, form $`X=s^2/3,\ Y=(3X^2+a)/(2s)`$, and take the product of the three line primes with
```math
Y=rX-(a+r^4)/(2r),\qquad r=t/3 .
```
This computes $`\rho`$ on those generators. The transpose computes $`\sigma`$ in the other direction. The ranks modulo three are zero and one respectively. Since the cokernels are killed by three, the conditional dimensions of the strict groups are two and one. With the stated class data this gives
```math
\mathrm{Ш}(A)[3]\simeq(\mathbb Z/3)^2,\qquad \mathrm{Ш}(B)[3^\infty]=0 .
```
This argument does not bound the exponents on $`A`$. The two Selmer groups would have the same dimension for different arithmetic reasons.

For the point calculation and the conditional class group test run

```bash
python3 -B cassels-companion.py
gp -f -q -s 240000000 cassels-class.gp
```

The quartic certification does not certify either octic field.

The companion calculation is in [`cassels-class.gp`](../checks/cassels-class.gp).
