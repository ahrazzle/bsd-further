# Saturating a rank-four relative point lattice at conductor 389

Put $`E:y^2+y=x^3+x^2-2x`$. We work with the absolute canonical height $`H`$ whose defining limit uses the full logarithmic $`x`$-height, and its symmetric pairing $`B`$. This note establishes an explicit integral basis for the new part at the fifth layer of [`dyadic-tower.md`](dyadic-tower.md). We use the rank, torsion and action calculations in [`dyadic-reflection.md`](dyadic-reflection.md). The lower bound used in §4 is the independent short-point calculation in §2 of [`dyadic-sixteen.md`](dyadic-sixteen.md). No leading-term identity is used for the saturation.

## 1. The extension and its generator

Start with $`t=2^{1/8}e^{i\pi/8}`$, $`t^8=-2`$ and put
```math
\alpha=t^7-t^5+t,\qquad w^2=\alpha,\qquad
     F=\mathbb Q(t),\quad F'=\mathbb Q(t,w).
```
In the tower of ring class fields over $`K=\mathbb Q(i)`$, the preceding $`H_4=K(t)`$ is described in [`dyadic-octic.md`](dyadic-octic.md). Its rotation $`\rho`$ and reflection $`d`$ are given by
```math
\rho t=-(1+i)t^5/2,\quad \rho i=i,\qquad d t=t,\quad d i=-i.
```
Thus $`\rho`$ has order eight on $`H_4`$, and $`d=\rho^{-1}c`$ there. Set
```math
\beta=1+(t^2+t^4)/2+i(t^2+t^4+t^6)/2.
```
The following are identities in $`H_4`$, checked by reducing powers of $`t`$ and $`i`$.
```math
\beta^2\alpha=\rho\alpha,\qquad
 \prod_{j=0}^7\rho^j\beta=-1,\qquad
 d(\beta)\,(d\rho)(d(\beta))=1,\qquad N_{F/\mathbb Q}(\alpha)=2 .
```
In particular $`\alpha`$ is not a square in $`H_4`$. A square root there would give $`\beta`$ up to sign as a ratio of a conjugate to itself, whose product would be one. Extend $`\rho,d`$ by $`\rho w=\beta w,\ dw=w`$. The identities give $`\rho^8 w=-w`$ and $`(d\rho)^2=1`$. This exhibits a dihedral extension with rotation group of order sixteen. It is unramified away from two since $`\alpha`$ is integral of norm two over $`\mathbb Q`$ in $`F`$. By the same argument with rational ideals as for the quartic and octic fields, it is $`H_5`$.

The kernel of restriction to $`H_4`$ is the central involution $`\epsilon=\rho^8`$. All odd reflections are conjugate, and $`d`$ is odd by restriction to $`H_4`$. We may therefore use $`(F,F')`$ for the pair $`(B_4,B_5)`$ up to isomorphism. Let
```math
L=\ker(1+\epsilon:E(F')\longrightarrow E(F)),\qquad
         T=\rho+\rho^{-1}.
```
The lattice $`L`$ is free of rank four, and $`T`$ preserves it, since $`T`$ commutes with $`d`$ and $`\epsilon`$. The operator is self-adjoint under $`B`$, and
```math
f(T)=T^4-4T^2+2=0                       \tag{1}
```
on $`L`$, by $`\rho^4+\rho^{-4}=0`$ there.

## 2. An exact point

Write $`[a_0,\ldots,a_7]=\sum a_jt^j`$. In coordinates $`(x,z)`$ with $`2y+1=wz`$, the curve equation is $`\alpha z^2=4x^3+4x^2-8x+1`$. Take the following point $`R`$.
```math
\begin{split}
 x&=[-28474,-2633,29096,-14996,-13378,21511,-5155,-17348]/2178,\\
 z&=[3206758,-8256934,4206148,5116460,-6216344,701597,5013364,-4151566]/71874.
 \end{split}                                                       \tag{2}
```
For provenance, the coordinates were found by looking for small relations among the powers of $`t`$ and an approximate modular point coordinate. The proof begins with the exact coordinates, and requires no identification of $`R`$ with a specific modular point.

The equation and action of $`\epsilon`$ give $`R\in L`$. Let $`M=\mathbb Z[T]R`$. By (1) and its irreducibility over $`\mathbb Q`$ by Eisenstein, the first four iterates starting at $`R`$ form a basis of $`M`$ and span $`L`$ rationally. To compute $`TQ`$ for such a point $`Q=(x,z)`$, write $`\rho x=a+ib,\ \beta\rho z=c+ie`$ over $`F`$. Sum the point with its $`d`$-conjugate using slope $`s=e/b`$ in $`(x,z)`$ coordinates. The new coordinates are
```math
x'=\alpha s^2/4-1-2a,\qquad z'=s(a-x')-c .
```
The denominators are nonzero at the steps used. The program [`dyadic-saturation.py`](../checks/dyadic-saturation.py) checks the field identities, (2), the translates and the assertions below by integer and rational arithmetic.

## 3. Bounding the determinant

The finite-place argument and the two polynomial identities of §4 of [`dyadic-quartic.md`](dyadic-quartic.md) apply here as well. In particular $`F'`$ is unramified at 389. Thus for any nonzero $`Q\in L`$ we have
```math
|H(Q)-h(x(Q))|<1
```
for the absolute logarithmic height $`h`$.

For a given $`Q`$ compute $`x(8Q)=u/v`$ in $`F`$ by three duplications, with $`u,v\in\mathbb Z[t]`$. There is no need to find a coprime pair. Take the primitive integer polynomial obtained by dividing $`N_{F/\mathbb Q}(Zv-u)`$ by the gcd of its coefficients. It is, up to sign, a power of the primitive minimal polynomial of $`u/v`$ by Gauss's lemma, so its logarithmic Mahler measure is $`8h(u/v)`$. For a degree-eight polynomial the largest coefficient is at most $`2^8`$ times its Mahler measure by expanding the roots. Conversely the measure is at most the sum of absolute coefficients by integration on the unit circle. If the largest absolute coefficient has $`b`$ binary digits, this gives
```math
\frac{(b-9)\log(2)/8-1}{64}
             \le H(Q)\le\frac{(b+4)\log(2)/8+1}{64}.
```
The program interpolates the norm polynomial at nine integers and uses rational bounds on $`\log2`$ from the series for $`2\operatorname{arctanh}(1/3)`$.

Write $`a,b,c,e`$ now for $`B(R,T^jR)`$ with $`0\le j\le3`$ in order. Thus $`a=H(R),\ c=H(TR)`$, and
```math
2b=H(R+TR)-a-c,\qquad 2e=H(TR+T^2R)-c-(4c-2a)
```
by (1). On the integral basis obtained by applying $`1,T,T^2-2,T^3-3T`$ to $`R`$, the Gram matrix becomes
```math
\begin{pmatrix}
              a&b&c-2a&e-3b\\
              b&c&e-2b&c-2a\\
              c-2a&e-2b&2a&4b-e\\
              e-3b&c-2a&4b-e&4a-c
             \end{pmatrix}.
```
This follows by multiplying the four polynomials and reducing by (1). The four height enclosures, propagated through the 24 terms of the determinant, give
```math
194<\det B|_M<458,\qquad
                    13<\operatorname{covol}(M)<22 .                \tag{3}
```

## 4. The index and its prime factors

By the short-point calculation, $`H(Q)>2/5`$ for nonzero $`Q\in L`$. Use the classical Hermite constant $`\gamma_4=\sqrt2`$. In dimension four the shortest squared length is at most $`\sqrt{2\operatorname{covol}(L)}`$. Hence
```math
I=[L:M]<\frac{2\cdot22}{(2/5)^2}=275.            \tag{4}
```
We give the finite certificate excluding every possible prime divisor.

If $`\ell\mid I`$, the kernel of $`M/\ell M\to L/\ell L`$ is isomorphic to $`(L/M)[\ell]`$ as an $`\mathbb F_\ell[T]`$-module. The source is $`\mathbb F_\ell[X]/(f)`$ with $`1`$ corresponding to $`R`$. Any nonzero submodule contains a simple one generated by $`g=f/h\bmod\ell`$ for a monic irreducible factor $`h`$ of $`f\bmod\ell`$. This follows by lifting the ideal to the polynomial ring, also for $`f=X^4\bmod2`$. Consequently $`\ell^{\deg h}\le I`$, and $`g(T)R\in\ell L`$.

At odd $`\ell`$ the roots are $`\xi+\xi^{-1}`$ for primitive sixteenth roots $`\xi`$ modulo inversion, so every factor degree is the least $`d>0`$ with $`\ell^d\equiv\pm1\bmod16`$. At two the only factor is $`X`$. The program lists all pairs $`(\ell,h)`$ with $`\ell^{\deg h}\le275`$. For degree one it finds the roots directly, for degree two it checks the factors $`X^2+k`$ with $`k^2+4k+2=0`$, and for degree four it takes $`f`$. The product check modulo every odd $`\ell`$ ensures completeness. There are 60 pairs.

For a prime $`p\ne2,389`$ choose $`t_0\bmod p`$ with $`t_0^8=-2`$ and $`\alpha(t_0)`$ a nonzero square. This gives a degree-one place of $`F'`$ by simple-root lifting. Put $`n=\#E(\mathbb F_p)`$. If $`\ell\mid n,\ \ell^2\nmid n`$, then
```math
[n/\ell]\,g(T)R\ne O
                     \quad\text{after reduction at this place}    \tag{5}
```
rules out the claimed divisibility. To evaluate (5), first compute $`R,TR,T^2R,T^3R`$ in characteristic zero, specialize their coordinates, and add with the coefficients of $`g`$. The model with $`z`$ uses $`\alpha(t_0)`$ directly, so either choice of square root gives the same test.

The 17 triples $`(p,t_0,n)`$ in the program suffice for all 60 pairs. It verifies primality, the place conditions, the point counts by direct enumeration of square residues, invertibility of each denominator used and nonvanishing in (5). For example $`p=587,\ t_0=390,\ n=612`$ works for all four factors at 17, and $`p=131,\ t_0=22,\ n=130`$ works at two. This proves
```math
\boxed{L=M}.
```
In particular (3) bounds the covolume of the full relative lattice.
