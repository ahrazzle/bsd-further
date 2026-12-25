# Reconstructing three sextic conic points from cubic witnesses

The three long points `solB` of [`tame-cubic-four.md`](tame-cubic-four.md) can be checked just by substitution. Here is a second way to reproduce them. It explains how to replace a search in the sextic field by several smaller searches in its cubic subfield. The companion [`tame-cubic-search.gp`](../checks/tame-cubic-search.gp) starts with the small witnesses and reconstructs the very same points. It is a verification of the successful choices. There is no assertion that a bounded search will always find them.

## 1. A common value of two binary forms

Let $`M=K(w)`$, $`w^2=d`$, and let a bar denote conjugation over $`K`$. We want
```math
A z_1^2-B z_2^2=k t^2
```
with $`k\in K^\times`$. Take $`C`$ such that $`AB=C\rho^2`$ in $`M^\times`$. For the three conics of the pairing use the two selected and one omitted coordinates of $`e_1`$ respectively. First find $`X,Y\in M`$ such that
```math
H=k(BX^2-AY^2)\in K^\times.                     \tag{1}
```
For $`A=a_0+a_1w`$, the coefficient of $`w`$ in $`A(u-\bar A v)^2`$ is
$`a_1(u^2-N(A)v^2)`$, $`u,v\in K`$. Thus it suffices to exhibit a common value of this binary form and its counterpart for $`B`$. Use the corresponding $`u-\bar A v`$ for $`Y`$ and the other expression for $`X`$. A common rescaling by a member of $`K^\times`$ can simplify $`H`$ by a square.

For a search for a nonzero common value of $`a u^2+b v^2`$ and $`c r^2+e s^2`$, a candidate $`g`$ has to satisfy both Hilbert tests
```math
(-ab,ag)_v=(-ce,cg)_v=1
```
at every place. They are also sufficient by the local-global principle for conics. On a trial space of squareclasses these are affine binary equations. Start with units and elements of odd valuation at the primes supporting 2 and the coefficients modulo squares. In this cubic field odd class number supplies such elements with no other odd valuations. The trial space can be enlarged at auxiliary primes where both first arguments are local squares, introducing no new local test there. For a successful $`g`$, two ordinary conic points over $`K`$ give the binary representations. The same procedure can be used in the next step.

## 2. One norm equation over the larger field

Write $`C=c_0+c_1 w`$. We seek $`U,V\in M`$ with $`U^2+H V^2=C`$. First solve
```math
R^2+Hd Z^2=N(C),\qquad T=(c_0+R)/(2d).
```
Then $`(T,Z)`$ lies on
```math
4dT^2-4c_0T+c_1^2+H Z^2=0.                     \tag{2}
```
Find a common nonzero value
```math
g=J_0^2+H J_1^2=T(4d v^2+H s^2)
```
with $`v\ne0`$. In the quadratic algebra with $`j^2=-H`$ put
```math
a+bj=\frac{(c_1 v+(Zv-sT)j)(J_0+J_1j)}{g},
        \qquad T'=a^2+H b^2,\qquad Z'=Z+\frac{s}{v}(T'-T).
```
Indeed $`(T',Z')`$ is the second intersection of (2) with the indicated line. Substituting the line in (2), the product of roots is
```math
\frac{c_1^2v^2+H(Zv-sT)^2}{4d v^2+H s^2}=TT'
```
by the quadratic norm. For $`T'\ne0`$ let
```math
U=\frac{c_1 a-H Z'b}{2T'}+aw,\qquad
               V=\frac{c_1 b+Z'a}{2T'}+bw .
```
In $`U^2+H V^2`$ the coefficient of $`w`$ is $`c_1`$, and the constant term is $`(c_1^2+H Z'^2)/(4T')+dT'=c_0`$ by (2).

## 3. Return to the original conic

Take
```math
z_1=X/A-YU/(C\rho),\qquad z_2=Y/B-XU/(C\rho),
          \qquad t=HV/(Ck\rho).
```
The cross terms cancel, giving
```math
A z_1^2-B z_2^2
   =(BX^2-AY^2)\left(\frac1{AB}-\frac{U^2}{C^2\rho^2}\right)
   = k t^2.
```
The six entries of each witness row `cw` are the first two binary representations, $`(R,Z)`$, $`(J_0,J_1)`$, $`(v,s)`$, and the common rescaling in (1). The script allows both signs of the computed square root $`\rho`$. All the nonzero conditions hold for these inputs. Run `python3 -B tame-cubic.py` to check the direct equations, the pairing, the reconstruction and the four leading ratios.
