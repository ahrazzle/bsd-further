# Trivial three-primary Sha on the rational rank-two base

Proof and computation pending review. For
```math
E:y^2=x(x-10)(x-17)
```
the three-descent gives
```math
\mathrm{Ш}(E/\mathbb Q)[3^\infty]=0.                     \tag{1}
```
Here it is practical to certify the necessary upper bound for the much smaller line field. In particular the result does not use any leading term formula. Combined with [`cassels-full-two.md`](cassels-full-two.md) §5 this excludes both two and three from Sha on the rank-two base.

## 1. One certified bound

Apply [`cassels-lines.md`](cassels-lines.md) to $`D=1`$. In short coordinates the coefficients are $`-73,72`$. The slope and line fields are defined by
```math
H(s)=s^8-1314s^4+7776s^2-143883,\qquad
 J(t)=t^8-11826t^4-209952t^2-11654523 .
```
The same single segments with initial ordinates three and seven at 3 give total ramification. The bad fibers away from three have geometric component orders two, as checked in [`cassels-full-analytic.md`](cassels-full-analytic.md). For the second field take
```math
h(y)=y^8-12y^6-1260y^4-132300,\qquad
 t=-y^5/420+y^3/35+3y/2 .
```
Substitution gives $`J(t)=0`$ in the field of $`h`$. The discriminant of the field is $`-17963732386897920000`$.

PARI/GP 2.19.1 gave proposed invariant factors $`24,2`$. I used the first phase of bnfcertify with flag one. It checked primes through 4,420,931 and returned one. The certification here says the class group is a quotient of the proposed group. Thus the class number divides 48. No certification of a fundamental unit system is needed.

The strict quotient in (1) of the lines note now gives $`\dim T(E)\le1`$. The local Kummer subgroup at three has dimension one, since there is no local three-torsion. Hence $`\dim\operatorname{Sel}_3(E)\le2`$. Two dimensions already come from the rational rank, which proves (1). It also forces $`\dim T(E)=1`$ and the minus three-primary class group of the line field to have order exactly three.

## 2. Units and the reflected curve

The two points $`P=(1,12),Q=(8,12)`$ generate the free rational lattice by [`cassels-full-analytic.md`](cassels-full-analytic.md) §4 and the height and index calculation there. Use the short abscissae $`-8,-1`$. Their tangent scalars are
```math
f_X(s)=12-Xs-(-73-s^4/3)/(2s),\qquad X=-8,-1 .
```
These represent the point classes by the same Tate pairing calculation as in §5 of the lines note. The program gives explicit $`g_X`$ of degree seven for which $`f_X/g_X^3`$ has unit ideal. Thus the two independent point classes lie in the kernel on units in (2) of [`cassels-units.md`](cassels-units.md). Again $`k=2`$. The class ratio is three and the point field consequently has trivial three-primary class group.

For $`E_{-3}`$ the reflected strict group is therefore zero. Its three-Selmer dimension is at most one. For completeness, the curve $`y^2=x^3+81x^2+1530x`$ has conductor 171360 and positive sign. With $`q=\exp(-2\pi/\sqrt{171360})`$ the central value equals $`2\sum_{n\ge1}a_nq^n/n`$. Using $`333/106<\pi<355/113`$ and the first alternating exponential bounds gives
```math
0.98493<q<0.98494 .
```
Use the lower endpoint on positive terms and the upper endpoint on negative terms through 1,000. Since $`|a_n|\le d(n)\sqrt n\le2n`$, the tail is at most $`4(0.98494)^{1001}/(1-0.98494)`$. The rational computation gives a lower bound above 3.99. The standard analytic rank-zero theorem now gives rank zero and finite Sha. The alternating nondegenerate pairing on the finite odd part forces the dimension of Sha killed by three to be even. Thus the companion also has trivial three-primary Sha. This last conclusion uses analytic rank-zero finiteness separately from (1).

## 3. Quadratic consequence and reproduction

For $`K=\mathbb Q(\sqrt{15121})`$, the odd-primary sum map and (1) identify the entire three-primary group on $`E/K`$ with that of $`E_{15121}/\mathbb Q`$. The explicit pair of classes in [`cassels-three.md`](cassels-three.md) therefore lies on the only contributing side. An exact upper bound on the three-primary order of that rational twist would transfer unchanged. No statement here determines the remaining primes or the absolute leading term in rank two.

Run with PARI/GP

```bash
gp -f -q -s 100000000 cassels-base-three.gp
```

The longest step is the class group certification. The check of the two unit ideals and the small twist uses exact arithmetic. The two central bounds in hundredths are rounded outwards.

The companion calculation is in [`cassels-base-three.gp`](../checks/cassels-base-three.gp).
