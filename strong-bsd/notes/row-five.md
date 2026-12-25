# An order-five class in the dual-row field at conductor 19040

For $E:y^2=x(x-10)(x-17)$, take the [dual-row field](incidence-character-pencil-modular-class-field.md)
$K$ at level five. The ideal $P=(37,t-3)$ in the model below has
**exact order five** in the ordinary class group and the central
involution acts on its class by inversion. This gives an explicit
element of the minus group on the right of (1) in that note.
The sufficient class group test at the end of that note now asks
whether this element spans the entire minus subgroup killed by five.
The certificate gives no upper bound on the group, and does not show that this
class survives modulo five or in the Selmer quotient.

## Which degree-24 field?

Choose a primitive fifth root of unity $\zeta$ and a nonzero point $T$ of
order five. Put
$$
Z(T)=\sum_{j=1}^4\zeta^j y(jT)
=(\zeta-\zeta^{-1})y(T)+(\zeta^2-\zeta^{-2})y(2T).
$$
A Galois element with matrix $F$ acts on $\zeta$ by its determinant
$\delta$ by the Weil pairing. Reindexing gives $Z(\delta^{-1}FT)$.
This is the row action under the identification taking $T$ to the
functional $U\mapsto a$ defined by $e_5(T,U)=\zeta^a$.

Write $v=y(T)^2$, $v_2=y(2T)^2$ and $b=y(T)y(2T)$. Expanding the square and eliminating the square root of five gives
$$
( Z^2+5(v+v_2)/2 )^2-5(v-v_2+4b)^2/4=0.
$$
The [check](../checks/row-five.gp) computes these quantities by doubling
modulo the fifth division polynomial. Eliminating the point coordinate
gives, after monic normalization, the square of an irreducible polynomial
of degree 24. Hence $Z$ generates the row field, since there are only
24 nonzero rows. The script checks an explicit change of generator
$5Z=h(t)$ for the monic polynomial $Q$ in the script. Both $Q$ and the
change of generator are checked by exact arithmetic. Since $Q$ is even
and $h$ odd, the central involution $Z\mapsto-Z$ sends $t$ to $-t$.

## A certificate using units

From `strong-bsd/checks` run `gp -fq row-five.gp` with PARI/GP. The
[certificate](../checks/row-five.txt) encodes $\sum_i v_i t^i/d$ as
a pair $[d,v]$ in ascending degree. Its rows give a generator $\alpha$
of $P^5$, thirteen units, a generator of $P\iota(P)$, and $h(t)$.
The script certifies the maximal order and checks these ideal equalities
directly. Thus the order divides five and $[\iota(P)]=-[P]$.

To rule out order one, reduce at fourteen simple roots of $Q$ modulo
$p=1001531$. Each gives a degree-one place by Hensel lifting, and all
denominators used there are invertible. Raise each nonzero residue to
$(p-1)/5$ and identify the fifth roots of unity with the additive group
of $\mathbb F_5$ using a common generator. The resulting matrix on
$\alpha$ and the units has rank 14.

The signature is $(4,10)$, so the unit rank is 13 and the only roots of
unity are $\pm1$. The thirteen independent unit columns therefore span
the image of all units modulo fifth powers. If $P=(\gamma)$, then
$\gamma$ is a unit at all fourteen places and $\alpha/\gamma^5$ is a
global unit. This would put the first column in the span of the others.
The contradiction proves the stated order without assuming that a
class group computation found every relation.
