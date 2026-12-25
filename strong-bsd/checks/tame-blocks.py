"""Finite Tate pairing test for the final pair in tame-border.py."""
from cypari2 import Pari

if not __debug__:
    raise SystemExit("Enable assertions.")
pari = Pari()
pari("default(nbthreads,1)")
points = [[1, 12], [8, 12]]
values = []
for q, g, h in [(8317, 6, 8272), (10781, 10, 10692)]:
    E = pari.ellinit([0, -27, 0, 170, 0], q)
    assert pari.ellcard(E) == h
    labels = {pow(g, j*(q-1)//11, q): j for j in range(11)}
    assert len(labels) == 11
    T = [pari.ellmul(E, P, h//11) for P in points]
    assert all(len(R) == 2 for R in T)
    G = [[labels[pow(int(pari.elltatepairing(E, R, P, 11).lift()),
                     (q-1)//11, q)] for R in T] for P in points]
    values.append(G)
assert values == [[[5, 8], [8, 4]], [[7, 2], [2, 10]]]
J, K = values
mixed = J[0][0]*K[1][1] + J[1][1]*K[0][0] - 2*J[0][1]*K[0][1]
assert mixed % 11 == 2
print(values, 2*mixed % 11)
