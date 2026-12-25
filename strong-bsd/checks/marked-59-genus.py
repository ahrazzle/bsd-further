"""Finite checks for marked-59-genus.md.

Run next to marked-59-calibration.py and marked-59-descent.py.
Only cypari2 and Python's standard library are needed.
"""
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

D = run_path(str(Path(__file__).with_name("marked-59-descent.py")))
C = D["C"]
pari = C["pari"]
S = C["S"]
Q = 569
ALPHAS = [(1, -1, -1), (2, -2, -1), (1, Q, Q), (Q, 1, Q)]


def l_values():
    C0 = 19040*Q**2
    x = isqrt(4*C["PI"]**2//C0)
    assert S//13000 < x < S//12000
    z = C["exp_minus"](x)
    count = 21*S//x
    chars = [int(pari.kronecker(Q, a)) for a in range(Q)]
    v, value = S, 0
    for n, a in enumerate(C["BASE"].ellan(count), 1):
        v = v*z//S
        value += 2*int(a)*chars[n % Q]*v//n
    omega = C["period"](17, 7)
    assert abs(isqrt(Q*S*S)*value//S-128*omega) < omega//100
    print("twist 569 terms", count, "rounded period ratio", 128)
    return D["derivative"](-111, 19040*111**2)


def arithmetic():
    assert pari.isprime(Q)
    assert int(pari.qfbclassno(-111*Q)) == 252
    assert all(pari.kronecker(-111, q) == pari.kronecker(Q, q) == 1
               for q in D["BAD"])
    assert all(pari.isfundamental(d) for d in (-111, Q, -111*Q))
    D["aux_curve"](Q, 19040*Q**2, 64)
    X = D["aux_curve"](-111, 19040*111**2, 256)
    pt = [1639, 53200]
    assert X.ellisoncurve(pt)
    g = D["gcd_bound"](-111)
    assert g == [4, 81, 25, 49, 289, 37**4] and prod(g) < 60000**3
    A, B = -73*111**2, -72*111**3
    h = C["point_height"](pt, A, B)
    assert 551*S < 100*h < 554*S
    small = [p for p in X.ellratpoints(300000) if p[1] != 0]
    assert small and all(5*S < C["point_height"](p, A, B) < 6*S for p in small)
    print("height bound", len(small), "nonzero-ordinate candidates", "h milli", 1000*h//S)
    der = l_values()
    assert 14520*S < 1000*der < 14540*S
    w = C["period"](17, 10)*S//isqrt(111*S*S)
    assert 999*32*w*h < 1000*der*S < 1001*32*w*h


def selmer():
    D["q_test"](-111, [1639], {2: 4}, [8192, 1024, 256, 64, 32, 8, 8])
    places = (-1, 2, 5, 7, 17, Q)
    roots = (-9*Q, Q, 8*Q)
    torsion = [D["q_kummer"](x, roots) for x in roots[:2]]
    gens = torsion+[z[:2] for z in ALPHAS]
    candidates = D["local_vectors"](gens, 1, lambda a, b: a*b)
    def signature(a):
        return tuple(int(a < 0) if p == -1 else D["ordp"](a, p) % 2 for p in places)
    assert len({(signature(x), signature(y)) for x, y in candidates}) == 64
    classes = [prod(x for j, x in enumerate(places) if (i >> j) & 1)
               for i in range(1 << len(places))]
    qc = D["q_class"]
    def vectors(p):
        vs = torsion.copy()
        if p in (2, 7):
            x = 1 if p == 2 else -2
            assert qc(prod(x-r for r in roots), p) == qc(1, p)
            vs.append(D["q_kummer"](x, roots))
        table = D["local_vectors"](vs, 1, lambda a, b: a*b)
        img = {(qc(x, p), qc(y, p)) for x, y in table}
        assert all((qc(x, p), qc(y, p)) in img for x, y in gens)
        return table, (2 if p == -1 else 8 if p == 2 else 4)
    D["counts"](("Q", Q), classes, places, qc, vectors, [2048, 256, 128, 64, 64, 64])


# Each vector is (t, z_{i+1}, z_{i+2}), with cyclic indices.
CONICS = [
    [(0, -1, 1), (-1, 67, 72), (-1, 59, 47)],
    [(-1, -23, -71), (-1, 95, -18), (-1, 27, 46)],
    [(0, -1, 1), (5, -12, -569), (-2, 569, 23)],
]
LOCAL = [
    (0, 1, 318157, 318157),
    (0, 245992, 288591, 318157),
    (1, 0, -273, 230),
]


def pairing():
    out = []
    for b, rational, local in zip(ALPHAS, CONICS, LOCAL):
        t, *w = local
        modulus = Q if t else Q*Q
        cyclic = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
        bits, data = [], []
        for i, j, k in cyclic:
            co = ((-7, 17, -10)[i]*Q, b[j], -b[k])
            row = [a*x for a, x in zip(co, rational[i])]
            assert sum(r*x for r, x in zip(row, rational[i])) == 0
            g = gcd(*row)
            value = sum(r*x for r, x in zip(row, (t, w[j], w[k])))//g
            assert value % modulus
            v = D["ordp"](value, Q)
            u = value//(Q**v) % Q
            data.append((v, u))
            bits.append(int(pow(u, (Q-1)//2, Q) == Q-1))
        if t:
            assert w[0] == 0 and w[1]**2 % Q == -10 % Q and w[2]**2 % Q == -17 % Q
        else:
            assert all(a*x*x % modulus == 1 for a, x in zip(b, w))
        out.append([bits[1] ^ bits[2], bits[0] ^ bits[2]])
        print("tangent units", data, "last columns", out[-1])
    assert out == [[1, 1], [1, 0], [0, 0]]


if __name__ == "__main__":
    arithmetic()
    selmer()
    pairing()
