"""A separate 127-saturation certificate for the degree-64 point at 389."""
from pathlib import Path
from runpy import run_path

D = run_path(str(Path(__file__).resolve().with_name("dyadic-rank-thirty-three.py")))
B = D["B"]
ell = 127


def tests():
    # S_j(X) at X = z + 1/z is z^j + z^(-j). Use 1 in place of S_0.
    S = [[2],[0,1]]
    for _ in range(2,17):
        a = [0]+S[-1]
        for j,b in enumerate(S[-2]):
            a[j] -= b
        S.append(a)
    S[0] = [1]
    rows = set()
    for t in range(ell):
        # Monic division of S_16 by X-t.
        a = S[16].copy()
        c = [0]*16
        for i in reversed(range(16)):
            c[i] = a[i+1] % ell
            a[i] += c[i]*t
        if a[0] % ell:
            continue
        b = [0]*16
        for i in reversed(range(16)):
            b[i] = c[i] % ell
            for j,u in enumerate(S[i]):
                c[j] -= b[i]*u
        assert all(x % ell == 0 for x in c)
        assert b[-1] == 1
        rows.add(tuple(b))
    assert len(rows) == 16
    return rows


def reduce_points(p,seq):
    t,w,g6 = B["place"](p)
    v = pow(g6,(p+1)//4,p)
    assert v*v % p == g6
    m = [u*pow(t,i,p) % p for u in (1,w) for i in range(8)]
    a = v*sum(x*y for x,y in zip(D["u7"],m)) % p
    if pow(a,(p-1)//2,p) != 1:
        v,a = p-v,p-a
    assert 0 < a < p and pow(a,(p-1)//2,p) == 1
    basis = m+[v*u % p for u in m]

    def ev(c):
        assert len(c) == len(basis) == 32
        return sum(x.numerator*pow(x.denominator,-1,p)*y
                   for x,y in zip(c,basis)) % p

    assert ev(D["gamma"]) == a
    pts = [(ev(x),ev(z)) for x,z in seq]
    for x,z in pts:
        assert (a*z*z-4*x**3-4*x*x+8*x-1) % p == 0
    return a,pts


def certify(seq):
    assert len(seq) == 16 and next(B["factors"](ell)) == ell
    rows = tests()
    p = 4507
    a,pts = reduce_points(p,seq)
    squares = {x*x % p for x in range(p)}
    n = 1+sum(1 if y == 0 else 2 if y in squares else 0
              for y in ((4*x**3+4*x*x-8*x+1) % p for x in range(p)))
    assert n == 4572 == 36*ell
    covered = set(B["witnesses"](ell,rows,p,n,a,pts))
    assert covered == rows
    print("All 16 simple factors at 127 excluded using reduction at",p)


if __name__ == "__main__":
    certify(D["points"]())
