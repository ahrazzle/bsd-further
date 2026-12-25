"""Finite normalization and product tests for the contact Fourier table."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

contact = run_path(str(Path(__file__).with_name("incidence-character-contact.py")))
Curve,dot,kernel,projective = [contact[n] for n in ("Curve","dot","kernel","projective")]


def normalize(v,p):
    d = next(y for y in v if y)
    return tuple(y*pow(d,-1,p) % p for y in v)


def table(E,m):
    p,pts = E.p,E.points
    a,n = m-2,len(pts)
    jets = {P:E.jets(P,m) for P in pts}
    ev = {normalize(rows[0],p) for rows in jets.values()}
    contacts = {}
    g = {}
    # Enumerate the projectivized two-dimensional spaces, and the distinct
    # labelled residual lines inside each space.
    for P in pts:
        rows = jets[P][:a]
        u,w = kernel(rows,m,p)
        pencil = {normalize(tuple((b*i+c*j) % p for i,j in zip(u,w)),p)
                  for b,c in projective(p,2)}
        assert len(pencil) == p+1
        singles = {}
        for Y in pts:
            r, = kernel(rows+[jets[Y][a if Y == P else 0]],m,p)
            r = normalize(r,p)
            assert r in pencil
            singles[r] = singles.get(r,0)+1
        g[P] = sum(num == 1 for num in singles.values())
        for s in pencil:
            assert s not in contacts
            contacts[s] = P,(-1 if s not in singles else 1)
    ap = p+1-n
    bar = Q(sum(g.values()),n)
    K = ap**2-1+Q(p*(n-1),p+1)*bar
    D = (p-1)*n
    common = -K/(D*p**m)
    vals = {s:(lam-Q(g[P],p)+bar/(p*(p+1)))/D for s,(P,lam) in contacts.items()}
    # Every vector has the additive constant 'common'. Sum it over all V.
    def transform(v):
        z = K/D+(common*p**m if not any(v) else 0)
        return z+sum((p-1 if dot(v,s,p) == 0 else -1)*c for s,c in vals.items())
    answers = {v:transform(v) for v in ev}
    zero = (0,)*m
    answers[zero] = transform(zero)
    assert answers[zero] == -ap
    assert all(answers[v] == 1 for v in ev)
    if p == 3 and m == 5:
        # Direct inverse transform by scalar orbits, including the zero vector.
        answers.update((v,transform(v)) for v in projective(p,m))
        for s in [zero]+list(projective(p,m)):
            z = answers[zero]+sum((p-1 if not dot(s,v,p) else -1)*a0
                                  for v,a0 in answers.items() if any(v))
            assert z == p**m*(common+(K/D if s == zero else vals.get(s,0)))
    return ap,answers


def cyclic():
    tests = 0
    for p,n,m in product((3,5,7,11,13),range(2,13),range(5,13)):
        ap,a = p+1-n,m-2
        for t in range(n):
            # Simulate the fibers for all sum classes on a cyclic group.
            g = [sum((a*P+2*Y-t) % n == 0 for Y in range(n)) for P in range(n)]
            J,bar = sum(g),Q(sum(g),n)
            K = ap**2-1+Q(p*(n-1),p+1)*bar
            for R in range(n):
                pairs = [(P,Y) for P,Y in product(range(n),repeat=2)
                         if R in (P,Y,(t-a*P-Y) % n)]
                I = sum((a*P+2*Y-t) % n == 0 for P,Y in pairs)
                lam = p*(len(pairs)+I)-p*p-n*(n-1)-J
                F = lam-Q(p*p*g[R]-J,p)+bar*Q(p*p-n,p*(p+1))
                assert F+K == (p-1)*n
                tests += 1
    print(tests,"point normalizations with varying sum class on cyclic groups")


def products():
    traces = {}
    cases = 0
    for p in (3,5,7,11,13):
        E = Curve(p,0,1,1)
        for m in (5,6,7):
            ap,values = table(E,m)
            traces[p] = ap
            cases += 1
    A = {1:1}
    h = {1:1}
    for n in range(2,450):
        r = n
        factors = {}
        for p in traces:
            while r % p == 0:
                r //= p
                factors[p] = factors.get(p,0)+1
        if r > 1:
            continue
        A[n] = prod({1:-traces[p],2:p}.get(e,0) for p,e in factors.items())
        p = min(factors)
        h[n] = traces[p]*h[n//p]-(p*h[n//(p*p)] if n % (p*p) == 0 else 0)
        assert sum(A[d]*h[n//d] for d in A if n % d == 0) == 0
        # A primitive point has coefficient 1 at each p and zero at p^2.
        assert prod(int(e == 1) for e in factors.values()) == int(
            all(n % (p*p) for p in traces))
    print(cases,"complete pencils, inverse at 3 in degree five,",
          len(A)-1,"Euler convolution checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    cyclic()
    products()
