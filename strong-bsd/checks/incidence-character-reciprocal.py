"""Verify the origin count, its Dirichlet inverse and the elementary root weights."""
from fractions import Fraction as Q
from math import gcd, prod
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("incidence-character-geometric.py")))
counts = helpers["counts"]
divisors = helpers["divisors"]
cubic = helpers["cubic"]
BAD = (2,5,7,17)


def trace(p):
    return -sum((pow(x*(x-10)*(x-17),(p-1)//2,p)+1) % p-1 for x in range(p))


def inverse_tests():
    b = {}
    direct = {}
    hecke = {1:1}
    n = 121
    for q in range(1,n+1):
        if gcd(q,prod(BAD)) > 1:
            continue
        # Count all triples in the original modulus, including the composites.
        direct[q] = counts(q,(0,0,0))
        ds = divisors(q)
        b[q] = int(any(d**3 == q for d in ds))-sum(
            direct[d]*b[q//d] for d in ds if d > 1)
        if q > 1:
            p = ds[1]
            hecke[q] = trace(p)*hecke[q//p]
            if q % (p*p) == 0:
                hecke[q] -= p*hecke[q//(p*p)]
        assert b[q] == Q(hecke[q],q)
    assert all(v in b for v in [3,9,27,33,81,121])
    print(len(b),"good moduli through",n,"including 3^4, 11^2 and 3 times 11")


def chart_count(p,k):
    # Normalize z to 1, or y to 1 and z to a multiple of p.
    # The third chart with x=1 and y=z=0 mod p has no solutions.
    q = p**k
    squares = [0]*q
    for y in range(q):
        squares[(y*y) % q] += 1
    affine = sum(squares[x*(x-10)*(x-17) % q] for x in range(q))
    # At infinity use one z for each x=0 mod p by the unit z-derivative.
    infinity = 0
    for x in range(0,q,p):
        z = 0
        for j in range(1,k):
            t = p**j
            val = cubic((x,1,z))
            assert val % t == 0
            z = (z-val) % (t*p)
        assert z % p == 0 and cubic((x,1,z)) % q == 0
        infinity += 1
    return affine+infinity


def bad_tests():
    for p,top in zip(BAD,[10,5,4,3]):
        counts0 = [chart_count(p,j) for j in range(1,top+1)]
        ap = p+1-counts0[0]
        assert (ap == 0 if p == 2 else abs(ap) == 1)
        assert Q(counts0[-1],p**top) == 2*(1-Q(ap,p))
        print("bad prime",p,"projective counts",counts0,"limit",2*(1-Q(ap,p)))


def floor_weight(q,k):
    a,b = 0,2**(2*k)+1
    target = 2**(2*k*k)
    while a+1 < b:
        h = (a+b)//2
        if q*h**k <= target:
            a = h
        else:
            b = h
    assert q*a**k <= target < q*(a+1)**k
    return Q(a,2**(2*k))


def weight_tests():
    for k in (6,8,9,12):
        values = [floor_weight(q,k) for q in range(1,2**k+1)]
        assert values[0] == 1 and values[-1] == Q(1,2)
        assert all(x >= y for x,y in zip(values,values[1:]))
        u,v = helpers["constants"](k)
        assert 0 < 1-u*v/k < 1
    print("root bounds and averaging parameters passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    weight_tests()
    bad_tests()
    inverse_tests()
