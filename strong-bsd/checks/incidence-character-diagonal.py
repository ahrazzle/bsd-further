"""Finite checks for the diagonal sequence of Selmer coverings."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod


def primitive(coords):
    y = [Q(x) for x in coords]
    d = lcm(*(u.denominator for u in y))
    v = [int(d*u) for u in y]
    g = gcd(*v)
    return tuple(i//g for i in v)


def height(q):
    return max(abs(q.numerator),q.denominator)


def boxes():
    # A rational parametrization testing the relation argument at X=t+1/t.
    # Each ratio t^d or t^-d solves Y^2-P_d(X)Y+1=0.
    tests = 0
    for n in range(-16,17):
        for b in range(1,14):
            if gcd(n,b) != 1:
                continue
            if n == 0:
                # X=infinity and the specialized homogeneous equation is Y=0.
                assert primitive((1,0,0,0,0)) == (1,0,0,0,0)
                continue
            t = Q(n,b)
            X = t+1/t
            H = height(X)
            j = (H-1).bit_length()
            assert H <= 2**j and (j == 0 or H > 2**(j-1))
            polys = [Q(2),X]
            for _ in range(2,5):
                polys.append(X*polys[-1]-polys[-2])
            v = primitive(t**i for i in range(5))
            for r in range(5):
                ratios = [Q(x,v[r]) for x in v]
                for i,y in enumerate(ratios):
                    d = abs(i-r)
                    assert y*y-polys[d]*y+1 == 0
                    assert height(y) <= 8*2**(d*j)
                assert max(map(abs,v)) <= prod(height(y) for y in ratios)
                assert max(map(abs,v)) <= (8*2**(4*j))**4
                tests += 1
    # On the elliptic quintic, x and y give the monomials 1,x,y,x^2,xy.
    ec = 0
    for x,y in product(range(-12,40),range(151)):
        if y*y == x*(x-10)*(x-17):
            v = primitive((1,x,y,x*x,x*y))
            L = (1+27+170)*max(1,abs(x))**3
            assert y <= L and max(map(abs,v)) <= L**4
            ec += 1
    assert ec >= 6
    print(tests,"coordinate ratio bounds and",ec,"elliptic quintic examples")


def projections():
    # Finite sums in a field containing all mth roots, with independent
    # non-symmetric coefficients so the plus sign in y+z is tested.
    p = 2521
    assert all(p % d for d in range(2,51))
    cases = 0
    for m,rank in product((5,6,7,8,9,10,12),(0,1,2)):
        assert (p-1) % m == 0
        w = next(j for j in range(2,p) if pow(j,m,p) == 1 and
                 all(pow(j,u,p) != 1 for u in range(1,m)))
        freq = list(product(range(-5,6),repeat=rank))
        coeff = {y:(5+sum((i+4)*(t*t+3*t) for i,t in enumerate(y))) % p for y in freq}
        left = 0
        for x in product(range(m),repeat=rank):
            u = sum(c*pow(w,sum(a*b for a,b in zip(x,y)) % m,p) for y,c in coeff.items())
            left += u*u
        right = sum(c*d for y,c in coeff.items() for z,d in coeff.items()
                    if all((a+b) % m == 0 for a,b in zip(y,z)))
        assert (left-m**rank*right) % p == 0
        cases += 1
    print(cases,"dual lattice projections in ranks zero, one and two")


def weights():
    checks = 0
    for k in range(6,10):
        K,Y = 2**k,2**(k*k)
        gamma = 4*sum(Q((-1)**i,2*i+1) for i in range(K))*sum(
            Q(1,i*2**i) for i in range(1,k+1))
        assert Q(2) < gamma < Q(5,2)
        for m in (5,6,24,120):
            x = 1-gamma/(m*m*K)
            assert 0 < x < 1
        target = Y**(2*K)
        for q in (1,2,3,5,9,49,Y//2,Y-1,Y):
            a,b = 0,Y*Y+1
            while b-a > 1:
                h = (a+b)//2
                if q*h**K <= target:
                    a = h
                else:
                    b = h
            assert q*a**K <= target < q*(a+1)**K
            checks += 1
    for n,h in product(range(3,13),(1,2,3,5,100,401,2**31+1)):
        k = max(6,n+(h-1).bit_length())
        K = 2**k
        assert K >= h*2**n
        for xm in (1,h):
            assert Q(1,(K*h)**2) <= Q(1,K*xm)
    print(checks,"root roundings and 70 simultaneous scale checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    boxes()
    projections()
    weights()
