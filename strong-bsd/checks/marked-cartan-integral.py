"""Small finite checks of the integral Cartan comparison. Standard library only."""
from itertools import product


def det(a):
    return a[0]*a[3]-a[1]*a[2]


def tr(a):
    return a[0]+a[3]


def mul(a,b,n):
    x,y,z,w = a
    i,j,k,l = b
    return ((x*i+y*k)%n,(x*j+y*l)%n,(z*i+w*k)%n,(z*j+w*l)%n)


def scale(a,c,n):
    return tuple(x*c%n for x in a)


def affine(a,c,n):
    x,y,z,w = scale(a,c,n)
    return ((1+x)%n,y,z,(1+w)%n)


def inv(a,n):
    x,y,z,w = a
    return scale((w,-y,-z,x),pow(det(a),-1,n),n)


def conjugate(g,a,n):
    return mul(mul(g,a,n),inv(g,n),n)


def pairing(t,a,c,p):
    x = tr(mul(t,mul(a,c,p),p))
    y = tr(mul(t,mul(c,a,p),p))
    return (x-y)%p


def nonsplit(p):
    # Trace and determinant for an unramified quadratic generator.
    if p == 2:
        return 1,1
    e = next(x for x in range(2,p) if pow(x,(p-1)//2,p)!=1)
    return 0,-e


def generators(p,d,split):
    n = p**d
    t,m = (1,0) if split else nonsplit(p)
    for x,y,z in product(range(n),repeat=3):
        w = (t-x)%n
        if (x*w-y*z-m)%n == 0:
            yield x,y,z,w


def verify_residue(p):
    xs = list(generators(p,1,False))
    ys = list(generators(p,1,True))
    assert len(xs) == p*(p-1) and len(ys) == p*(p+1)
    tests = 0
    for x,y,z in product(range(p),repeat=3):
        t = x,y,z,(-x)%p
        if det(t)%p == 0 or (not y and not z and x==t[3]):
            continue
        central = [t]+[g for j in range(p) if det(g:=affine(t,j,p))%p]
        for choices in (xs,ys):
            good = {a for a in choices if tr(mul(t,a,p))%p == 0}
            assert len(good) == len(central)
            a = min(good)
            assert {conjugate(g,a,p) for g in central} == good
            assert all(conjugate(t,b,p) == scale(
                (b[3],-b[1],-b[2],b[0]),1,p) for b in good)
            tests += 1
    return tests


def verify_commutators(p,d):
    n = p**d
    q = p**(d-2)
    tests = 0
    # Include the repeated-root case in characteristic two.
    for b in range(1,p):
        t = 0,1,b,0
        for split in (False,True):
            a = next(a for a in generators(p,1,split) if tr(mul(t,a,p))%p == 0)
            c = next(c for c in product(range(2),repeat=4) if pairing(t,a,c,p))
            gs = [affine(c,p*j,n) for j in range(q)]
            for j in range(q):
                for k in range(j):
                    r,m = 1,j-k
                    while m%p == 0:
                        r,m = r+1,m//p
                    z = mul(inv(gs[k],n),gs[j],n)
                    l = affine(a,p**(d-1-r),n)
                    w = mul(conjugate(l,z,n),inv(z,n),n)
                    delta = [u-v for u,v in zip(w,(1,0,0,1))]
                    assert all(x%(n//p)==0 for x in delta)
                    phase = tr(mul(t,tuple(x//(n//p) for x in delta),p))%p
                    assert phase == m*pairing(t,a,c,p)%p and phase != 0
                    tests += 1
    return tests


def lines(p,d):
    n = p**d
    return [(1,x) for x in range(n)]+[(x,1) for x in range(0,n,p)]


def stable(g,line,n):
    a,b,c,d = g
    x,y = line
    return ((a*x+b*y)*y-(c*x+d*y)*x)%n == 0


def ordered(first,second,p):
    return sum((x*v-y*u)%p != 0 for x,y in first for u,v in second)


def verify_character(p,d):
    n = p**d
    full = lines(p,d)
    low = lines(p,d-1)
    xs = list(generators(p,d,False))
    ys = list(generators(p,d-1,False))
    assert len(xs) == p**(2*d-1)*(p-1)
    count = 0
    for g in product(range(n),repeat=4):
        if det(g)%p == 0 or next(a for a in g if a%p) != 1:
            continue
        # One representative modulo scalar units.
        f = [l for l in full if stable(g,l,n)]
        e = [l for l in low if stable(g,l,n//p)]
        split = ordered(f,f,p)-2*ordered(f,e,p)+ordered(e,e,p)
        upper = sum(mul(g,a,n)==mul(a,g,n) for a in xs)
        lower = sum(mul(g,a,n//p)==mul(a,g,n//p) for a in ys)
        assert upper-lower == split
        count += 1
    assert count == p**(3*d-2)*(p*p-1)
    return count


if __name__ == "__main__":
    print("Residual orbits",sum(verify_residue(p) for p in (2,3,5,7,11,13)))
    print("Commutators",sum(verify_commutators(p,d) for p,d in
                             ((2,7),(3,5),(5,4),(7,3),(11,3))))
    print("Character values",sum(verify_character(p,d) for p,d in
                                 ((2,2),(2,3),(3,2))))
