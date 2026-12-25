"""Direct finite Fourier checks for sections in |m[O]| over odd prime fields."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q


def dot(x,y,p):
    return sum(i*j for i,j in zip(x,y)) % p


def projective(p,m):
    for i in range(m):
        for tail in product(range(p),repeat=m-i-1):
            yield (0,)*i+(1,)+tail


def kernel(rows,m,p):
    """A basis for the common kernel, using only prime field arithmetic."""
    a = [list(row) for row in rows]
    pivots = []
    for j in range(m):
        k = len(pivots)
        r = next((i for i in range(k,len(a)) if a[i][j]),None)
        if r is None:
            continue
        a[r],a[k] = a[k],a[r]
        inv = pow(a[k][j],-1,p)
        a[k] = [inv*x % p for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [(x-a[i][j]*y) % p for x,y in zip(a[i],a[k])]
        pivots.append(j)
    for j in range(m):
        if j not in pivots:
            v = [int(i == j) for i in range(m)]
            for i,idx in enumerate(pivots):
                v[idx] = -a[i][j] % p
            yield tuple(v)


class Curve:
    def __init__(self,p,A,B,C):
        self.p,self.A,self.B,self.C = p,A,B,C
        # The monic cubic has no repeated root even over the algebraic closure.
        assert (A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C) % p
        self.points = [None]+[(x,y) for x,y in product(range(p),repeat=2)
                              if (y*y-x**3-A*x*x-B*x-C) % p == 0]

    def add(self,P,R):
        if P is None or R is None:
            return R if P is None else P
        x,y = P
        u,v = R
        p = self.p
        if x == u and (y+v) % p == 0:
            return None
        if x == u:
            s = (3*x*x+2*self.A*x+self.B)*pow(2*y,-1,p)
        else:
            s = (y-v)*pow(x-u,-1,p)
        w = (s*s-self.A-x-u) % p
        return (w,(s*(x-w)-y) % p)

    def mul(self,k,P):
        t = None
        for _ in range(k):
            t = self.add(t,P)
        return t

    def jets(self,P,m):
        # At O use an equivalent triangular system by the distinct pole orders.
        if P is None:
            return [tuple(int(m-j == d) for d in [0]+list(range(2,m+1)))
                    for j in range(m+1)]
        p,A,B,C = self.p,self.A,self.B,self.C
        x0,y0 = P
        x,y = [x0]+[0]*m,[y0]+[0]*m

        def mul(u,v):
            return [sum(u[j]*v[i-j] for j in range(i+1)) % p for i in range(m+1)]

        def residual(i):
            q = mul(x,x)
            return (mul(y,y)[i]-mul(q,x)[i]-A*q[i]-B*x[i]-C*int(i == 0)) % p

        if y0:
            x[1] = 1
            z,der = y,2*y0
        else:
            y[1] = 1
            z,der = x,-(3*x0*x0+2*A*x0+B)
        for i in range(1,m+1):
            z[i] = -residual(i)*pow(der,-1,p) % p
        assert all(residual(i) == 0 for i in range(m+1))
        basis = [[1]+[0]*m,x,y]
        for _ in range(m-3):
            basis.append(mul(basis[-2],x))
        return list(zip(*basis))


def trial(E,m):
    p,pts = E.p,E.points
    n,a = len(pts),m-2
    jets = {P:E.jets(P,m) for P in pts}
    spaces,lines = {},{}
    for P in pts:
        rows = jets[P][:a]
        spaces[P] = list(kernel(rows,m,p))
        assert len(spaces[P]) == 2
        for Y in pts:
            row = jets[Y][a if Y == P else 0]
            line, = kernel(rows+[row],m,p)
            lines[P,Y] = line

    def order(s,P):
        return next(j for j,v in enumerate(jets[P]) if dot(v,s,p))

    def twice(P):
        return E.mul(2,P)

    def double(P,Y):
        return E.add(E.mul(a,P),twice(Y)) is None

    # Direct orders at all rational points, over the entire projective space.
    support = {}
    classes = Counter()
    seen = 0
    for s in projective(p,m):
        seen += 1
        contacts = [P for P in pts if order(s,P) >= a]
        if not contacts:
            continue
        P, = contacts
        rest = [Y for Y in pts for _ in range(order(s,Y)-a*int(P == Y))]
        assert len(rest) in (0,2)
        if rest:
            assert E.add(E.mul(a,P),E.add(*rest)) is None
        tau = int(bool(rest) and rest[0] == rest[1])
        sig = len(set(rest))-1
        support[s] = (sig,tau)
        classes[sig] += 1
    assert seen == (p**m-1)//(p-1)
    assert len(support) == n*(p+1)
    J = sum(double(P,Y) for P,Y in lines)
    assert J == n*(1 if m % 2 else sum(twice(Y) is None for Y in pts))
    assert classes[0] == J

    # Compare the complete sums for each requested v by summing scalar orbits.
    tests = [(0,)*m]+[jets[P][0] for P in pts]
    tests += [v for i,v in enumerate(projective(p,m)) if
              (p**m <= 3200 or i % max(1,seen//61) == 0)]
    for v in tests:
        sig0 = tau0 = eta0 = 0
        for s,(sig,tau) in support.items():
            weight = -1 if dot(v,s,p) else p-1
            sig0 += weight*sig
            tau0 += weight*tau
            eta0 += weight
        B = sum(all(not dot(v,row,p) for row in rows) for rows in spaces.values())
        pairs = [(P,Y) for (P,Y),row in lines.items() if not dot(v,row,p)]
        N = len(pairs)
        I = sum(double(P,Y) for P,Y in pairs)
        assert (sig0,tau0,eta0) == (p*N-p*p*B-n*(n-1),p*I-J,p*p*B-n)
        if not any(v):
            ap = p+1-n
            assert (sig0,tau0,eta0) == (-(p-1)*n*ap,(p-1)*J,(p*p-1)*n)
            assert -Q((p+1)*sig0,p*eta0) == Q(ap,p)
        for R in pts:
            if v == jets[R][0]:
                assert B == 1
                assert N == 3*n-2-sum(double(P,R) for P in pts)+int(E.mul(m,R) is None)
                assert I == sum(double(P,Y) and (P == R or Y == R) for P,Y in lines)
    return seen,len(tests),len(support)


def main():
    models = [(Curve(p,-27,170,0),sizes)
              for p,sizes in ((3,range(5,10)),(11,[5]),(13,[5]))]
    models += [(Curve(5,0,-1,1),[5,6]),(Curve(7,0,1,1),[5,6])]
    total = [trial(E,m) for E,sizes in models for m in sizes]
    print(len(total),"systems,",sum(x for x,y,z in total),"projective sections,",
          sum(y for x,y,z in total),"complete Fourier triples,",
          sum(z for x,y,z in total),"contact sections")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
