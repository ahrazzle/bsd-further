"""Check explicit governing bits and finite identities of the transferred means."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod

D = 15121
S0 = (2, 3, 5, 7, 17)
S1 = S0 + (19, 15121, 16673, 21727)


def primes(n):
    sieve = bytearray([1])*(n+1)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytearray((n-p*p)//p+1)
    return [p for p in range(2, n+1) if sieve[p]]


def leg(a, p):
    x = pow(a, (p-1)//2, p)
    return -1 if x == p-1 else x


def root(n, p):
    assert leg(n,p) == 1
    s, l = 0, p-1
    while not l % 2:
        l //= 2
        s += 1
    t = 2
    while leg(t,p) == 1:
        t += 1
    b, x, r = pow(t,l,p), pow(n,l,p), pow(n,(l+1)//2,p)
    while x != 1:
        i, y = 0, x
        while y != 1:
            i, y = i+1, y*y % p
        z = pow(b, 2**(s-i-1), p)
        r, s, b = r*z % p, i, z*z % p
        x = x*b % p
    assert r*r % p == n % p
    return r


def bit(a, n, q):
    r = root(n,q)
    v = leg(a+r,q)
    assert v == leg(a-r,q) != 0
    return int(v < 0)


def selected(q, s):
    if q in s or q % 8 != 1 or any(leg(q,p) != (1 if p != 17 else -1)
                                    for p in s[1:]):
        return False
    return s == S0 or pow(q,(D-1)//4,D) == 1


def radical(q, s):
    if s == S0:
        u = bit(3,10,q)
        v = u ^ bit(1,-7,q)
        w = bit(1,-1,q)
    else:
        u = 0
        v = bit(71,D,q)
        w = bit(121,D,q)
    return w + 2*v + 4*u


def examples():
    ps = primes(500000)
    assert all(p in ps for p in S1)
    for s in (S0,S1):
        first, count = {}, {}
        for q in ps:
            if selected(q,s):
                r = radical(q,s)
                first.setdefault(r,q)
                count[r] = count.get(r,0)+1
        print("First representatives", sorted(first.items()), "counts", sorted(count.items()))



# Rational tangent points for the B twists. Rows correspond to X and Y.
TANGENTS = {
    33289: (((-380,48825709,508531),(0,1,1),(-4,2173,-559477)),
            ((0,1,1),(7,-11210,801413),(-16,1617947,20707))),
    185161: (((188,-44168441,516185),(0,1,1),(-16,-96031,12686519)),
             ((0,1,1),(-3,9718,378025),(-538,-65942681,-1376731))),
    130489: (((107,-26340782,-277955),(0,1,1),(-100,-244373,38664397)),
             ((0,1,1),(79,625018,-72656405),(48,5791343,-106007))),
    303409: (((57,-15272210,190069),(0,1,1),(-68,23191,-25388159)),
             ((0,1,1),(24,-316303,-37122055),(6,-468751,-18499))),
}


def unit(x,p):
    assert x
    v=0
    while not x%p:
        v+=1
        x//=p
    return v,x


def hilbert(a,b,p):
    if not p:
        return int(a<0 and b<0)
    x,u=unit(a,p)
    y,v=unit(b,p)
    if p==2:
        return ((u-1)*(v-1)//4+x*((v*v-1)//8)+y*((u*u-1)//8))%2
    return (((p-1)//2)*x*y+(leg(u,p)<0)*y+(leg(v,p)<0)*x)%2


def lift(n,d,p,e):
    m=p**e
    i,u=unit(n,p)
    j,v=unit(d,p)
    assert i>=j and (i-j)%2==0
    a=u*pow(v,-1,m)%m
    if p==2:
        assert a%8==1
        z=1
        for t in range(3,e):
            if (a-z*z)%(2**(t+1)):
                z+=2**(t-1)
    else:
        z=root(a,p)
        for t in range(1,e):
            z=(z-(z*z-a)*pow(2*z,-1,m))%m
    assert (z*z-a)%m==0
    return z*p**((i-j)//2)


def tangent_check(q,alpha,beta,tangents):
    roots=(0,-30*D*q,-51*D*q)
    forms,lines=[],[]
    for i,T in enumerate(tangents):
        j,k=(i+1)%3,(i+2)%3
        form,line=[0]*4,[0]*4
        f=(roots[j]-roots[k],alpha[j],-alpha[k])
        assert sum(u*t*t for u,t in zip(f,T))==0
        for a,b,v in zip((0,j+1,k+1),f,T):
            form[a]=b
            line[a]=b*v
        forms.append(form)
        lines.append([t//gcd(*line) for t in line])
    total=0
    for p in (0,2,3,5,7,17,D,q):
        if not p:
            z=[0]+[isqrt(2**180//b) for b in alpha]
        else:
            e=44 if p==2 else 14
            if p==D:
                x=D*D+(-30*D*q if alpha[0]==D else 0)
                z=[1]+[lift(x-r,b,p,e) for r,b in zip(roots,alpha)]
            else:
                z=[0]+[lift(1,b,p,e) for b in alpha]
            assert all(sum(c*t*t for c,t in zip(f,z)) % p**e==0 for f in forms)
        bits=set()
        for i in range(8):
            point=[z[0]]+[(-1)**((i>>j)&1)*z[1+j] for j in range(3)]
            vals=[sum(c*t for c,t in zip(f,point)) for f in lines]
            if p and any(not v%(p**(e-4)) for v in vals):
                continue
            if not p and any(abs(v)<=sum(map(abs,f)) for v,f in zip(vals,lines)):
                continue
            bits.add(sum(hilbert(v,b,p) for v,b in zip(vals,beta))%2)
        assert len(bits)==1,(q,p,alpha,beta,bits)
        total^=bits.pop()
    return total


def check_B():
    X,Y,Z=(D,1,D),(1,D,D),(-30,-70,21)
    for q,rows in TANGENTS.items():
        assert selected(q,S1)
        expected=radical(q,S1)
        u=tangent_check(q,X,Y,rows[0])
        v=tangent_check(q,X,Z,rows[0])
        w=tangent_check(q,Y,Z,rows[1])
        print(q,expected,w+2*v+4*u)
        assert expected==w+2*v+4*u

# The tuple gives the line, q, and k,l,n,h. The three square roots in
# the projective model have absolute values 10(k,l,n)/h.
WITNESSES = [
    (1, 9241, 13, 36, 149, 10),
    (2, 31249, 3841, 13437, 17812, 250),
    (3, 139729, 2644, 905, 2633, 30),
    (4, 330409, 146, 1277, 2361, 10),
    (5, 456241, 64875, 21817, 44062, 310),
    (6, 1129, 687, 442, 59, 70),
    (7, 231510889, 14993, 15247, 45699, 20)
]


def check_E():
    for label,q,k,l,n,h in WITNESSES:
        assert all(q % p for p in range(2,isqrt(q)+1))
        assert selected(q,S0) and radical(q,S0)==label
        u,v=1,1
        for i,(a,b) in enumerate(((10,-70),(1,-1),(2,-2))):
            if label>>i & 1:
                u=u*a//gcd(u,a)**2
                v=v*b//gcd(v,b)**2
        w=u*v//gcd(u,v)**2
        scale=Q(10,h)
        x=u*(k*scale)**2
        assert x-10*q == v*(l*scale)**2
        assert x-17*q == w*(n*scale)**2
        y=abs(u*v)//gcd(u,v)*k*l*n*scale**3
        assert y and y*y == x*(x-10*q)*(x-17*q)


def transfer():
    for p in primes(120):
        if p in S0:
            continue
        lam=Q(1,p)
        a=-sum(leg(j*(j-10)*(j-17),p) for j in range(p))
        mu=Q(a,p+1)
        omega=(1+lam-a*lam)/(1+lam)**2
        B=lambda z: 1-omega*lam-(1-omega)*z
        for z in (Q(3,4),Q(4,5),Q(1)):
            t=lam/z
            alpha,beta=(t-lam*z)/(1-lam*lam),(z-lam*t)/(1-lam*lam)
            assert 0 <= alpha <= alpha+beta <= 1
            for e in (1,-1):
                assert alpha-beta*e == (t-z*e)/(1-lam*e)
            den=(1-lam)/(1-t*t) + lam/(1+lam)**2
            r=lam/(1+lam)**2/den
            assert (1-r)*(1+alpha-beta*mu)/2 == B(z)/(2*(1-t)*den)
            assert (1-r)*(1-alpha+beta*mu)/2 == B(-z)/(2*(1+t)*den)
            def tilt(e):
                return 1-z*(1+(p+1)*e)/(p+2)
            avg1=sum((1+u*mu)*tilt(u)/2 for u in (1,-1))
            avg2=sum((1+u*mu)*(1+v*mu)*tilt(u*v)/4 for u in (1,-1) for v in (1,-1))
            assert avg1 == 1-z*(1+a)/(p+2)
            assert avg2 == 1-z*(1+(p+1)*mu*mu)/(p+2)
            if z==1:
                F=1+lam-a*lam
                K=(1+lam)/((1+lam)**2-a*a*lam*lam)
                assert avg1/F == K*avg2 == 1/(1+2*lam)
    print("Seven E points, twelve B pairing entries and 75 local transfer laws checked")


if __name__ == "__main__":
    examples()
    check_E()
    check_B()
    transfer()
