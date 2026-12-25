"""Check two fourth-order examples for y^2=x(x-10)(x-17), p=11."""
from math import comb, isqrt
import os
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
symbols = run_path(str(here/"prime-selmer.py"))
torus = run_path(str(here/"tame-bockstein.py"))["torus"]
p = 11


def quotient(s,row,n):
    # A_j=(sigma^j+sigma^(-j)-2)/s where s=sigma+sigma^(-1)-2.
    a,b,total = 0,1,0
    for w in row:
        total = (total+a*w) % n
        a,b = b,((2+s)*b-a+2) % n
    return total*pow(2,-1,n) % n


def test(q,a,trace,labels,moments,s_value,edge):
    n = p**a
    assert all(q % j for j in range(2,isqrt(q)+1))
    assert (q-1) % n == 0 and (q-1) % (p*n)
    assert all(pow(2,(q-1)//l,q) != 1 for l in symbols["divisors"](q-1))
    assert -sum((pow(x*(x-10)*(x-17),(q-1)//2,q)+1) % q-1
                for x in range(q)) == trace
    h = q+1-trace
    assert h % p
    entries = torus(q,h)
    row = [0]*n
    classes = {}
    x = 1
    for j in range(q//2):
        row[j % n] += 2*symbols["backward_symbol"](x,q,edge)
        for u in (x,q-x):
            if u in entries:
                classes[u] = j % p
        x = 2*x % q
    assert x == q-1
    assert [classes[u] for u in entries] == labels
    b,c,d,e = labels
    assert c == d and any(labels) and (b*e-c*d) % p == 0
    assert sum(row) == 0
    shift = next(j for j in range(q-1) if (19040*pow(2,j,q)+1) % q == 0)
    assert all(w == row[(shift-j) % n] for j,w in enumerate(row))
    assert [sum(comb(j,k)*w for j,w in enumerate(row)) % n
            for k in range(5)] == [0,0]+moments
    assert moments[0] % p == moments[1] % p == 0 and moments[2] % p
    assert quotient(0,row,n) == moments[0]
    roots = [s for s in range(0,n,p) if not quotient(s,row,n)]
    assert roots == [s_value]
    # Work in the quotient by Y^2=s(1+Y), checking the norm relation
    # and exact order on every layer.
    for m in range(1,a+1):
        modulus = p**m
        u,v = 1,0
        total = [0,0]
        for j in range(modulus):
            assert j == 0 or (u,v) != (1,0)
            total[0] = (total[0]+u) % modulus
            total[1] = (total[1]+v) % modulus
            u,v = (u+s_value*v) % modulus,(u+(1+s_value)*v) % modulus
        assert (u,v) == (1,0) and total == [0,0]
    print("prime",q,"order",h,"labels",labels,"moments",moments,
          "s",s_value,"modulo",n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    os.chdir(here)
    edge = symbols["read_table"]()
    test(7019,2,-132,[0,0,0,4],[99,66,76],99,edge)
    test(122453,3,6,[4,10,10,3],[308,968,547],1111,edge)
