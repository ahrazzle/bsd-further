"""Prime-trace candidates for dyadic-seventh.cc. Run with cypari2."""
from fractions import Fraction as Q
from math import factorial


def packing(r,h,c,k):
    for n in range(1,64):
        assert 2*sum(i.bit_count() for i in range(n)) <= n*(k-1+Q(n,2**k))
    b = h+(1-Q(1,2**k))*c
    return (h+k*c)/b*factorial(r//2+1)*(2/(Q(3141,1000)*b))**(r//2)


def constants():
    assert Q(314,100)*128/Q(1973,100)>Q(2035,100)
    assert 4*Q(16,10)*2*8192*20*Q(282,1000)*Q(100,99) < Q(2718,1000)**20*Q(135,100)/1000
    e = Q(973,100)
    assert (4*Q(2974,100)/e/Q(1371,1000))**2 < 239
    assert (2*Q(1831,100)/e)**16 < 2*28467**2
    assert 2**7*(4*Q(2433,100)/e)**8 < 113300**2
    h = lambda depth: Q(254,1000)+Q(693,1000)*depth/32
    assert 128*28467*packing(16,h(31),h(35)-h(31),3) < 42*10**9
    assert Q(113300,32)*packing(8,h(27),h(35)-h(27),2) < 97100


def supply():
    from cypari2 import Pari
    pari = Pari()
    pari.allocatemem(1<<27,silent=True)
    pari("default(nbthreads,1); curve = ellinit([0,1,1,-2,0])")
    for a in range(0,1<<23,1<<18):
        lo = max(a,8193)
        hi = a+(1<<18)-1
        rows = pari(f"apply(p->[p,ellap(curve,p)],select(p->p%4==1,primes([{lo},{hi}])))")
        for p,v in rows:
            print(int(p),int(v))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    constants()
    supply()
