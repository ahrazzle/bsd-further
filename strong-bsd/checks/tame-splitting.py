"""Extract two formal coefficients at depth 17 without using Frobenius matrices."""
from fractions import Fraction
from functools import lru_cache

p = 11
n = 17
mod = p**n
digit = (p-1)//2
f = {0:1, 2:-73, 3:72}


def mul(a,b):
    terms = {}
    for i,x in a.items():
        for j,y in b.items():
            t = i+j
            terms[t] = (terms.get(t,0)+x*y) % mod
    return {i:x for i,x in terms.items() if x}


@lru_cache(None)
def power(r):
    return mul(power(r-1),f) if r else {0:1}


delta = power(p).copy()
for i,x in f.items():
    delta[p*i] = (delta.get(p*i,0)-x) % mod
assert all(x % p == 0 for x in delta.values())


@lru_cache(None)
def transition(k):
    """Images of polynomial numerators times f^(-k-1/2), by exponent mod p."""
    h = max(0,(k-digit+p-1)//p)
    v = power(digit+p*h-k)
    b = Fraction(1)
    data = [[] for _ in range(p)]
    for j in range(n):
        m = (b.numerator*pow(b.denominator,-1,mod)) % mod
        for r,z in v.items():
            x = m*z % mod
            if x:
                data[(digit-r)%p].append((h+j,r,x))
        v = mul(v,delta)
        b *= Fraction(-2*h-1-2*j,2*(j+1))
    assert not v
    return data


def extract(state):
    out = {}
    for (k,i),x in state.items():
        for l,j,y in transition(k)[i%p]:
            assert (i+j-digit)%p == 0
            u = (l,(i+j-digit)//p)
            assert u[1] >= 0
            out[u] = (out.get(u,0)+x*y) % mod
    return {key:x for key,x in out.items() if x}


def constant(state):
    return sum(x for (k,i),x in state.items() if i == 0) % mod


def direct(N):
    """4^j [z^j] C(z), via the differential equation 2 f C' + f' C = 0."""
    vals = [1,0,8*73]
    for j in range(3,N+2):
        b = 2*73*(j-1)*16*vals[-2]-72*(2*j-3)*64*vals[-3]
        a,r = divmod(b,2*j)
        assert not r
        vals.append(a)
    return tuple(vals[i]*pow(4,-i,mod) % mod for i in (N,N+1))


def main():
    A,B = {(0,0):1},{(0,-1):1}
    s = 0
    for k in range(1,n+1):
        A,B = extract(A),extract(B)
        a,b = constant(A),constant(B)
        idx = (p**k-1)//2
        if k <= 4:
            assert (a,b) == direct(idx)
        assert a%p == pow(7,k,p)
        t = -b*pow(a,-1,p**k) % p**k
        assert (t-s) % p**(k-1) == 0
        s = t
    print("indices",idx,idx+1,"residues",a,b,"mod",mod)
    print("slope",s)
    assert s == 272626343409054346


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
