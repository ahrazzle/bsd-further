"""Rational intervals for the rank-two witness, Python 3.10+.

Only integer arithmetic enters the bounds. Use alongside real-1088.md.
"""
from math import gcd, isqrt

S = 10**310


def ceildiv(x, y):
    return -((-x)//y)


class I:
    """Closed interval [lo/S, hi/S] with outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, b):
        if type(b) is int:
            b = I(S*b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        if type(b) is int:
            return I(self.lo*b, self.hi*b) if b >= 0 else I(self.hi*b, self.lo*b)
        vals = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(vals)//S, ceildiv(max(vals), S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int:
            assert b > 0
            return I(self.lo//b, ceildiv(self.hi, b))
        assert b.lo > 0
        return I(self.lo*S//(b.hi if self.lo >= 0 else b.lo),
                 ceildiv(self.hi*S, b.lo if self.hi >= 0 else b.hi))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def abs(self):
        return I(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def maximum(self, b):
        return I(max(self.lo, b.lo), max(self.hi, b.hi))

    def log(self):
        assert self.lo > 0
        return I(logpoint(self.lo, S).lo, logpoint(self.hi, S).hi)

    def scale(self, n, d):
        assert 0 <= n <= d and d > 0
        return I(self.lo*n//d, ceildiv(self.hi*n, d))

    def out(self, digits=75):
        unit = 10**(310-digits)

        def show(n):
            a, b = divmod(abs(n), 10**digits)
            return ("-" if n < 0 else "") + f"{a}.{b:0{digits}d}"

        return "[" + show(self.lo//unit) + ", " + show(ceildiv(self.hi, unit)) + "]"


def arctan_inv(n):
    acc = I(0)
    for j in range(170):
        acc += (-1)**j*(I(S)/((2*j+1)*n**(2*j+1)))
    nxt = I(S)/(341*n**341)
    return acc+I(0, nxt.hi)


def logratio(num, den):
    # 1 <= num/den <= 2, log = 2 atanh((num-den)/(num+den)).
    assert den <= num <= 2*den
    l = (num-den)*S//(num+den)
    h = ceildiv((num-den)*S, num+den)
    l2, h2 = l*l//S, ceildiv(h*h, S)
    lo, hi = 0, 0
    for j in range(110):
        lo += 2*l//(2*j+1)
        hi += ceildiv(2*h, 2*j+1)
        l, h = l*l2//S, ceildiv(h*h2, S)
    # The exact next ratio is at most 1/9.
    return I(lo, hi+ceildiv(3*h, 221))


LOG2 = logratio(2, 1)
PI = 16*arctan_inv(5)-4*arctan_inv(239)


def logpoint(num, den=1):
    assert num > 0 and den > 0
    k = num.bit_length()-den.bit_length()
    if k >= 0:
        den <<= k
    else:
        num <<= -k
    if num < den:
        k -= 1
        num *= 2
    return k*LOG2+logratio(num, den)


def period():
    root = I(17*S).sqrt()
    a, b = (5+root).sqrt(), (5-root).sqrt()
    for _ in range(8):
        a, b = (a+b)/2, (a*b).sqrt()
    return 2*PI/I(b.lo, a.hi)


def dup(a, b):
    a2, b2 = a*a, b*b
    return (a2*a2+50*a2*b2-312*a*b*b2+469*b2*b2,
            4*a2*a*b+4*a2*b2-100*a*b*b2+156*b2*b2)


def height(x):
    u = max(abs(x), 1)
    a, b = I(S*x)/u, I(S)/u
    out = logpoint(u)
    v = gcd(*dup(x, 1))
    assert v == (64 if x in (-1, 7) else 1)
    f, g = dup(x, 1)
    assert f//v % 2 == 1 and g//v % 2 == 0
    out -= logpoint(v)/4
    for j in range(1, 147):
        a, b = dup(a, b)
        d = a.abs().maximum(b.abs())
        out += d.log()/(4**j)
        # Both F and G are nonnegative on the real locus.
        if a.lo >= b.abs().hi:
            a, b = I(S), b/a
        elif b.lo >= a.abs().hi:
            a, b = a/b, I(S)
        else:
            a, b = a/d, b/d
    error = (logpoint(832)/(3*4**146)).hi
    return out+I(-error, error)


def saturation(a, b, c):
    assert a.lo > 0 and b.lo > 0
    assert (a+b+2*c.abs()).hi*5 < 11*S
    assert ((I(S)*11/20)+logpoint(128)/3).hi < logpoint(9).lo
    assert {gcd(*dup(x, 1), 128) for x in range(128)} == {1, 16, 64}
    assert 1123**2 < 100*13133
    points = set()
    for h in (1, 2):
        for k in range(-8, 9):
            if gcd(k, h) > 1:
                continue
            y2 = k**3+k*k*h*h-25*k*h**4+39*h**6
            if y2 >= 0 and isqrt(y2)**2 == y2:
                points.add((k, h, isqrt(y2)))
    assert points == {(-6, 1, 3), (-5, 1, 8), (-1, 1, 8), (1, 1, 4),
                      (2, 1, 1), (3, 1, 0), (5, 1, 8), (7, 1, 16)}


def trace(p):
    if p == 2:
        return 0
    if p == 17:
        return -1
    return -sum(0 if (v := x**3+x*x-25*x+39) % p == 0
                else 1 if pow(v, (p-1)//2, p) == 1 else -1 for x in range(p))


def coefficient():
    # The endpoint also supplies constants of integration for both kernels.
    count, terms = 1050, 900
    q = I(S*1088).sqrt()/(2*PI)
    end = I(S*count)/q
    logend = end.log()
    assert end.lo > 82*logpoint(10).hi
    exp_bound = I(0, 10**(310-82))
    assert end.hi < 201*S

    # A(z)=sum (-z)^k/(k!*k^2).  EA(z)=z*A'(z).
    arr = [I(0)]
    factor = I(S)
    for k in range(1, terms+2):
        factor = -factor*end/k
        arr.append(factor/(k*k))
    rem = arr.pop().abs().hi
    assert rem < 10**(310-100)
    endpoint = sum(arr)+I(-rem, rem)
    err = rem*(terms+1)
    eendpoint = sum(k*t for k, t in enumerate(arr))+I(-err, err)
    gamma = -logend-eendpoint-exp_bound/end
    wend = exp_bound/(end*end)

    # Only logs of prime factors are needed.
    aa, logs = [0, 1], [None, I(0)]
    for n in range(2, count+1):
        p = next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)
        a = (trace(p) if n == p else aa[p])*aa[n//p]
        if n % (p*p) == 0 and p not in (2, 17):
            a -= p*aa[n//(p*p)]
        aa.append(a)
        logs.append(logpoint(n) if p == n else logs[p]+logs[n//p])
    assert aa[5] == -4 and aa[151] == -8
    logq = q.log()
    result = I(0)
    for n in range(1, count+1):
        if not aa[n]:
            continue
        xlog = logs[n]-logq
        val = I(0)
        for t in reversed(arr):
            val = val.scale(n, count)+t
        val += I(-rem, rem)
        w = wend+(xlog-logend)*(xlog+logend+2*gamma)/2+val-endpoint
        result += 2*aa[n]*w/n
    tail = (4*q*q*q*exp_bound/(count*count)).hi
    return result+I(-tail, tail)


def main():
    a, b, psum = map(height, (-1, 7, -6))
    c = (psum-a-b)/2
    saturation(a, b, c)
    reg = a*b-c*c
    omega = period()
    leading = coefficient()
    ratio = leading/(omega*reg)
    for name, val in [("H(P)", a), ("H(Q)", b), ("B(P,Q)", c),
                      ("Reg", reg), ("Omega", omega), ("L''/2", leading),
                      ("Quotient", ratio)]:
        print(name, val.out())
    assert ratio.lo < S < ratio.hi and (ratio-1).abs().hi < 10**(310-75)


if __name__ == "__main__":
    main()
