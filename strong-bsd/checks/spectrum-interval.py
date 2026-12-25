"""Exact checks for spectrum-interval.md. Run with the Python standard library."""
from fractions import Fraction as F
from math import comb, inf
from typing import NamedTuple


# Coefficients of Delta(x,1), in order of ascending degree.
POLYS = {389: (1, -8, 4, 4, 0), 1088: (156, -100, 4, 4, 0)}


class Ball(NamedTuple):
    infinity: bool
    residue: int
    depth: int
    index: int
    kind: int | None   # None marks the special model 4*p^(2*index)*u


def valuation(x, p):
    if not x:
        return inf
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def order_data(d, p):
    v = valuation(d, p)
    m = d // p**v
    if p == 2:
        if v % 2:
            assert v >= 3
            return (v-3)//2, 0
        if m % 4 == 3:
            assert v >= 2
            return (v-2)//2, 0
        return v//2, (1 if m % 8 == 1 else -1)
    if v % 2:
        return v//2, 0
    return v//2, (1 if pow(m, (p-1)//2, p) == 1 else -1)


def partition(curve, p):
    def visit(infinity, x, depth):
        poly = POLYS[curve][::-1] if infinity else POLYS[curve]
        c = [sum(comb(i, j)*poly[i]*x**(i-j) for i in range(j, 5))
             for j in range(5)]
        values = [valuation(a, p)+j*depth for j, a in enumerate(c)]
        if values[0]+(3 if p == 2 else 1) <= min(values[1:]):
            yield Ball(infinity, x, depth, *order_data(c[0], p))
        elif (values[0] >= values[1] and values[1] < min(values[2:])
              and values[1] >= valuation(4, p)
              and (values[1]-valuation(4, p)) % 2 == 0):
            yield Ball(infinity, x, depth, (values[1]-valuation(4, p))//2, None)
        else:
            for i in range(p):
                yield from visit(infinity, x+i*p**depth, depth+1)

    balls = [ball for x in range(p) for ball in visit(False, x, 1)]
    balls.extend(visit(True, 0, 1))
    assert sum(F(1, (p+1)*p**(b.depth-1)) for b in balls) == 1
    return balls


def trace(curve, p):
    # Direct counts on the given integral cubic, including the singular fiber.
    a3, a4, a6 = (1, -2, 0) if curve == 389 else (0, -25, 39)
    n = sum((y*y+a3*y-x**3-x*x-a4*x-a6) % p == 0
            for x in range(p) for y in range(p))
    return p-n


def endpoint(curve, p, balls, ap):
    cp = 4 if (curve, p) == (1088, 2) else 1
    val = sum(F(p**b.index*(1 if b.kind is None else 2 if b.kind == 1 else 0)*p,
                (p+1)**2*p**(b.depth-1)) for b in balls)
    assert val == cp*(1-F(ap, p)+F(int(curve % p != 0), p))/(1+F(1, p))**2
    return val


def check_matrix(p, balls, ap, z):
    """Test the operator relation on one, using a rational z strictly inside."""
    q = F(1, p)
    zp = q/z
    R = zp/z
    assert q < R < 1
    beta = (1-z*z)/(1-zp*zp)
    gamma = (1-q)/(1-q*R)
    a = (R-q)/(1-q)
    b = q/(1-q*R)
    size = len(balls)+sum(v.kind is None for v in balls)

    def apply(vec):
        out = [F(0)]*size
        j = len(balls)
        mean = F(0)
        for i, ball in enumerate(balls):
            depth = ball.depth
            k = ball.index
            c = beta*R**(depth-k)
            if ball.kind is None:
                low = vec[i]*gamma*R**(-k)
                out[i] += c*((1-(1-R)*a*b)*vec[i]+b*(1-a)*vec[j])
                out[j] += c*((1-R)*a*vec[i]+a*vec[j])
                j += 1
            else:
                chi = ball.kind
                low = vec[i]*beta*R**(-k)*(1-chi*zp)/(1-chi*z)
                out[i] += low*beta*R**depth
            mean += low*F(1, (p+1)*p**(depth-1))
            for h in range(1, depth):
                arm = low*beta*(1-R)*R**h/p**(depth-h)
                for l, other in enumerate(balls):
                    if (other.infinity == ball.infinity and
                            (other.residue-ball.residue) % p**h == 0):
                        out[l] += arm
        for i in range(len(balls)):
            out[i] += (1-beta*R)*mean
        return out

    one = [F(int(i < len(balls))) for i in range(size)]
    first = apply(one)
    second = apply(first)
    T = ((1+R)*(1-q)**2-ap*q*z*(1-R)**2)/(1-zp*zp)**2
    D = beta**2*R
    assert all(y == T*x-D*e for x, y, e in zip(first, second, one))
    U = ap*q*z+q*(z*z+q)
    B = 1+2*q-q*(z*z+q+zp*zp)
    assert (1-T+D)*(1-q*R)**2 == (1-R)**2*U
    assert (1-D)*(1-q*R)**2 == (1-R)*B
    assert (1-q*R)**2*U**2-(B+(1-R)*U)*U+U == U*(1-B)+R*(1-2*q+q*q*R)*U**2


if __name__ == "__main__":
    total = 0
    for label in POLYS:
        for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 389):
            cells = partition(label, prime)
            trace_p = trace(label, prime)
            value = endpoint(label, prime, cells, trace_p)
            if label % prime == 0 or prime == 2:
                print("curve, prime, balls, depth, special balls, nu(0)",
                      label, prime, len(cells), max(b.depth for b in cells),
                      sum(b.kind is None for b in cells), value)
            if prime < 389 and label % prime:
                for numerator in (4, 6, 8, 10, 12, 14, 16, 18, 19):
                    if numerator*numerator*prime > 400:
                        check_matrix(prime, cells, trace_p, F(numerator, 20))
                        total += 1
    print("All exact endpoint checks and", total, "matrix cases passed.")
