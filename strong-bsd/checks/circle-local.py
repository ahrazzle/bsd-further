"""Independent local checks for the two quadratic phase sums at conductor 389."""
from fractions import Fraction as F


def complete(p, e, h):
    """Direct four-variable sums, grouped by primitive slope modulo p^h."""
    q, m = p**e, p**h
    hist = [[0]*q for _ in range(q)]
    for x0 in range(q):
        values = [(x2*x2+x0*x2) % q for x2 in range(q)]
        for x1 in range(q):
            for x3 in range(q):
                row = hist[(x0*x3-x1*x1) % q]
                shift = (2*x0*x1-x1*x3-x0*x3) % q
                for y in values:
                    row[(y+shift) % q] += 1
    ramanujan = [q*int(j == 0) - (q//p)*int(j % (q//p) == 0) for j in range(q)]
    out = {}
    for infinity in (False, True):
        for u in range(0, q, p if infinity else 1):
            a, b = (1+u, u) if infinity else (1+u, 1)
            value = sum(hist[x][y]*ramanujan[(a*x+b*y) % q]
                        for x in range(q) for y in range(q))
            label = (infinity, u % m)
            out[label] = out.get(label, 0) + F(value, q**4)
    return out


def test_local(p, e, h):
    m = p**h
    upper = complete(p, e, h)
    lower = complete(p, e-1, h)
    assert upper.keys() == lower.keys()
    for (infinite, u), value in upper.items():
        if infinite:
            count = sum((u+u*u*z-(1+u-2*u*u)*z*z) % m == 0 for z in range(m))
        else:
            count = sum((y*y+y-u**3-u*u+2*u) % m == 0 for y in range(m))
        assert value + lower[infinite, u] == F((p-1)*count, p*m)
    print("p, e, h", (p, e, h), "checked slopes", len(upper))


def add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x, y = A
    u, v = B
    if x == u and y+v == -1:
        return None
    slope = (3*x*x+2*x-2)/(2*y+1) if A == B else (y-v)/(x-u)
    z = slope*slope-x-u-1
    return z, -1-y+slope*(x-z)


def multiple(A, n):
    result = None
    for _ in range(n):
        result = add(result, A)
    return result


def mod_fraction(x, m):
    return x.numerator*pow(x.denominator, -1, m) % m


def local_logs(bits):
    """c_n = [z^n] (1-2z^2+4z^3+9z^4)^(-1/2)."""
    coeff = [1]
    for n in range(1, 2*bits+2):
        t = -sum((2*n-k)*v*coeff[n-k]
                 for k, v in ((2, -2), (3, 4), (4, 9)) if k <= n)
        assert t % (2*n) == 0
        coeff.append(t//(2*n))

    def half_log(z):
        modulus = 2**bits
        unit = mod_fraction(z/2, modulus)
        out = 0
        for n, c in enumerate(coeff, start=1):
            twos = n & -n
            out += c*(2**(n-1)//twos)*pow(unit, n, modulus)*pow(n//twos, -1, modulus)
        return out % modulus

    P = (F(0), F(0))
    Q = (F(1), F(0))
    first, second = multiple(P, 5), multiple(Q, 5)
    z1, z2 = first[0]/first[1], second[0]/second[1]
    assert (z1, z2) == (F(9462, 7003), F(45026, 184729))
    m = 2**bits
    ratio = half_log(z2)*pow(half_log(z1), -1, m) % m
    for j in range(1, 6):
        k = dyadic_coordinate(ratio, j)
        A = add(multiple(P, k), (Q[0], -1-Q[1]))
        assert A is not None and A[0].denominator % (4**j) == 0
    return ratio


def dyadic_coordinate(ratio, j):
    m = 2**(j-1)
    u = ratio % m
    return u + m*((3-u)*pow(m, -1, 5) % 5)


def norm2(a):
    return a[0]**2+a[1]**2


def reduced_basis(h, k):
    a, b = (h, 0), (-k, 1)
    while True:
        if norm2(a) > norm2(b):
            a, b = b, a
        t = (2*(a[0]*b[0]+a[1]*b[1])+norm2(a))//(2*norm2(a))
        if t == 0:
            break
        b = b[0]-t*a[0], b[1]-t*a[1]
    assert abs(a[0]*b[1]-a[1]*b[0]) == h
    assert 2*abs(a[0]*b[0]+a[1]*b[1]) <= norm2(a) <= norm2(b)
    assert all((x+k*y) % h == 0 for x, y in (a, b))
    return a, b


def main():
    for p, e, h in ((2, 2, 1), (2, 3, 2), (2, 4, 2), (2, 5, 3),
                    (3, 2, 1), (3, 3, 2), (5, 2, 1)):
        test_local(p, e, h)
    ratio = local_logs(256)
    vectors = [None]
    jumps = []
    for j in range(1, 258):
        k = dyadic_coordinate(ratio, j)
        h = 5*2**(j-1)
        a, _ = reduced_basis(h, k)
        vectors.append(a)
        if j == 1:
            continue
        b = vectors[-2]
        assert norm2(b) <= norm2(a) <= 4*norm2(b)
        determinant = abs(a[0]*b[1]-a[1]*b[0])
        if determinant:
            assert 2*determinant == h and 4*norm2(b) >= h
            jumps.append(j-1)
    print("Independent consecutive minima at", len(jumps), "of the first 256 levels.")
    print("First twelve", jumps[:12])
    print("Last five", jumps[-5:])
    for j in (4, 8, 12, 16, 20):
        print("j, k, shortest", j, dyadic_coordinate(ratio, j), vectors[j])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
