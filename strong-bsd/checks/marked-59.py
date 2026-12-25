"""Check the choice of CM data and the exact auxiliary twist in marked-59.md.

Requires cypari2. All operations after the Hecke list use Python integers.
"""
from math import isqrt

from cypari2 import Pari

N = 19040
D = 59
AUX = (19, 29, 41, 53)
S = 1 << 160
CUTOFF = 1 << 17


def chi(n):
    a = pow(n, (D-1)//2, D)
    return a if a < 2 else -1


def atan_reciprocal(n):
    return sum((-1)**j * (S // ((2*j+1) * n**(2*j+1))) for j in range(128))


def main():
    assert chi(2) == -1
    assert all(chi(p) == 1 for p in (3, 5, 7, 17, *AUX))
    pari = Pari()
    pari("default(nbthreads,1)")
    pari.allocatemem(64 << 20,512 << 20,silent=True)
    curve = pari.ellinit([0, -27, 0, 170, 0])
    assert int(pari.ellglobalred(curve)[0]) == N
    twist = pari.ellinit(pari.elltwist(curve, -D))
    assert int(pari.ellglobalred(twist)[0]) == N*D*D
    assert int(pari.ellrootno(twist)) == 1
    a = [0] + list(map(int, pari.ellan(curve, CUTOFF)))
    assert all(abs(z) <= 2*j for j, z in enumerate(a))
    assert [p+1-a[p] for p in AUX] == [16, 36, 44, 64]
    assert a[D] == -12
    pi = 16*atan_reciprocal(5) - 4*atan_reciprocal(239)
    x, y = isqrt(17*S*S), isqrt(10*S*S)
    for _ in range(12):
        x, y = (x+y)//2, isqrt(x*y)
    assert abs(x-y) <= 2
    omega_minus = pi*S//x
    assert S//2 < omega_minus < S
    z = -(2*pi*S//(D*isqrt(N*S*S)))
    assert abs(z) < S//1000
    term = rho = S
    for j in range(1, 33):
        term = term*z//(j*S)
        rho += term
    assert 0 < rho < S-S//1800
    power, value = S, 0
    for j in range(1, CUTOFF+1):
        power = power*rho//S
        value += 2*chi(j)*a[j]*power//j
    scaled = isqrt(D*S*S)*value//S
    assert abs(scaled-32*omega_minus) < S >> 65
    zprod = 1
    for p in AUX:
        zprod *= p+1-a[p]
    assert zprod % 48 == 0
    print("twist conductor", N*D*D)
    print("sqrt(59) L(E_-59,1) / omega_minus", scaled/omega_minus)
    print("Z, a_59", zprod, a[D])
    print("Fourier test scalar", (1-D-a[D])*(zprod//48))


if __name__ == "__main__":
    main()
