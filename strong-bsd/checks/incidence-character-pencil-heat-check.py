#!/usr/bin/env python3
"""Exact formal-group checks and a log-sine model for the real singularity."""

from fractions import Fraction as Q
from math import gamma, pi, tan


def formal_checks():
    count = 0
    for p, n in [(3, 4), (5, 8), (11, 16), (101, 96)]:
        lam = Q(1, p)
        b = 1 / (n * (1 - lam))  # b_p / log p
        for u in (Q(4, 5), Q(1, 2), Q(2, 5), Q(1, 7)):
            if u <= lam:
                continue
            c = (p * u - 1) / (n * (1 - u))
            r = c / (1 + c)
            c1 = (u - 1) / (n * (1 - lam * u))
            a = (1 - u) * (1 - lam) / (1 - lam * u)
            zbeta = a / r  # z * beta * log p
            for k in range(13):
                geometric = [(1 - u) * u ** (j - 1) for j in range(1, k + 1)]
                assert 1 - sum(geometric) == u**k
                I = sum(w * n * p**i for i, w in enumerate(geometric))
                I1 = n * (1 - lam) * k
                assert 1 + c * I == (p * u) ** k
                assert b * I1 == k

                # On E_j with j <= k, translating by P leaves E_j invariant.
                # For j > k the translated points have depth exactly k.
                depth = sum(w * (j + lam / (1 - lam))
                            for j, w in enumerate(geometric, 1)) + k * u**k
                assert 1 - a * depth == u**k
                assert 1 + c1 - zbeta * r * (depth - b) == u**k
                assert c1 * (lam * u) ** k == -zbeta * b * r * (lam * u) ** k
                count += 1
    print(f"Exact formal identities at {count} parameter/depth choices")


def model_checks():
    # The nth Fourier coefficient of |2 sin(pi t)|^s has ratio
    # (n-s/2)/(n+1+s/2) from n to n+1 and constant Gamma(1+s)/Gamma(1+s/2)^2.
    for z in (0.25, 0.125, 0.03125, 0.0078125):
        M = gamma(z) / gamma((1 + z) / 2)**2
        beta = 2 * M * tan(pi * z / 2)
        F, k = 1.0, gamma(1 + z) / gamma(1 + z / 2)**2
        rescaled = []
        for j in range(128):
            F *= (j - (z - 1) / 2) / (j + 1 + (z - 1) / 2)
            k *= (j - z / 2) / (j + 1 + z / 2)
            n = j + 1
            G = -k / (z * F)
            if n in (32, 64, 128):
                rescaled.append(n**3 * (G - beta / (2 * n)))
        assert 0 < abs(rescaled[0]) < 0.1
        assert max(rescaled) - min(rescaled) < 0.001 * abs(rescaled[-1])
        print(f"z={z:g}, beta={beta:.9f}, n^3 error at n=32,64,128",
              " ".join(f"{v:.9g}" for v in rescaled))


if __name__ == "__main__":
    formal_checks()
    model_checks()
