"""Independent integer interval calculation at t=21/50. Python 3.10+, no packages."""

from fractions import Fraction as F
from itertools import pairwise
from math import isqrt

# Scales for trig bounds, principal cosines, q mesh, F(q), determinant root.
S, C, K, V, D = 2**44, 10**6, 2**17, 2**110, 2**96


def neg(x):
    return -x[1], -x[0]


def scale(positive_lo, positive_hi, x):
    a, b = x
    return a * (positive_hi if a < 0 else positive_lo), b * (
        positive_hi if b > 0 else positive_lo
    )


def directions(n):
    # Grid cosines at j*2pi/n in units of S. Bisect angles on [0,pi].
    assert n >= 4 and n & (n - 1) == 0
    cosines = [(S, S), (0, 0), (-S, -S)]
    while len(cosines) < n // 2 + 1:
        first = [
            (isqrt((S + a) * S // 2), isqrt((S + b) * S // 2) + 1) for a, b in cosines
        ]
        first[0], first[-1] = (S, S), (0, 0)
        cosines = first + [neg(p) for p in first[-2::-1]]
    cosines += cosines[-2:0:-1]
    assert len(cosines) == n and max(b - a for a, b in cosines) < 100
    # Each cell stays in one quadrant, so endpoints suffice on both axes.
    cells = [
        (min(a, c), max(b, d))
        for (a, b), (c, d) in zip(cosines, cosines[1:] + cosines[:1])
    ]
    return [(cells[i], cells[i - n // 4]) for i in range(n)]


def primitive_table():
    # Floor of V F(j/K) for K <= j < ceil(K/t), zero beyond.
    cutoff = (50 * K + 20) // 21
    numerator = V * K**2
    denominator = (50 * K) ** 14
    f = [
        (50 * K - 21 * j) ** 13
        * (50 * K + 273 * j)
        * numerator
        // (j * j * denominator)
        for j in range(K, cutoff)
    ]
    assert all(a >= b for a, b in pairwise(f))
    return f, cutoff


def integral(c, d, n, table):
    # c,d are lower ppm endpoints, upper endpoints one unit higher except at 0.
    assert n % 16 == 0 and 0 <= d <= c < C - 1 and 25**2 * 21 > 16**2 * 50
    e, g = c + int(c > 0), d + int(d > 0)
    # Each difference h*v_i - c_i*u_i lies on the common scale n*S*C.
    # Cancel C^2 against the denominator 1-c_i^2.
    z = (n * S) ** 2
    ad, bd = z * (C * C - c * c), z * (C * C - d * d)
    au, bu = z * (C * C - e * e), z * (C * C - g * g)
    dl = isqrt(D**2 * (C * C - e * e) * (C * C - g * g) // C**4)
    dh = isqrt(D**2 * (C * C - c * c) * (C * C - d * d) // C**4) + 1
    dirs = directions(n)
    first = [
        (*scale(n * c, n * e, x), *scale(n * d, n * g, y)) for x, y in dirs[: n // 4]
    ]
    f, cutoff = table
    lo = hi = 0
    for j in range(n, 25 * n // 16):
        h2 = K * j * j // (n * n)
        if h2 >= cutoff:
            break
        second = [
            (*scale(j * C, (j + 1) * C, x), *scale(j * C, (j + 1) * C, y))
            for x, y in dirs
        ]
        for a, b, h, k in first:
            for x, y, p, r in second:
                l1, r1, l2, r2 = x - b, y - a, p - k, r - h
                m1 = l1 if l1 > 0 else (-r1 if r1 < 0 else 0)
                m2 = l2 if l2 > 0 else (-r2 if r2 < 0 else 0)
                # Quantise q down per coordinate for an upper bound on decreasing F.
                ql = K + K * m1 * m1 // ad + K * m2 * m2 // bd
                ql = max(ql, h2)
                if ql >= cutoff:
                    continue
                hi += (j + 1) * (1 + f[ql - K])
                m1, m2 = max(-l1, r1), max(-l2, r2)
                qh = K - (-K * m1 * m1 // au) - (-K * m2 * m2 // bu)
                if qh < cutoff:
                    lo += j * f[qh - K]
    # h gives a fourth factor n in the denominator, since we used its integer numerator.
    return F(lo * 16 * D, V * n**4 * dh), F(hi * 16 * D, V * n**4 * dl)


def summary(label, pair):
    lower, upper = pair
    assert 0 <= lower < upper
    print(
        label,
        lower * 10**12 // 1,
        -((-upper) * 10**12 // 1),
        "in 1e-12 units",
        flush=True,
    )


def check():
    table = primitive_table()
    zero = integral(0, 0, 256, table)
    assert 0 < zero[0] <= F(8, 50) ** 14 <= zero[1] < F(16, 10**12)
    summary("Orthogonal control intersection", zero)
    both = 2 * F(29, 50) ** 14
    gaps = []
    for label, c, d, l, r, ul, ur in (
        ("A", 625939, 2937, 27, 43, 970, 973),
        ("B", 823448, 21677, 177, 264, 948, 958),
    ):
        lower, upper = integral(c, d, 256, table)
        summary(label + " intersection", (lower, upper))
        assert l < lower * 10**7 and upper * 10**7 < r
        union = both - upper, both - lower
        summary(label + " union", union)
        assert ul < union[0] * 10**6 and union[1] * 10**6 < ur
        gaps.append(union)
    diff = gaps[0][0] - gaps[1][1], gaps[0][1] - gaps[1][0]
    summary("Union A minus B", diff)
    assert 13 < diff[0] * 10**6 and diff[1] * 10**6 < 24
    print("Integer tail enclosures and orthogonal control passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
