"""Exact 31-visit Grams and disk integral via a Gaussian generating function."""

from collections import defaultdict
from fractions import Fraction as F
from math import factorial as fac
from math import isqrt
from typing import NamedTuple

from nine import det, gaps


class R(NamedTuple):
    a: int
    b: int = 0

    def __add__(self, y):
        if isinstance(y, int):
            return R(self.a + y, self.b)
        return R(self.a + y.a, self.b + y.b)

    def __mul__(self, y):
        if isinstance(y, int):
            return R(self.a * y, self.b * y)
        return R(self.a * y.a + 3 * self.b * y.b, self.b * y.a + self.a * y.b)

    __radd__ = __add__
    __rmul__ = __mul__

    def sign(self):
        # Certified enclosure of sqrt(3), with no sign assumption on its coefficient.
        m = 10**60
        s = isqrt(3 * m**2)
        a, b = self
        u, v = m * a + b * s, m * a + b * (s + 1)
        assert u * v > 0
        return 1 if u > 0 else -1


def gram(t):
    # Twice cosine and sine at period 12 by a quarter-period shift.
    s = R(0, 1)
    trig = [R(2), s, R(1), R(0), R(-1), -1 * s, R(-2), -1 * s, R(-1), R(0), R(1), s]
    cols = [[trig[(k * x - shift) % 12] for x in t] for k in (1, 3) for shift in (0, 3)]
    return [
        [
            len(t) * sum(a * b for a, b in zip(x, y)) + (-1) * sum(x) * sum(y)
            for y in cols
        ]
        for x in cols
    ]


def char(m, j):
    # Scale just G by z=(j/10^6)^2, multiply the first two rows by 10^12.
    return det(
        [
            [
                x * (1 if i >= 2 else j * j if k < 2 else 10**12)
                for k, x in enumerate(row)
            ]
            for i, row in enumerate(m)
        ]
    )


def verify_gram(t, c, d):
    m = gram(t)
    print("Gram in (a,b) coordinates for a+b sqrt(3)")
    for row in m:
        print([tuple(x) for x in row])
    minors = [det([row[:i] for row in m[:i]]) for i in range(1, 5)]
    assert all(x.sign() > 0 for x in minors)
    print("All leading minors positive")
    pts = (d, d + 1, c, c + 1)
    values = [char(m, j) for j in pts]
    signs = [v.sign() for v in values]
    assert signs == [1, -1, -1, 1]
    print("At cosine ppm", *pts, "signs", *signs)
    for other in ([x + 5 for x in t], [126 - x for x in t[::-1]]):
        assert [char(gram(other), j) for j in pts] == values


def polynomial(c, d):
    # det(I-2 Sigma Q), Sigma=diag(x,x,y,y), Q from the density exponent.
    out = {(0, 0): F(1)}
    for k in (c, d):
        p = 2 / (1 - k * k)
        new = defaultdict(F)
        for (i, j), w in out.items():
            new[i, j] += w
            new[i + 1, j] -= p * w
            new[i, j + 1] -= p * w
            new[i + 1, j + 1] += 2 * p * w
        out = new
    return out


def disk(c, d, t):
    if not 0 <= d <= c < 1 or not 0 <= 2 * t <= 1 - c:
        raise ValueError("Outside the polynomial regime")
    # E exp(q(sqrt(x)G,sqrt(y)H)) = D(x,y)^(-1/2), G,H independent N(0,I2).
    # Differentiate along the Euler vector field to obtain each homogeneous part.
    poly = polynomial(c, d)
    g = {(0, 0): F(1)}
    mass = F(1)
    for k in range(1, 13):
        for i in range(k + 1):
            j = k - i
            g[i, j] = -sum(
                (2 * k - a - b) * w * g[i - a, j - b]
                for (a, b), w in poly.items()
                if a + b > 0 and a <= i and b <= j
            ) / (2 * k)
            # Uniform disk / Gaussian radial moment ratio = 1 / (2^i (i+1)!).
            mass += (
                (-t / 2) ** k
                * fac(12)
                * g[i, j]
                / (fac(12 - k) * fac(i + 1) * fac(j + 1))
            )
    assert all(g[i, j] == g[j, i] for i, j in g)
    mass *= 182 * t * t
    root_sq = (1 - c * c) * (1 - d * d)
    scale = 2**112
    floor = isqrt(scale**2 * root_sq.numerator // root_sq.denominator)
    assert F(floor, scale) ** 2 <= root_sq < F(floor + 1, scale) ** 2
    return 1 - mass * scale / floor, 1 - mass * scale / (floor + 1)


def show(label, pair, low, high):
    a, b = pair
    assert low < a * 10**8 < b * 10**8 < high
    print(label, a * 10**12 // 1, -((-b) * 10**12 // 1), "in 1e-12 units")


def check():
    for t in (F(0), F(2, 25), F(1, 2)):
        a, b = disk(F(0), F(0), t)
        assert a <= 2 * (1 - t) ** 14 - (1 - 2 * t) ** 14 <= b
    try:
        disk(F(9, 10), F(1, 10), F(2, 25))
    except ValueError:
        pass
    else:
        raise AssertionError("A support violation was missed.")
    starts = (0, 12, 29, 41, 61, 80, 95, 109, 121)
    groups = [
        (0, 4, 5) if n == 3 else (0, 3, 5, 6) for n in (3, 3, 4, 4, 3, 4, 4, 3, 3)
    ]
    A = [s + x for s, g in zip(starts, groups) for x in g]
    B = [s + g[-1] - x for s, g in zip(starts, groups) for x in reversed(g)]
    assert len(set(A)) == len(set(B)) == len(A) == len(B) == 31
    assert A != B and A != [126 - x for x in reversed(B)]
    assert gaps(A) == gaps(B) and gaps(A) != gaps([0, 2, *B[2:]])
    ans = []
    for label, t, c, d, low, high in (
        ("A", A, 625939, 2937, 50593585, 50593596),
        ("B", B, 823448, 21677, 48252490, 48252506),
    ):
        verify_gram(t, c, d)

        u, v = (disk(F(c + j, 10**6), F(d + j, 10**6), F(2, 25)) for j in (1, 0))
        assert u[1] < v[0]
        ans.append((u[0], v[1]))
        show(label + " union", ans[-1], low, high)
    show(
        "Union A minus B",
        (ans[0][0] - ans[1][1], ans[0][1] - ans[1][0]),
        2341080,
        2341105,
    )
    print(
        "Gram, disk, support, orthogonal, translation, reflection and altered-date checks passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
