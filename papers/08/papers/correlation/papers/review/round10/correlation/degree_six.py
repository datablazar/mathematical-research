"""Check the heterogeneous example by regression and exact rational intervals.

Run with python3 -B papers/review/round10/correlation/degree_six.py.
The compact proof in README.md explains the degree checks by interpolation.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


@dataclass(frozen=True)
class Range:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        b = as_range(other)
        return Range(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Range(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        b = as_range(other)
        vals = [x * y for x, y in product([self.lo, self.hi], [b.lo, b.hi])]
        return Range(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = as_range(other)
        assert b.lo > 0
        return self * Range(Q(1, b.hi), Q(1, b.lo))

    def inside(self, b):
        return b.lo < self.lo <= self.hi < b.hi


def as_range(x):
    return x if isinstance(x, Range) else Range(Q(x), Q(x))


def scatter(x, y):
    return len(x) * sum(a * b for a, b in zip(x, y, strict=True)) - sum(x) * sum(y)


def poly(z):
    return ((84 * z - 108) * z + 32) * z - 1


def forms(u, v):
    x = (0, 0, 1, u, v, 0, 1)
    y = (0, 1, 1, -1, 0)
    P = scatter(x, x)
    U, V, W = scatter(x[:5], x[:5]), scatter(y, y), scatter(x[:5], y)
    N = 12 + 8 * u * u + v * v - 12 * u - 4 * v + 4 * u * v
    assert P == 10 + 6 * u * u + 6 * v * v - 4 * u - 4 * v - 2 * u * v
    assert V == 14 and W == 4 - 6 * u - v
    assert 5 * N == 10 * P - (14 * U - W * W)
    return P, N


def adj(z):
    return (
        4 * (35 * z * z - 29 * z + 1),
        2 * (28 * z * z - 36 * z + 1),
        4 * (z - 1) * (14 * z - 1),
    )


def polynomial_checks():
    # The identities in z have degree <=3. Those in each of u,v have degree <=2.
    for z in range(4):
        m = (
            (20 * z - 12, 6 - 4 * z, 2 - 4 * z),
            (6 - 4 * z, 12 * z - 8, -2 * z - 2),
            (2 - 4 * z, -2 * z - 2, 12 * z - 1),
        )
        for u, v in product(range(3), repeat=2):
            P, N = forms(u, v)
            w = (1, u, v)
            assert (
                sum(w[i] * m[i][j] * w[j] for i, j in product(range(3), repeat=2))
                == 2 * z * P - N
            )
        a, b, c = adj(z)
        assert a == m[1][1] * m[2][2] - m[1][2] * m[2][1]
        assert b == m[1][2] * m[2][0] - m[1][0] * m[2][2]
        assert c == m[1][0] * m[2][1] - m[1][1] * m[2][0]
        assert tuple(r * a + s * b + t * c for r, s, t in m) == (28 * poly(z), 0, 0)
        w = 4 * a - 6 * b - c
        assert w == 28 * z * (6 * z + 1)
        assert w - 14 * (a + b + c) == 140 * (1 - z) * (24 * z - 1)
        assert w + 14 * (4 * a - b - c) == 140 * (46 * z * z - 33 * z + 1)
    assert 84 % 11 and all(poly(z) % 11 for z in range(11))
    assert 84 % 3 == 0 and 84 % 9 != 0
    print(
        "Exact polynomial identities, irreducibility modulo 11 and odd 3-adic valuation of the norm verified."
    )


def coordinate_checks():
    z = Range(Q(85777924, 10**8), Q(85777925, 10**8))
    assert poly(z.lo) < 0 < poly(z.hi)
    assert 504 * z.lo - 216 > 0 and 252 * z.lo * z.lo - 216 * z.lo + 32 > 0
    a, b, c = adj(z)
    assert a.lo > 0 and (12 * z - 8).lo > 0
    u, v = b / a, c / a
    assert (4 - 6 * u - v).lo > 0
    s, t = (
        (1 - z) * (24 * z - 1) / (z * (6 * z + 1)),
        (46 * z * z - 33 * z + 1) / (z * (6 * z + 1)),
    )
    print(
        f"Largest root lies in ({z.lo}, {z.hi}). The lower block is positive definite."
    )
    small = []
    for name, q, h in zip("uvst", (u, v, s, t), (-2472, -835, 528, 1240), strict=True):
        window = Range(Q(h, 1000), Q(h + 1, 1000))
        assert q.inside(window) and window.inside(Range(-3, 3))
        small.append(window)
        print(f"{name} lies in ({window.lo}, {window.hi}).")
    return small


def thick_box_check(small):
    # The actual optimizer lies on the same four edges of these disjoint squares.
    u, v, s, t = small
    eps = Range(Q(0), Q(1, 1000))
    x = (0, 0, 1, u, v, -eps, 1 - eps)
    y = (0, 1, 1, -1 + eps, eps, s, t)
    P, Qy, F = scatter(x, x), scatter(y, y), scatter(x, y)
    assert P.lo > 0 and Qy.lo > 0 and F.lo > 0
    for i in (3, 4):
        derivative = (7 * x[i] - sum(x)) * Qy - (7 * y[i] - sum(y)) * F
        assert derivative.hi < 0
        print(f"Derivative numerator for y in row {i + 1} at most {derivative.hi}.")
    for i in (5, 6):
        derivative = (7 * y[i] - sum(y)) * P - (7 * x[i] - sum(x)) * F
        assert derivative.lo > 0
        print(f"Derivative numerator for x in row {i + 1} at least {derivative.lo}.")
    # Negative control. A nearby feasible rational point rules out a lower bound
    # on the proposed maximum squared that is mistakenly used as a ceiling.
    X = (0, 0, 1, Q(-24717, 10000), Q(-8342, 10000), 0, 1)
    Y = (0, 1, 1, -1, 0, Q(5283, 10000), Q(12403, 10000))
    assert all(
        as_range(q).inside(r)
        for q, r in zip((X[3], X[4], Y[5], Y[6]), small, strict=True)
    )
    square = scatter(X, Y) ** 2 / (scatter(X, X) * scatter(Y, Y))
    assert scatter(X, Y) > 0 and square > Q(85777924, 10**8)
    print(f"Smaller ceiling rejected by rational squared correlation {square}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    polynomial_checks()
    thick_box_check(coordinate_checks())
