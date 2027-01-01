"""Independent nine-visit witness. Exact integer and rational calculations only."""

from fractions import Fraction as F
from itertools import combinations, pairwise, permutations
from math import prod


def det(m):
    n = len(m)
    return sum(
        (-1) ** sum(a > b for a, b in combinations(p, 2))
        * prod(m[i][j] for i, j in enumerate(p))
        for p in permutations(range(n))
    )


def gaps(t):
    return tuple(
        sorted(b - a for a, b in pairs) for pairs in (pairwise(t), combinations(t, 2))
    )


def gram(t):
    # cos, sin at 1/4; 2 cos, (2/sqrt(3)) sin at 1/3.
    columns = [
        [row[k % len(row)] for k in t]
        for row in ((1, 0, -1, 0), (0, 1, 0, -1), (2, -1, -1), (0, 1, -1))
    ]
    return [
        [len(t) * sum(a * b for a, b in zip(x, y)) - sum(x) * sum(y) for y in columns]
        for x in columns
    ]


def polynomial(m):
    # Scale the G block alone by z and leave H unchanged.
    def p(z):
        return det(
            [
                [x * (z if max(i, j) < 2 else 1) for j, x in enumerate(r)]
                for i, r in enumerate(m)
            ]
        )

    a = (p(1) + p(-1) - 2 * p(0)) // 2
    return a, p(1) - a - p(0), p(0)


def check():
    a, b = ([i + j for j in (0, v, 9) for i in (0, 1, 3)] for v in (4, 5))
    assert a != b and [12 - x for x in reversed(a)] != b
    assert gaps(a) == gaps(b)
    assert gaps(a) != gaps([0, 2, *a[2:]])
    for t, scale, expected, signs in [
        (a, 186624, (39, -13, 1), (1, -1, 1, 1, 1)),
        (b, 11664, (780, -292, 25), (1, 1, -1, -1, 1)),
    ]:
        m = gram(t)
        minors = [det([r[:k] for r in m[:k]]) for k in range(1, 5)]
        assert min(minors) > 0
        p = polynomial(m)
        assert p == tuple(scale * v for v in expected)
        # Translating or reflecting rotates the bases, preserving this determinant.
        for s in ([k + 7 for k in t], [12 - k for k in reversed(t)]):
            assert polynomial(gram(s)) == p
        u, v, w = expected
        endpoints = [0, F(1, 8), F(2, 9), F(12, 25) ** 2, F(1, 4)]
        vals = [u * x * x + v * x + w for x in endpoints]
        assert all(s * x > 0 for s, x in zip(signs, vals))
        print("Dates", t)
        print("9 times the centred Gram", m)
        print("Leading minors", minors)
        print("Polynomial scale", scale, "coefficients", expected)
        print("Values at", *endpoints, "are", *vals)
    print("Exact checks, translation, reflection and altered-calendar controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
