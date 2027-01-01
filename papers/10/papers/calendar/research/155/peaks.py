"""Exact brackets for principal cosines of two sinusoid pairs. Python 3.10+."""

from itertools import combinations, pairwise, product


LEFT = (
    0,
    4,
    5,
    12,
    16,
    17,
    29,
    32,
    34,
    35,
    41,
    44,
    46,
    47,
    61,
    65,
    66,
    80,
    83,
    85,
    86,
    95,
    98,
    100,
    101,
    109,
    113,
    114,
    121,
    125,
    126,
)
RIGHT = (
    0,
    1,
    5,
    12,
    13,
    17,
    29,
    30,
    32,
    35,
    41,
    42,
    44,
    47,
    61,
    62,
    66,
    80,
    81,
    83,
    86,
    95,
    96,
    98,
    101,
    109,
    110,
    114,
    121,
    122,
    126,
)


# Represent a+b sqrt(3) as integer pair. For independent construction,
# rotate double-angle coordinates by pi/6 repeatedly.
def add(*pairs):
    return sum(x for x, y in pairs), sum(y for x, y in pairs)


def scale(k, pair):
    x, y = pair
    return k * x, k * y


def multiply(u, v):
    a, b = u
    c, d = v
    return a * c + 3 * b * d, a * d + b * c


def sign(pair):
    a, b = pair
    if a * b >= 0:
        return int(a + b > 0) - int(a + b < 0)
    return (1 if a > 0 else -1) * (1 if a * a > 3 * b * b else -1)


def half(pair):
    x, y = pair
    assert x % 2 == y % 2 == 0
    return x // 2, y // 2


def gram(t):
    c, s = (2, 0), (0, 0)
    coords = []
    for _ in range(12):
        coords.append((c, s))
        c, s = (
            half(add(multiply((0, 1), c), scale(-1, s))),
            half(add(multiply((0, 1), s), c)),
        )
    assert (c, s) == coords[0]
    points = [(*coords[j % 12], *coords[(3 * j) % 12]) for j in t]
    # Pairwise-difference identity gives 4n times the centred Gram matrix.
    diff = [
        [add(p, scale(-1, q)) for p, q in zip(row1, row2)]
        for row1, row2 in combinations(points, 2)
    ]
    return [
        [add(*(multiply(row[i], row[j]) for row in diff)) for j in range(4)]
        for i in range(4)
    ]


def determinant(m):
    if not m:
        return (1, 0)
    return add(
        *(
            scale(
                (-1) ** j, multiply(x, determinant([r[:j] + r[j + 1 :] for r in m[1:]]))
            )
            for j, x in enumerate(m[0])
        )
    )


def brackets(t, low, high, verbose=False):
    g = gram(t)
    assert all(sign(determinant([row[:i] for row in g[:i]])) == 1 for i in range(1, 5))

    def value(a):
        # det [[a G, C],[C^T, a H]] after clearing 10^6 in all entries.
        return determinant(
            [
                [scale(a if i // 2 == j // 2 else 10**6, x) for j, x in enumerate(row)]
                for i, row in enumerate(g)
            ]
        )

    assert 0 < low < low + 1 < high < high + 1 < 10**6
    vals = [value(a) for a in (low, low + 1, high, high + 1)]
    assert list(map(sign, vals)) == [1, -1, -1, 1]
    if verbose:
        print("Gram", g)
        print("numerators", vals)
    # Exactly two positive roots are possible, by the determinant identity.
    return vals


def distance_checks(t):
    return (
        sorted(b - a for a, b in pairwise(t)),
        sorted(b - a for a, b in combinations(t, 2)),
    )


def arcs():
    # Integrate on a circle of circumference 32. Integer endpoints allow
    # exact counting by testing each unit cell midpoint.
    def length(a, b, d):
        return max(0, min(2 * a, 2 * b, a + b - d))

    for a, b in product(range(17), repeat=2):
        previous = 32
        for d in range(17):
            value = length(a, b, d) + length(a, b, 32 - d)
            counted = sum(
                abs((j + 32) % 64 - 32) < 2 * a
                and abs((j - 2 * d + 32) % 64 - 32) < 2 * b
                for j in range(1, 64, 2)
            )
            assert counted == value <= previous
            previous = value


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions.")
    for t in LEFT, RIGHT:
        assert len(set(t)) == len(t) == 31 and sorted(t) == list(t)
        assert t[0] == 0 and t[-1] == 126
    assert LEFT != RIGHT and LEFT != tuple(126 - x for x in RIGHT[::-1])
    assert distance_checks(LEFT) == distance_checks(RIGHT)
    assert distance_checks(LEFT) != distance_checks((0, 2, *RIGHT[2:]))
    for t, lo, hi in [(LEFT, 2937, 625939), (RIGHT, 21677, 823448)]:
        vals = brackets(t, lo, hi, True)
        # Global reflection rotates/reflects each column pair orthogonally.
        assert brackets(tuple(126 - x for x in t[::-1]), lo, hi) == vals
    arcs()
    print("Exact cosine brackets, reflections, altered calendar and 4913 arcs passed.")
