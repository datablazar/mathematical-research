"""Exact checks for three added records. Run with Python 3 and assertions on.

Use differences of all unordered pairs of rows and visit all 64 ordered
corner triples, including repetitions and inversions. No solver imports.
The proof in the article accounts for interior choices.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def scatter(points):
    p = q = f = 0
    for (x, y), (u, v) in combinations(points, 2):
        p += (x - u) ** 2
        q += (y - v) ** 2
        f += (x - u) * (y - v)
    assert p > 0 and q > 0
    return p, q, f


def check(fixed, xlim, ylim, optimum, best_two, expected, max_f):
    corners = tuple(product(xlim, ylim))
    scores, moments = {}, {}
    for added in product(corners, repeat=3):
        p, q, f = moments[added] = scatter(fixed + added)
        scores[added] = Fraction(f * abs(f), p * q)
    assert len(scores) == 64
    assert max(v[2] for v in moments.values()) == max_f < 0
    assert max(scores.values()) == optimum
    winners = {k for k, v in scores.items() if v == optimum}
    assert winners == set(permutations(expected))
    assert max(v for k, v in scores.items() if len(set(k)) <= 2) == best_two
    assert (best_two < optimum) == (len(set(expected)) == 3)
    print(f"{len(fixed) + 3} rows, largest F {max_f}, best signed square "
          f"{optimum}, best with at most two corners {best_two}")
    print(f"  {len(winners)} ordered winners, all permutations of {expected}")
    return moments


def check_table(moments):
    table = [[None] * 4 for _ in range(4)]
    for added, (p, q, f) in moments.items():
        # Count upper endpoints only after computing the moments directly.
        x, y = zip(*added)
        if tuple(sorted(x)) != x or tuple(sorted(y)) != y:
            continue
        a, b = sum(x), sum(y)
        assert table[a][b] is None
        assert f == -110 - 10 * a + 8 * b - a * b + 5 * min(a, b)
        assert p == 106 + 21 * a - a * a and q == 160 - 15 * b - b * b
        table[a][b] = 14 * f * f - 9 * p * q
    assert table == [
        [16760, 8280, 3500, 2420],
        [20160, 0, -70, 3500],
        [29240, 11630, 0, 8280],
        [44000, 29240, 20160, 16760],
    ]
    assert moments[((0, 0), (0, 1), (1, 1))] == (126, 126, -101)
    print("14 F^2 - 9 P Q in increasing order of the two counts")
    for row in table:
        print(" ", *row)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    unit = (0, 1)
    triple = ((0, 0), (0, 1), (1, 1))
    sample = check(((-5, 4), (-3, 6)), unit, unit,
                   -Fraction(101, 126) ** 2, -Fraction(9, 14), triple, -86)
    check_table(sample)
    print("Control after changing the last observed y from 6 to 5")
    check(((-5, 4), (-3, 5)), unit, unit, -Fraction(500, 693),
          -Fraction(500, 693), ((0, 0), (0, 0), (1, 1)), -79)
    print("Other examples")
    check(((-4, -1), (-3, 4), (-1, 0)), (0, 2), (-3, -2),
          -Fraction(16, 47), -Fraction(15, 44), ((0, -3), (0, -2), (2, -2)), -72)
    check(((-2, 2), (-2, 2), (-2, 3), (-1, 3), (-1, 3)), unit, unit,
          -Fraction(47, 71) ** 2, -Fraction(4, 9), triple, -32)


if __name__ == "__main__":
    main()
