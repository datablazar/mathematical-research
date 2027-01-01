"""Compare the comparison-only corner scan with all q at every fixed p.

Run python3 -B papers/review/round10/correlation/sweep_audit.py.
This does not import the production solver or use floor division.
"""

from collections import Counter
from fractions import Fraction as Q
from random import Random


def sign(x):
    return (x > 0) - (x < 0)


def sweep(data, k, X, Y, stats):
    L, U = X
    b, h = Y
    m = len(data) + k
    sx = sum(x for x, y in data)
    sy = sum(y for x, y in data)
    syy = sum(y * y for x, y in data)
    sxy = sum(x * y for x, y in data)
    delta = h - b
    v0 = m * (syy + k * b * b) - (sy + k * b) ** 2
    v1 = m * (h * h - b * b) - 2 * (sy + k * b) * delta
    v2 = -delta * delta
    moves = 0
    for first in (True, False):

        def root(p, first=first):
            added_sum = (k - p) * L + p * U
            base = m * (sxy + b * added_sum) - (sx + added_sum) * (sy + k * b)
            a = base if first else base + m * delta * (U - L) * p
            c = delta * (m * (U if first else L) - sx - added_sum)
            return a * v1 - 2 * c * v0, c * v1 - 2 * a * v2

        u0, d0 = root(0)
        u1, d1 = root(1)
        increasing = u1 * d0 >= u0 * d1
        prev = 0
        runs = 0
        j = 0
        for p in range(k + 1):
            lo, hi = (0, p) if first else (p, k)
            selected = {lo, hi}
            u, d = root(p)
            if d == 0:
                stats["zero slopes"] += 1
                stats["flat derivatives"] += int(u == 0)
            else:
                if sign(d) != prev:
                    runs += 1
                    prev = sign(d)
                    j = 0 if increasing else k
                u, d = u * sign(d), abs(d)
                if increasing:
                    while j < k and (j + 1) * d <= u:
                        j += 1
                        moves += 1
                else:
                    while j > 0 and j * d > u:
                        j -= 1
                        moves += 1
                if lo * d < u < hi * d:
                    assert j * d <= u < (j + 1) * d
                    selected.update((j, j + 1))
                    stats["roots strictly in piece"] += 1
                    stats["integral roots strictly in piece"] += int(j * d == u)
            stats["rows of counts"] += 1
            stats["selected count pairs"] += len(selected)
            stats["exhaustive count pairs"] += hi - lo + 1
            # Direct raw moments from the four sorted corner blocks. The first
            # variance is fixed in each row, so drop it from the signed square.
            values = []
            for q in range(lo, hi + 1):
                a = min(p, q)
                d = k - max(p, q)
                s = (p - a) * U * b + (q - a) * L * h + a * U * h + d * L * b
                xsum = sx + p * U + (k - p) * L
                ysum = sy + q * h + (k - q) * b
                cross = m * (sxy + s) - xsum * ysum
                variance = m * (syy + q * h * h + (k - q) * b * b) - ysum**2
                values.append(Q(cross * abs(cross), variance))
            assert max(values) == max(values[q - lo] for q in selected)
        assert runs <= 2
        stats["denominator sign switches"] += int(runs == 2)
    assert moves <= 4 * k
    stats["pointer advances"] += moves
    stats["total 4k bound"] += 4 * k
    stats["instances"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    stats = Counter()
    rng = Random(1593)
    for _ in range(384):
        while True:
            data = [
                (rng.randint(-4, 4), rng.randint(-4, 4))
                for _ in range(rng.randrange(2, 7))
            ]
            if all(len(set(row)) > 1 for row in zip(*data)):
                break
        X, Y = [sorted([rng.randint(-3, 3), rng.randint(-3, 3)]) for _ in range(2)]
        sweep(data, rng.randint(1, 64), X, Y, stats)
    sweep([(-2, 2)] * 2 + [(-2, 3)] + [(-1, 3)] * 2, 3, (0, 1), (0, 1), stats)
    sweep([(-1, 1), (1, -1)], 201, (0, 0), (-2, 3), stats)
    sweep([(0, 0), (1, 1)], 512, (-2, 1), (-1, 3), stats)
    assert (
        stats["denominator sign switches"] and stats["integral roots strictly in piece"]
    )
    print("Every row matched the exhaustive maximum.")
    for key, count in sorted(stats.items()):
        print(key, count)


if __name__ == "__main__":
    main()
