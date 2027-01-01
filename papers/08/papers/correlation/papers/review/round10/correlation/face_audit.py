"""Independent exact face search for the common-rectangle solver, k <= 3.

From the project root run python3 -B papers/review/round10/correlation/face_audit.py.
Only the device under test is imported from the project. The checks deliberately
use none of its moment, ordering, field, matrix or comparison routines.
"""

import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "research/146"))
from rectangle import bounds


def sign(v):
    return (v > 0) - (v < 0)


def rad_sign(a, b, d):
    """Sign of a + b sqrt(d), including d=0 and square d."""
    if b < 0:
        return -rad_sign(-a, -b, d)
    if a >= 0:
        return int(a > 0 or (b > 0 and d > 0))
    return sign(b * b * d - a * a)


def parts(v):
    return (v, 0, 0) if isinstance(v, (int, Q)) else (v.a, v.b, v.d)


def compare(N, D, point, benchmark):
    """Return sign of N(x)/D(x) minus benchmark. D(x)>0. No field division."""
    d = point[2]  # x=(a+b sqrt(d))/q
    c, f, g = benchmark  # signed square c+f sqrt(g)
    A, B = evaluate(N, point)
    H, K = evaluate(D, point)
    assert rad_sign(H, K, d) > 0
    J, L = A - c * H, B - c * K
    sj, sf = rad_sign(J, L, d), sign(f) if g else 0
    if sj != sf:
        return sign(sj - sf)
    if sj == 0:
        return 0
    t = f * f * g
    return sj * rad_sign(
        J * J + L * L * d - t * (H * H + K * K * d), 2 * (J * L - t * H * K), d
    )


def evaluate(poly, point):
    """Return the two coefficients of q^2 poly(x) in the radical basis."""
    c, l, s = poly
    a, b, d, q = point
    return c * q * q + l * a * q + s * (a * a + b * b * d), l * b * q + 2 * s * a * b


def real_roots(c, l, s):
    if not s:
        if l:
            yield -c * sign(l), 0, 0, abs(l)
        return
    d = l * l - 4 * c * s
    if d >= 0:
        yield -l * sign(s), 1, d, 2 * abs(s)
        if d:
            yield -l * sign(s), -1, d, 2 * abs(s)


def witness_check(old, k, box, out):
    """Check completion in original coordinates by pair differences."""
    c, f, d = parts(out.signed_square)

    def parse(v):
        r, s, g = parts(v)
        assert not s or d == g
        return r, s

    def add(u, v):
        return u[0] + v[0], u[1] + v[1]

    def sub(u, v):
        return u[0] - v[0], u[1] - v[1]

    def mul(u, v):
        return u[0] * v[0] + d * u[1] * v[1], u[0] * v[1] + u[1] * v[0]

    def sg(u):
        return rad_sign(*u, d)

    rows = [(parse(x), parse(y)) for x, y in old]
    for m, x, y in out.witness:
        assert type(m) is int and m > 0
        pair = parse(x), parse(y)
        for v, (lo, hi) in zip(pair, box):
            assert sg(sub(v, (lo, 0))) >= 0 and sg(sub((hi, 0), v)) >= 0
        rows.extend([pair] * m)
    assert len(rows) == len(old) + k
    P = F = R = (0, 0)
    for (x, y), (u, v) in combinations(rows, 2):
        dx, dy = sub(x, u), sub(y, v)
        P, F, R = add(P, mul(dx, dx)), add(F, mul(dx, dy)), add(R, mul(dy, dy))
    assert sg(P) > 0 and sg(R) > 0
    assert sg(F) == sg((c, f))
    assert sub(mul(mul(F, F), (sg(F), 0)), mul((c, f), mul(P, R))) == (0, 0)


def score(rows):
    P = F = R = 0
    for (x, y), (u, v) in combinations(rows, 2):
        P += (x - u) ** 2
        F += (x - u) * (y - v)
        R += (y - v) ** 2
    return Q(F * abs(F), P * R)


def analyse_face(rows, X, Y, stats):
    """Project x onto the space given by the free y coordinates plus intercept.

    After swapping axes if necessary, at most one x entry u is free. For fixed
    u, regress x on y with intercept using only the m rows with prescribed y.
    Saturate the remaining rows by separate indicators. Positive stationarity
    requires positive slope W/V and zero residuals on those remaining rows.
    """
    n = len(rows)
    if sum(x is None for x, y in rows) > 1:
        rows = [(y, x) for x, y in rows]
        X, Y = Y, X
    known = [(x, y) for x, y in rows if y is not None]
    holes = [x for x, y in rows if y is None]
    m = len(known)
    i = sum(x is None for x, y in rows)
    assert i <= 1 and None not in holes
    if not i:
        X = (0, 0)
    xx = sum((x or 0) ** 2 for x, y in rows)
    xa = sum((x or 0) for x, y in rows)
    xb = sum((x or 0) for x, y in known)
    yb = sum(y for x, y in known)
    V = m * sum(y * y for x, y in known) - yb * yb
    assert V > 0
    W = m * sum((x or 0) * y for x, y in known) - xb * yb
    w = sum(m * y - yb for x, y in known if x is None)
    if max(W + w * t for t in X) <= 0:
        return
    P = n * xx - xa * xa, -2 * xa * i, (n - 1) * i
    U = m * sum((x or 0) ** 2 for x, y in known) - xb * xb, -2 * xb * i, (m - 1) * i
    D = tuple(m * V * p for p in P)
    N = tuple(r - n * (V * s - t) for r, s, t in zip(D, U, (W * W, 2 * W * w, w * w)))
    # All constraints below are constant + coefficient*u >= 0.
    in_box = [(-X[0], 1), (X[1], -1)]
    for x in holes:
        for s, y in zip((1, -1), Y):
            in_box.append(
                (
                    s * (V * (m * x - xb) + (yb - m * y) * W),
                    s * (-V * i + (yb - m * y) * w),
                )
            )
    derivative = (
        N[1] * D[0] - N[0] * D[1],
        2 * (N[2] * D[0] - N[0] * D[2]),
        N[2] * D[1] - N[1] * D[2],
    )
    if any(derivative):
        points = real_roots(*derivative)
    else:
        if i:
            stats["flat envelopes"] += 1
        points = ((-c * sign(l), 0, 0, abs(l)) for c, l in in_box if l)
    for point in points:
        a, b, d, q = point
        if rad_sign(q * W + w * a, w * b, d) <= 0:
            continue
        if any(rad_sign(q * c + l * a, l * b, d) < 0 for c, l in in_box):
            continue
        stats["feasible projections"] += 1
        yield N, D, point


def face_check(rows, k, X, Y, benchmark, stats):
    """Exhaust unordered side/corner patterns, with no monotone ordering."""
    assert k in (1, 2, 3)
    den = lcm(*(Q(z).denominator for p in [*rows, X, Y] for z in p))
    rows = tuple((int(x * den), int(y * den)) for x, y in rows)
    X, Y = [tuple(sorted({int(z * den) for z in pair})) for pair in (X, Y)]
    X, Y = (X[0], X[-1]), (Y[0], Y[-1])
    corners = sorted(set(product(X, Y)))
    candidates = [
        score(rows + extra) for extra in combinations_with_replacement(corners, k)
    ]
    stats["corner multisets"] += len(candidates)
    c, f, g = benchmark
    best = max(candidates)
    cmp = rad_sign(c - best, f, g)
    assert cmp >= 0
    if best <= 0:
        assert cmp == 0
        stats["nonpositive maxima"] += 1
        return
    matched = cmp == 0
    sides = []
    if X[0] < X[1]:
        sides.extend((None, y) for y in sorted(set(Y)))
    if Y[0] < Y[1]:
        sides.extend((x, None) for x in sorted(set(X)))
    for extra in combinations_with_replacement(corners + sides, k):
        if not any(None in r for r in extra):
            continue
        stats["noncorner faces"] += 1
        for N, D, point in analyse_face(rows + extra, X, Y, stats):
            cmp = compare(N, D, point, benchmark)
            assert cmp <= 0, (rows, k, X, Y, extra, N, D, point, benchmark)
            matched |= cmp == 0
    assert matched, (rows, k, X, Y, benchmark)


def check(rows, k, X, Y, stats):
    lo, hi = bounds(rows, k, X, Y)
    for out, s in [(lo, -1), (hi, 1)]:
        stats["endpoints"] += 1
        stats["branch " + out.branch] += 1
        witness_check(rows, k, (X, Y), out)
        c, f, d = parts(out.signed_square)
        stats["irrational signed square"] += int(bool(f))
        stats["exact zero"] += int(not rad_sign(c, f, d))
        stats["degenerate box"] += int(X[0] == X[1] or Y[0] == Y[1])
        stats["unit magnitude"] += int(not f and abs(c) == 1)
        test = [(x, s * y) for x, y in rows]
        face_check(
            test, k, X, tuple(sorted(s * y for y in Y)), (s * c, s * f, d), stats
        )
    return lo, hi


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    stats = Counter()
    quartic = [(-1, -1), (0, -1), (1, 1)], 2, (-1, 2), (-2, 1)
    negative = [(-2, 2)] * 2 + [(-2, 3)] + [(-1, 3)] * 2, 3, (0, 1), (0, 1)
    one = (
        [(-1, -1), (1, 1)] * 2 + [(-1, 1), (1, -1)],
        1,
        (Q(-1, 2), Q(1, 2)),
        (Q(-1, 2), Q(1, 2)),
    )
    _, hi = check(*quartic, stats)
    c, f, d = parts(hi.signed_square)
    assert c == Q(5, 11) and f > 0 and f * f * d == Q(89, 484)
    assert check(*negative, stats)[1].signed_square == -(Q(47, 71) ** 2)
    assert check(*one, stats)[1].signed_square == Q(31, 87) ** 2
    flat = [(1, 3), (-1, 1), (0, 2), (0, -6)], 2, (0, 1), (-5, 0)
    assert check(*flat, stats)[1].signed_square == Q(1, 25)
    assert stats["flat envelopes"] > 0
    for u in (Q(0), Q(1, 7), Q(1)):
        assert score(flat[0] + [(0, -5 * u), (u, 0)]) == Q(1, 25)
    # The same faces with perturbed regression slope separate unequal eigenvalues.
    # Very small rational perturbations exercise close comparisons and sign checks.
    for disp in (-1, 1):
        for shift in (1, 10**30):
            xy = list(flat[0])
            xy[1] = (-1, 1 + Q(disp, shift))
            check(xy, *flat[1:], stats)
        check(
            [(x, disp * y) for x, y in quartic[0]],
            2,
            (-1, 2),
            tuple(sorted((-2 * disp, disp))),
            stats,
        )
    for k in (1, 2, 3):
        for rows, X, Y in [
            ([(-1, -1), (1, 1)], (0, 2), (1, 4)),
            ([(-1, -1), (1, 1)], (0, 0), (-1, 1)),
            ([(-1, -1), (1, 1)], (0, 0), (0, 0)),
            ([(-1, 0), (1, 0), (0, -1), (0, 1)], (0, 0), (-2, 2)),
            ([(-1, 0), (1, 0), (0, -1), (0, 1)], (0, 2), (-2, 0)),
            ([(-1, 0), (1, 0), (0, -1), (0, 1)], (-1, 1), (-1, 1)),
        ]:
            check(rows, k, X, Y, stats)
    rng = Random(159)
    for k in (1, 2, 3):
        for j in range(320):

            def value(j=j):
                return Q(rng.randrange(-4, 5), rng.randrange(1, 5) if j % 4 == 0 else 1)

            while True:
                rows = [(value(), value()) for _ in range(rng.randint(2, 7))]
                if all(len(set(col)) > 1 for col in zip(*rows)):
                    break
            X, Y = [tuple(sorted((value(), value()))) for _ in range(2)]
            check(rows, k, X, Y, stats)
    assert all(
        stats["branch " + branch]
        for branch in (
            "corner",
            "one edge",
            "parallel",
            "corner and edge",
            "perpendicular",
        )
    )
    print("All independently reconstructed endpoints and witnesses agreed.")
    for name, count in sorted(stats.items()):
        print(f"{name}: {count}")
    for shift in [-1, 1]:
        try:
            face_check(*quartic, (c + Q(shift, 10**100), f, d), Counter())
        except AssertionError:
            print(f"Rejected quartic squared endpoint shifted by {shift}/10^100.")
        else:
            raise AssertionError("missed negative control")


if __name__ == "__main__":
    main()
