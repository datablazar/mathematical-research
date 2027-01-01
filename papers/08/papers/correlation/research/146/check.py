"""Check exact attainment with an independent pair-difference formula and stress tests."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from random import Random

from quadratic import Radical, root, sign
from rectangle import bounds, lines, statistics


def from_pairs(points):
    a = b = c = 0
    for (x, y), (u, v) in combinations(points, 2):
        i = x - u
        j = y - v
        a += i * i
        b += i * j
        c += j * j
    # Never divide one Python integer by another in exact arithmetic.
    return (
        sign(b) * b * b / (a * c)
        if isinstance(a * c, Radical)
        else sign(b) * b * b / Q(a * c)
    )


def check_witness(points, k, X, Y, endpoint):
    extra = []
    assert 1 <= len(endpoint.witness) <= 3
    for n, x, y in endpoint.witness:
        assert isinstance(n, int) and n > 0
        assert X[0] <= x <= X[1] and Y[0] <= y <= Y[1]
        assert x in X or y in Y
        extra.extend([(x, y)] * n)
    assert len(extra) == k
    assert from_pairs(list(points) + extra) == endpoint.signed_square


def reference_centred(points, k, a, b):
    # The earlier centred formula, independently of the edge classification.
    n, x, y, xx, yy, xy = statistics(points)
    xx -= x * x / n
    yy -= y * y / n
    r = xy - x * y / n
    r2 = r * r / (xx * yy)
    parity = Q(k) - Q(k % 2, n + k)
    v, u = sorted((parity * a * a / xx, parity * b * b / yy))

    def top(s):
        if s > 0 and v < r2 * u:
            return (r2 + v) / (1 + v)
        t = u * v
        return (
            (1 if s > 0 else sign(t - r2))
            * (r2 + t + 2 * s * root(r2 * t))
            / ((1 + u) * (1 + v))
        )

    return -top(-sign(r)), top(sign(r))


def matrices():
    I = ((Q(1), Q(0)), (Q(0), Q(1)))
    R = ((Q(0), Q(1)), (Q(1), Q(0)))
    wrong = ((Q(-1), Q(0)), (Q(0), Q(-1)))
    zero = ((Q(0), Q(0)), (Q(0), Q(0)))
    vertical = ((Q(0), Q(0)), (Q(0), Q(1)))
    assert lines(I, R, I, (-1, 4), (1, 3)) == (Q(1, 3), 3, 1)
    assert lines(I, R, I, (-3, 0), (-3, 0)) is None
    assert lines(I, wrong, I, (-1, 1), (-1, 1)) is None
    assert lines(I, vertical, I, (-1, 1), (-1, 1)) is None
    assert lines(I, zero, I, (-1, 1), (-1, 1)) is None
    # Actual repeated singular values with stationary feasible completions.
    pts = [(x, x + 8 * z + 4 * t) for x, z, t in product((-1, 1), repeat=3)]
    _, e = bounds(pts, 2, (0, 3), (-27, 0))
    assert e.signed_square == Q(1, 81)
    for t in range(4):
        assert from_pairs(pts + [(0, -9 * t), (t, 0)]) == Q(1, 81)


def regressions():
    # Distinct representations of the same field, nearly tied radicals, live poles.
    t = root(89)
    assert t == root(356) / 2
    assert root(8) > root(2) + 1
    assert t * root(89) == 89
    assert (3 - t) / (3 + t) < 0
    assert (3 - t) / (3 + t) * (3 + t) == 3 - t
    eps = Q(1, 10**150)
    assert root(89 + eps) > t > root(89 - eps)
    assert -root(89 + eps) < -t < -root(89 - eps)
    matrices()

    example = [(-1, -1), (0, -1), (1, 1)]
    lo, hi = bounds(example, 2, (-1, 2), (-2, 1))
    assert lo.signed_square == -Q(169, 1224)
    assert hi.signed_square == (10 + t) / 22
    assert hi.witness == ((1, -1, (3 - t) / 4), (1, (t - 3) / 5, 1))
    assert hi.branch == "perpendicular"
    check_witness(example, 2, (-1, 2), (-2, 1), hi)
    check_witness(example, 2, (-1, 2), (-2, 1), lo)
    assert Q(10, 22) ** 2 - Q(89, 22**2) == Q(1, 44)
    assert isinstance(root(Q(1, 44)), Radical)

    sharp = [(-2, 2), (-2, 2), (-2, 3), (-1, 3), (-1, 3)]
    _, high = bounds(sharp, 3, (0, 1), (0, 1))
    assert high.signed_square == -(Q(47, 71) ** 2) and len(high.witness) == 3
    check_witness(sharp, 3, (0, 1), (0, 1), high)
    # Old perfect correlation, line meeting the box at interior points.
    _, high = bounds([(0, 1), (2, 5)], 4, (0, 4), (2, 6))
    assert high.signed_square == 1
    # Zero upper bound and fixed-coordinate counterexample to corner-only search.
    old = list(product((-1, 1), repeat=2))
    low, high = bounds(old, 4, (0, 0), (0, 1))
    assert low.signed_square == high.signed_square == 0
    low, high = bounds(example, 1, (0, 0), (-2, 2))
    assert high.witness == ((1, 0, Q(-1, 3)),)
    for bad, n, a, b in [
        (example, 0, (0, 1), (0, 2)),
        (example, 1, (3, 1), (0, 1)),
        ([(1, 2), (1, -1)], 1, (0, 1), (0, 1)),
        (example, 2, (0.0, 1), (0, 1)),
    ]:
        try:
            bounds(bad, n, a, b)
        except (TypeError, ValueError):
            continue
        raise AssertionError("Missing input validation")


def targeted():
    # Integer meshes rarely produce a perpendicular optimum. Challenge both
    # orientations and signs, and compare against all two-location edge choices
    # at rational samples near the algebraic optimum for every count split.
    pts = [(-1, -1), (0, -1), (1, 1)]
    X, Y = (-1, 2), (-2, 1)
    total = 0
    for k in (2, 3, 4, 5, 8, 13):
        upper = bounds(pts, k, X, Y)[1]
        assert isinstance(upper.signed_square, Radical)
        assert upper.branch == "perpendicular"
        check_witness(pts, k, X, Y, upper)
        for flip in (False, True):
            for swap in (False, True):
                data = [(y, x) if swap else (x, y) for x, y in pts]
                a, b = (Y, X) if swap else (X, Y)
                if flip:
                    data = [(x, -y) for x, y in data]
                    b = tuple(-t for t in reversed(b))
                out = bounds(data, k, a, b)[0 if flip else 1]
                check_witness(data, k, a, b, out)
                assert out.branch == "perpendicular"
                assert (
                    -out.signed_square if flip else out.signed_square
                ) == upper.signed_square
        # Use rational approximations to both free coordinates. Scaling by
        # 10^6 keeps the pair-difference check entirely in integers.
        scale = 10**6
        (_, _, v), (_, u, _) = upper.witness

        def bracket(x, scale=scale):
            i, j = -2 * scale, 2 * scale
            while j - i > 1:
                t = (i + j) // 2
                if x * scale > t:
                    i = t
                else:
                    j = t
            return i, j

        u0, u1 = bracket(u)
        v0, v1 = bracket(v)
        boundary = [
            (scale * x, t) for x in X for t in (scale * Y[0], v0, v1, scale * Y[1])
        ]
        boundary += [(s, scale * y) for y in Y for s in (u0, u1)]
        old = [(scale * x, scale * y) for x, y in pts]
        best = Q(-1)
        for a, b in combinations_with_replacement(boundary, 2):
            for i in range(1, k):
                best = max(best, from_pairs(old + [a] * i + [b] * (k - i)))
                total += 1
        assert best < upper.signed_square < best + Q(1, 10**11)
    print("Perpendicular optima, nearby rational multisets", total)

    # All count splits matter for the nonpositive case. Compare with a direct
    # unsorted enumeration that never differentiates the objective.
    sharp = [(-2, 2), (-2, 2), (-2, 3), (-1, 3), (-1, 3)]
    corners = list(product((0, 1), repeat=2))
    for k in (3, 4, 5, 7, 10, 15):
        top = bounds(sharp, k, (0, 1), (0, 1))[1]
        assert top.signed_square <= 0
        assert top.signed_square == max(
            from_pairs(sharp + list(x))
            for x in combinations_with_replacement(corners, k)
        )


def old_sample(rng):
    while True:
        pts = [
            (rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(rng.randint(2, 7))
        ]
        if min(len(set(c)) for c in zip(*pts)) >= 2:
            return pts


def stress():
    rng = Random(146)
    branches = Counter()
    tests = 0
    count = 0
    for i in range(180):
        points = old_sample(rng)
        X, Y = [tuple(sorted(rng.randint(-4, 4) for _ in range(2))) for _ in range(2)]
        k = 1 + i % 3
        lo, hi = bounds(points, k, X, Y)
        assert lo.signed_square <= hi.signed_square
        for out in (lo, hi):
            check_witness(points, k, X, Y, out)
            branches[out.branch] += 1

        # Uniform five-point meshes, including all corners. Preserve exactness by
        # multiplying every input by four before enumerating the multisets.
        def mesh(a, b):
            return sorted({(4 - t) * a + t * b for t in range(5)})

        scaled = [(4 * x, 4 * y) for x, y in points]
        low, high = Q(2), Q(-2)
        for added in combinations_with_replacement(product(mesh(*X), mesh(*Y)), k):
            z = from_pairs(scaled + list(added))
            low = min(low, z)
            high = max(high, z)
            tests += 1
        assert lo.signed_square <= low <= high <= hi.signed_square
        if high <= 0:
            assert hi.signed_square == high
        if low >= 0:
            assert lo.signed_square == low
        # Swap columns, positive affine transformations, reflection and old-row order.
        trans = [(3 * b - 7, 1 - 2 * a) for a, b in reversed(points)]
        tx = tuple(3 * y - 7 for y in Y)
        ty = tuple(1 - 2 * x for x in X[::-1])
        m, M = bounds(trans, k, tx, ty)
        assert (lo.signed_square, hi.signed_square) == (
            -M.signed_square,
            -m.signed_square,
        )
        count += 1
    print("Grid cases", count, "multisets", tests, "branches", dict(branches))
    for i in range(96):
        pts = old_sample(rng)
        n, x, y, *_ = statistics(pts)
        a, b = [Q(rng.randint(0, 6), rng.randint(1, 4)) for _ in range(2)]
        k = 1 + i % 8
        X, Y = (x / n - a, x / n + a), (y / n - b, y / n + b)
        out = bounds(pts, k, X, Y)
        for e in out:
            check_witness(pts, k, X, Y, e)
        assert tuple(e.signed_square for e in out) == reference_centred(pts, k, a, b)
    print("Centred formula checks", 96)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    regressions()
    targeted()
    stress()
