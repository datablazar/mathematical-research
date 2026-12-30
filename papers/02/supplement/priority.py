"""Exact finite prefixes of the cone construction. No inference from a limit plot."""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product

ZERO = Q(0), Q(0)
CORNERS = tuple(product((-1, 1), repeat=2))


def pow2(n):
    return Q(1, 1 << n)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def plus(x, y, k=1):
    return tuple(a + k * b for a, b in zip(x, y))


def dist(x, y):
    return max(abs(a - b) for a, b in zip(x, y))


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


@lru_cache(None)
def nearest(poly, target):
    """Solve a rational LP by its vertices. Last coordinate is the radius."""
    rows = [((u, v, 0), w) for u, v, w in poly]
    x, y = target
    rows.extend([((1, 0, 1), x), ((-1, 0, 1), -x),
                 ((0, 1, 1), y), ((0, -1, 1), -y)])
    best = None
    for tri in combinations(rows, 3):
        a, b, c, rhs = zip(*[(*v, t) for v, t in tri])
        d = det(a, b, c)
        if not d:
            continue
        r = Q(det(a, b, rhs), d)
        if r < 0 or best and r > best[0]:
            continue
        z = Q(det(rhs, b, c), d), Q(det(a, rhs, c), d)
        if all(dot((*z, r), v) >= w for v, w in rows):
            assert dist(z, target) == r
            best = min(best or (r, z), (r, z))
    assert best and best[0] <= dist(ZERO, target)
    return best[1]


BOX = ((1, 0, -1), (0, 1, -1), (-1, 0, -1), (0, -1, -1))
TRUE = ((1, 0), None, (-1, 2), (2, -1), None)
GRID = tuple(product((Q(-1, 32), Q(0), Q(1, 32)), repeat=2))


def cuts(e, s):
    rows = list(BOX)
    meta = []
    for h, v in enumerate(TRUE[:e + 1]):
        m = (s + h) // (4 + h)
        if not m:
            continue
        if v is None:  # false evidence stops, even as the stage increases
            m = min(m, 3)
            w = (-1, -2) if h == 1 else (1, 1)
        else:
            w = plus(v, (1, 0), (-1) ** m * pow2(m))
            meta.append((v, m))
        rows.append((*w, -pow2(m)))
    return tuple(rows), meta


def pair(e, j):
    return (e + j) * (e + j + 1) // 2 + j


def simulate(seed):
    # A finite array of requests. Evidence can be slow or deliberately invalid.
    n = 6
    k = Counter()
    marks, actions, used = {}, [], set()
    cancelled = inner = restarts = 0
    x = ZERO
    for s in range(1, 74):
        offers = []
        for e in range(n):
            j = 0
            while pair(e, j) in marks:
                j += 1
            p = pair(e, j)
            if p > s or (s * (2 * e + 3) + seed + 2 * p) % 17 > (e + 2):
                continue
            b = pow2(p + k[e] + 4) * min([Q(1)] + [
                r['restraint'] for q, r in marks.items() if q < p])
            eps = pow2(j + 3)
            # dyadic witness box. The equality case must fail the strict test.
            obs = plus(x, (1, -1), eps * b / 2)
            radius = eps * b / (2 if (s + e) % 7 == 0 else 4)
            if dist(obs, x) + radius < eps * b:
                offers.append((p, e, j, b, eps, obs))
        if not offers:
            continue
        p, e, j, b, eps, obs = min(offers)
        assert (p, k[e]) not in used
        used.add((p, k[e]))
        restarts += any(q == p and l < k[e] for q, l in used)
        k[e] += 1
        poly, true = cuts(e, s)
        target = CORNERS[(seed + j) % 4]
        y = nearest(poly, target)
        for v, m in true:
            assert dot(v, y) >= -2 * pow2(m)
        for z in GRID:
            if all(dot(z, v) >= 0 for v, _ in true):
                assert all(dot(z, (a, d)) >= c for a, d, c in poly)
                assert dist(y, z) <= 2 * dist(z, target)
                inner += 1
        x = plus(x, y, b)
        for q in list(marks):
            if q > p:
                del marks[q]
                cancelled += 1
        actions.append((p, b, y))
        marks[p] = dict(index=len(actions), restraint=b * eps,
                        y=y, obs=obs, scale=b, eps=eps)
        for q, mark in marks.items():
            tail = actions[mark['index']:]
            assert all(t > q for t, _, _ in tail)
            assert sum(w for _, w, _ in tail) <= mark['restraint'] / 4
            assert dist(x, plus(mark['obs'], mark['y'], mark['scale'])) <= (
                5 * mark['restraint'] / 4)
    assert sum(b for p, b, y in actions) <= Q(1, 4)
    return Counter(actions=len(actions), cancellations=cancelled,
                   repeated_ranks=restarts, feasible_inner_tests=inner)


def boundary_tests():
    checks = 0
    # The wedge with endpoints 1 and 1. The diagonal is on the boundary
    # of every closed dual limit, yet finite strict cuts admit overshoot.
    for n in range(1, 33):
        F = [(0, 1)]
        for k in range(1, n + 1):
            F.extend([(k, 1 - k), (-k, 1 + k)])
        for j in range(-9, 10):
            r = 1 + Q(j, 8 * n)
            assert all(dot(v, (r, 1)) >= 0 for v in F) == (abs(j) <= 8)
            checks += 1
        assert dot((-1, 1), (1 + Q(1, 2*n), 1)) < 0  # a non-strict cut breaks this
    # A false constraint with zero slack can exclude a whole ray, even locally.
    assert all(dot((-1, 0), (pow2(i), 0)) < 0 for i in range(1, 16))
    # Check the moment-curve exposure certificate, including negative inputs.
    for z, w in product(range(-12, 13), repeat=2):
        a, b = Q(z, 4), Q(w, 4)
        assert dot((1, -2*a, a*a), (b*b, b, 1)) == (a - b) ** 2
        checks += 1
    return checks


if __name__ == '__main__':
    counts = sum((simulate(i) for i in (1, 4, 13)), Counter())
    assert counts['cancellations'] and counts['repeated_ranks']
    counts['wedge_and_exposure_checks'] = boundary_tests()
    counts['linear_programmes'] = nearest.cache_info().misses
    print(json.dumps(counts, indent=2, sort_keys=True))
