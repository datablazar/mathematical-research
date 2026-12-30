"""Finite checks for the combined proof. Python 3.10+, standard library only.

This independent small-grid implementation uses exact probabilities to verify
commutation and exact arithmetic for discontinuous costs. Numerical tests of
the pairing use a relative and absolute tolerance. The best event constants
are calculated separately for each grid. They cannot prove a uniform bound.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import fsum, isclose, isfinite, prod, sqrt
from random import Random

stats = Counter()
rng = Random(4730326)
TOL = 2e-9


def below(x, y):
    assert (
        isfinite(x)
        and isfinite(y)
        and (x <= y or isclose(x, y, abs_tol=TOL, rel_tol=TOL))
    ), (x, y)


def same(x, y):
    below(x, y)
    below(y, x)


def lower(i, j):
    return all(a <= b for a, b in zip(i, j))


class Grid:
    """A bit is visible once every coordinate has reached its site."""

    def __init__(self, sites, broken=False):
        self.d = len(sites[0])
        self.top = tuple(map(max, zip(*sites)))
        self.keys = list(product(*(range(x + 1) for x in self.top)))
        bits = list(product((0, 1), repeat=len(sites)))
        self.n = len(bits)
        self.atoms = range(self.n)
        probs = []
        for x in bits:
            mass = F(1)
            for j, t in enumerate(sites):
                past = sum((1 + k) * x[k] for k in range(j) if lower(sites[k], t))
                if broken and j == 1:
                    past += x[0]
                p = (F(1, 2), F(1, 257), F(1, 5), F(2, 3))[(j + past) % 4]
                mass *= p if x[j] else 1 - p
            probs.append(mass)
        assert sum(probs) == 1 and min(probs) > 0
        self.probs = list(map(float, probs))
        self.groups = {}
        for i in self.keys:
            partition = defaultdict(list)
            visible = [k for k, t in enumerate(sites) if lower(t, i)]
            for w, x in enumerate(bits):
                partition[tuple(x[k] for k in visible)].append(w)
            self.groups[i] = [
                (block, sum(probs[w] for w in block)) for block in partition.values()
            ]
        masses = [0.0] * (1 << self.n)
        for mask in range(1, len(masses)):
            bit = mask & -mask
            masses[mask] = masses[mask ^ bit] + self.probs[bit.bit_length() - 1]
        self.event_mass = masses

    def commutes(self):
        """Check E_i E_j=E_min on every singleton with rational masses."""
        for i, j in combinations(self.keys, 2):
            meet = tuple(map(min, i, j))
            if meet == i or meet == j:
                continue
            parent = {w: (block, p) for block, p in self.groups[meet] for w in block}
            weights = {b[0]: p for b, p in self.groups[self.top]}
            for a, p in self.groups[i]:
                for b, q in self.groups[j]:
                    if parent[a[0]][0] is not parent[b[0]][0]:
                        continue
                    overlap = sum(weights[w] for w in set(a).intersection(b))
                    if overlap * parent[a[0]][1] != p * q:
                        return False
                    stats["Exact atom intersections"] += 1
        return True

    def avg(self, row):
        return fsum(p * x for p, x in zip(self.probs, row))

    def project(self, i, row):
        out = [0.0] * self.n
        for block, prob in self.groups[i]:
            a = sum(self.probs[w] * row[w] for w in block) / float(prob)
            for w in block:
                out[w] = a
        return out

    def means(self, row):
        return {i: self.project(i, row) for i in self.keys}

    def diff(self, table, i, axes):
        terms = []
        for mask in product((0, 1), repeat=len(axes)):
            j = list(i)
            for k, a in enumerate(axes):
                j[a] -= mask[k]
            if min(j) >= 0:
                terms.append(((-1) ** sum(mask), table[tuple(j)]))
        return [sum(sign * x[w] for sign, x in terms) for w in self.atoms]

    def maximal(self, data):
        return list(map(max, zip(*data.values())))

    def majorant(self, m, p):
        """Find a finite witness satisfying every bound of the majorant lemma."""
        base = [sqrt(min(x, x**p)) for x in m]
        v = list(base)
        constant = 2 * (2**self.d + self.d * 2 ** (self.d - 1))
        for _ in range(128):
            projected = self.means(v)
            tests = [self.maximal(projected)]
            for axis, n in enumerate(self.top):
                acc = [0.0] * self.n
                for j in range(1, n + 1):
                    deltas = [
                        self.diff(projected, i, (axis,))
                        for i in self.keys
                        if i[axis] == j
                    ]
                    costs = [max(x[w] ** 2 for x in deltas) for w in self.atoms]
                    old = list(self.top)
                    old[axis] = j - 1
                    pred = self.project(tuple(old), costs)
                    acc = [u + y for u, y in zip(acc, pred)]
                tests.append(list(map(sqrt, acc)))
            if all(max(t[w] for t in tests) <= constant * v[w] for w in self.atoms):
                assert all(x >= y for x, y in zip(v, base))
                below(self.avg([x * x for x in v]), 4 * self.avg([x * x for x in base]))
                stats["Admissible finite majorants"] += 1
                return v, constant, projected
            v = [base[w] + sum(t[w] for t in tests) / constant for w in self.atoms]
        raise AssertionError("No admissible majorant found")

    def event_constant(self, terms):
        """Compute the best normalised bound on adapted arrays by all event tests.

        Each atom contributes its weighted mass to every event containing it.
        A subset sum over bitmasks evaluates all events, including non-atoms.
        """
        cost = [0.0] * (1 << self.n)
        for i, row in terms.items():
            for b, _ in self.groups[i]:
                mask = sum(1 << w for w in b)
                cost[mask] += fsum(self.probs[w] * row[w] for w in b)
        for k in self.atoms:
            bit = 1 << k
            for start in range(0, len(cost), bit * 2):
                for j in range(start, start + bit):
                    cost[j + bit] += cost[j]
        stats["Nonempty events tested"] += len(cost) - 1
        best = max(cost[j] / self.event_mass[j] for j in range(1, len(cost)))
        # On a selected singleton the array can illegally use future information.
        if any(sum(y[w] for y in terms.values()) > best + 1e-7 for w in self.atoms):
            stats["Control rejected anticipative singleton tests"] += 1
        return best


def check_jumps(grid, axis, n, projected, v, g, L, p):
    """Use the running maximum of projected V before taking either root."""
    layer = lambda j: {i: x for i, x in projected.items() if i[axis] == j}
    U = grid.maximal(layer(0))
    pred = [0.0] * grid.n
    total = {b: [0.0] * grid.n for b in (1, p)}
    for j in range(1, n + 1):
        next_layer = layer(j)
        new = list(map(max, zip(U, grid.maximal(next_layer))))
        steps = [grid.diff(projected, i, (axis,)) for i in next_layer]
        A = [max(x[w] ** 2 for x in steps) for w in grid.atoms]
        key = list(grid.top)
        key[axis] = j - 1
        gamma = grid.project(tuple(key), A)
        for w in grid.atoms:
            pred[w] += gamma[w]
            below(sqrt(pred[w]), L * U[w])
            for b, subtotal in total.items():
                subtotal[w] += U[w] ** (2 / b - 2) * gamma[w]
            G0, G1 = (max(x, x ** (1 / p)) for x in (U[w], new[w]))
            if G1 > 2 * G0:
                b = p if new[w] <= 1 else 1
                below(2**b * U[w], new[w])
                below(new[w] ** 2 / 4, A[w])
                below(G1**2, 4 * 2 ** (2 - 2 * b) * U[w] ** (2 / b - 2) * A[w])
                stats[
                    "Large jumps above cutoff" if b == 1 else "Large jumps below cutoff"
                ] += 1
        U = new
    for w in grid.atoms:
        below(sqrt(pred[w]), L * v[w])
        for b in total:
            below(total[b][w], b * L**2 * g[w] ** 2)
            stats["Predictable sums with mixed costs"] += 1


def check_reverse(grid, diffs, sq):
    """Test the restricted dual pairing and the low-moment interpolation step."""
    axes = tuple(range(grid.d))
    z = [complex((-1) ** j, (5 * j + 1) % 7) for j in grid.atoms]
    projections = grid.means(z)
    dz = {i: grid.diff(projections, i, axes) for i in grid.keys}
    zs = [sqrt(fsum(abs(row[j]) ** 2 for row in dz.values())) for j in grid.atoms]
    for quantile in (0.25, 0.5, 0.75):
        bound2 = sorted(sq)[int(quantile * grid.n)]
        if bound2 == 0:
            continue
        bound = sqrt(bound2)
        low = [int(x <= bound2) for x in sq]
        density = grid.means(low)
        C = {
            i: [diffs[i][w] if density[i][w] >= 0.5 else 0.0 for w in grid.atoms]
            for i in grid.keys
        }
        TC = [0j] * grid.n
        for i in grid.keys:
            parts = grid.diff(grid.means(C[i]), i, axes)
            TC = [x + y for x, y in zip(TC, parts)]
        lhs = grid.avg([(x.conjugate() * y).real for x, y in zip(TC, z)])
        rhs = grid.avg(
            [
                sum((C[i][w].conjugate() * dz[i][w]).real for i in grid.keys)
                for w in grid.atoms
            ]
        )
        same(lhs, rhs)
        absolute = grid.avg(
            [sum(abs(C[i][w]) * abs(dz[i][w]) for i in grid.keys) for w in grid.atoms]
        )
        below(abs(lhs), absolute)
        below(absolute, 2 * grid.avg([b * sqrt(x) * y for b, x, y in zip(low, sq, zs)]))
        Csq = [fsum(abs(row[w]) ** 2 for row in C.values()) for w in grid.atoms]
        below(grid.avg(Csq), 2 * grid.avg([x * b for x, b in zip(sq, low)]))
        stats["Restricted dual pairings"] += 1
        for p, r in ((1.0, 1.1), (1.1, 1.5), (1.8, 1.99)):
            base = grid.avg(
                [min(x ** (p / 2), x ** (r / 2) / bound ** (r - p)) for x in sq]
            )
            tail = grid.avg([x ** (r / 2) * (1 - b) for x, b in zip(Csq, low)])
            below(tail, 2 ** (r / 2) * bound ** (r - p) * base)
            stats["Interpolation below two"] += 1


def run_grid(grid, f, p):
    axes = tuple(range(grid.d))
    means = grid.means(f)
    diffs = {i: grid.diff(means, i, axes) for i in grid.keys}
    m = [0.02 + max(abs(y[w]) for y in means.values()) for w in grid.atoms]
    sq = [fsum(abs(x[w]) ** 2 for x in diffs.values()) for w in grid.atoms]
    same(grid.avg(sq), grid.avg([abs(x) ** 2 for x in f]))
    check_reverse(grid, diffs, sq)
    v, L, projected = grid.majorant(m, p)
    g = [max(x, x ** (1 / p)) for x in v]
    roots = {i: [max(x, x ** (1 / p)) for x in projected[i]] for i in grid.keys}
    peak = grid.maximal(roots)
    B = grid.avg([x * x for x in v])
    for w in grid.atoms:
        same(min(g[w] ** 2, g[w] ** (2 * p)), v[w] ** 2)
        below(m[w], g[w] ** 2)
        below(peak[w], L * g[w])
    full = grid.event_constant(
        {i: [abs(x) ** 2 / z**4 for x, z in zip(diffs[i], roots[i])] for i in grid.keys}
    )
    q = p / (p - 1)
    a = 2 - q
    for axis, n in enumerate(grid.top):
        check_jumps(grid, axis, n, projected, v, g, L, p)
        others = tuple(j for j in axes if j != axis)
        Y = {i: grid.diff(means, i, others) for i in grid.keys}
        final = grid.event_constant(
            {
                i: [abs(x) ** 2 / z**4 for x, z in zip(Y[i], roots[i])]
                for i in grid.keys
                if i[axis] == n
            }
        )
        for r in range(1, grid.d + 1):
            beta = 2 ** (1 - r)
            wgt = [z ** (-beta) * x ** (2 * beta - 2) for x, z in zip(g, m)]
            X = [u * y for u, y in zip(wgt, sq)]
            cutoff = [x / p**grid.d for x in X]
            h0 = [min(1.0, x ** (p - 1)) for x in cutoff]
            h = [max(1e-7, x) for x in h0]
            for val, test in zip(cutoff, h0):
                same(val * test, min(val, val**p))
                below(test**q, val * test)
            H = grid.means(h)
            Mh = grid.maximal(H)
            fq = grid.avg([x**q for x in h])
            below(grid.avg([x**q for x in Mh]), p ** (q * grid.d) * fq)
            wh = grid.means([x * y for x, y in zip(h, wgt)])
            A = Bsum = term = cross = 0.0
            largest = [0.0] * grid.n
            for i in grid.keys:
                j = i[axis]
                old = tuple(v0 - 1 if k == axis else v0 for k, v0 in enumerate(i))
                W = []
                for t in grid.atoms:
                    cur, prev = H[i][t], (H[old][t] if j else 0.0)
                    if prev > cur * 3 and a > 0:
                        assert cur ** (-a) > (cur + prev) ** (-a)
                        stats["Adjacent means with a large decrease"] += 1
                    z = roots[i][t]
                    W1, W2 = z * z, (cur + prev) ** (-a)
                    W.append(W1 + W2)
                    coef = grid.probs[t]
                    Z = 0.0
                    Bpart = abs(diffs[i][t]) ** 2
                    if j == n:
                        b = abs(Y[i][t]) ** 2
                        term += coef * b * wh[i][t]
                        Z += b * wh[i][t] ** 2
                        Bpart += b
                    if j:
                        olddiff = Y[old][t]
                        value = wh[i][t] - wh[old][t]
                        Z += abs(olddiff * value) ** 2
                        cross += coef * (diffs[i][t].conjugate() * olddiff).real * value
                    A += coef * Z * (W1 + W2)
                    Bsum += coef * Bpart / (W1 + W2)
                    price = z**4 / (W1 + W2)
                    largest[t] = max(largest[t], price)
                    if z > 1:
                        below(price, (L * v[t]) ** 2)
                        stats["Above cutoff reciprocal bounds"] += 1
                    else:
                        below(price, (L * v[t]) ** (4 / p) * (2 * Mh[t]) ** a)
                        stats["Below cutoff reciprocal bounds"] += 1
                # Adaptedness is necessary for the all-event bound to apply.
                for b, _ in grid.groups[i]:
                    assert all(W[u] == W[b[0]] for u in b)
            lhs = grid.avg([xx * hh for xx, hh in zip(X, h)])
            same(lhs, term - 2 * cross)
            below(lhs, 2 * sqrt(A * Bsum))
            below(Bsum, (full + final) * grid.avg(largest))
            below(
                grid.avg(largest),
                L**2 * B
                + L ** (4 / p) * B ** (2 / p) * (2 * p**grid.d) ** a * fq ** (a / q),
            )
            stats["Weighted pairings and reciprocal estimates"] += 1


def test_costs():
    """Rational functions with jumps, evaluated on both sides of each jump."""
    for k in (1, 3, 8, 17):
        jump = 2**k
        # D = 2*jump. The three jumps are far enough apart for each
        # doubling interval to cross at most one.
        p = k + 2
        pts = (F(1), F(4), F(16))
        for closed in (True, False):

            def H(x, jump=jump, closed=closed, pts=pts):
                return x * prod(
                    jump if x > t or (closed and x == t) else 1 for t in pts
                )

            def Xi(x, jump=jump, p=p, pts=pts):
                return x + sum(
                    (jump - 1) * jump**j * min(x, x**p / t ** (p - 1))
                    for j, t in enumerate(pts)
                )

            for x in [F(0)] + [
                F(2) ** j * F(y, 4) for j in range(-8, 11) for y in (3, 4, 5)
            ]:
                assert H(x) <= Xi(x)
                assert 4 * Xi(x / 4) <= 3 * H(x)
                stats["Exact jump cost tests"] += 1
                stats["Control rejected removing input dilation"] += int(Xi(x) > H(x))
            t = F(1, 2) if closed else F(3, 4)
            assert H(2 * t) == 2 * jump * H(t)
            for d in range(1, 5):
                n = (k + 1) // (2 * d)
                if n:
                    assert F(1, 2 ** (d * n)) * H(2 * t) > H(t)
                    stats["Exact fair product lower tests"] += 1
                n = (k + 1) // (4 * d)
                if n >= 2:
                    walk = F(n - 1, n)
                    assert (1 - walk) * (n - 1) == walk
                    for j in range(n * n):
                        assert j + (n - 1) ** 2 <= 2 * n * n
                    assert walk ** (d * n * n) >= F(1, 4 ** (d * n))
                    assert F(1, 4 ** (d * n)) * H(2 * t) > H(t)
                    stats["Exact reverse walk lower tests"] += 1


def reciprocal_tests():
    """Test the proof reductions, without assuming a uniform Davis constant."""
    rnd = Random(407)
    loc = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 1, 1)]
    grid = Grid(loc)
    assert grid.commutes()
    for trial in range(12):
        f = [rnd.randrange(-5, 6) for _ in grid.atoms]
        if trial == 0:
            # Force a large jump in the direction revealing the rare second bit.
            f = [10000 if w & 4 else 0 for w in grid.atoms]
        means = grid.means(f)
        m = [0.01 + max(abs(a[w]) for a in means.values()) for w in grid.atoms]
        for p in (1.0, 2.0, 5.0):
            v, L, projected = grid.majorant(m, p)
            phi = lambda a: max(a, a**(1/p))
            g = list(map(phi, v))
            Z = {i: [a*a+1 for a in row] for i, row in means.items()}
            max_z = grid.maximal(Z)
            h = [sqrt(z)/u**2 for z, u in zip(max_z, g)]
            for i in grid.keys:
                conditional = grid.project(i, h)
                for w in grid.atoms:
                    below(sqrt(Z[i][w])/(8*phi(projected[i][w])**2), conditional[w])
                    stats["Three-coordinate reciprocal comparisons"] += 1
            if p != 1:
                continue
            h = [1/u for u in v]
            for axis, n in enumerate(grid.top):
                def at(j):
                    key = list(grid.top)
                    key[axis] = j
                    return tuple(key)
                G = list(projected[at(0)])
                old = grid.project(at(0), h)
                energy = jumps = 0
                for j in range(1, n+1):
                    now = grid.project(at(j), h)
                    new = [max(x,y) for x,y in zip(G, projected[at(j)])]
                    energy += grid.avg([a**4*(u-t)**2 for a,u,t in zip(G,old,now)])
                    jumps += grid.avg([a*a*b*b*max(u-t,0)**2 if b>2*a else 0
                                       for a,b,u,t in zip(G,new,old,now)])
                    for a,b in zip(G,new):
                        factor = (b/a)**2
                        same(a**4*factor, b**4/factor)
                        if b>2*a:
                            assert b**4 > 4*a*a*b*b
                            stats["Large jumps exposing unbalanced fourth power"] += 1
                    G, old = new, now
                below(energy, grid.avg([b**4*t*t for b,t in zip(G,h)]))
                below(jumps, 4*L**4*grid.avg([u*u for u in v]))
                stats["Endpoint energy and jump sums"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    sites = (
        [(0,), (1,), (2,)],
        [(1, 0), (0, 1), (1, 1), (2, 2)],
        [(0, 0), (1, 0), (0, 1), (1, 1)],
        [(0, 0), (0, 1), (0, 2)],
        [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)],
    )
    assert not Grid(sites[1], broken=True).commutes()
    print("Noncommuting control rejected.")
    for loc in sites:
        grid = Grid(loc)
        assert grid.commutes()
        for p in (2.0, 2.2, 4.0, 9.0):
            for amp in (0.02, 0.35, 4.0):
                f = [
                    amp * complex(rng.choice((-1, 0, 1, 3)), rng.choice((-2, 0, 2)))
                    for _ in grid.atoms
                ]
                run_grid(grid, f, p)
    # The second bit, given a zero at time zero, has mass 1/257.
    # Force a genuine exceptional upward jump on each branch of phi.
    rare = Grid([(0,), (1,)])
    assert rare.commutes()
    for amplitude in (0.6, 50.0):
        for p in (2.0, 4.0):
            run_grid(rare, [0.0, amplitude, 0.0, 0.0], p)
    test_costs()
    reciprocal_tests()
    # A positive low-event density alone cannot replace the half threshold.
    # Start at 1. One increment is 0, +1 or -1. At cutoff 1 only the
    # zero increment is low. A constant dual test sees the initial term.
    mass = (F(1, 17), F(8, 17), F(8, 17))
    values = (0, 1, -1)
    assert sum(mass) == 1 and sum(x * b for x, b in zip(mass, values)) == 0
    low_mass = sum(x for x, b in zip(mass, values) if 1 + b * b <= 1)
    assert 0 < 2 * low_mass < 1
    print("Positive density in place of half-density rejected.")
    # At q=3/2, dropping the previous mean multiplies the squared
    # changed denominator by (current+previous)/current. On one
    # fair branch the current test is tiny and the old one is near 1/2.
    for k in range(2, 31):
        tiny = F(1, 2 ** (2 * k))
        old = (1 + tiny) / 2
        assert (tiny + old) / tiny > 2 ** (2 * k - 2)
        stats["Control unbounded loss from dropping previous mean"] += 1
    for key in sorted(stats):
        print(f"{key}: {stats[key]:,}")
    assert len(stats) == 21 and min(stats.values()) > 0
    print("Finite comparisons passed. Floating-point tolerance 2e-9.")


if __name__ == "__main__":
    main()
