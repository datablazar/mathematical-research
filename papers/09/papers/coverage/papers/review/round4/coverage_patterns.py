"""Ordered marks and the triple-row bound. Offline, Python 3.11+, stdlib.

Bit z of each truth table denotes one whole retained subset. Independent
checks enumerate simple cycles on the original variables and solve small
linear complementarity problems by exact support enumeration.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def endpoints(d, marks, rows):
    base = (d - 1)**2 + 1
    unit = d * (d - 1) * base**len(rows)
    table = []
    for j, (mark, row) in enumerate(zip(marks, rows, strict=True)):
        slack = [unit - base**j] * d
        slack[mark] = (d - 1) * base**j
        left, bands = 0, {}
        for i in range(d):
            right = left + slack[i-1] + slack[i] - unit
            assert left < right
            if i in row:
                bands[i] = left, right
            left += unit - slack[(i+1) % d] - unit // d
        assert left == 0
        table.append(bands)
    return table


def cycles(d, table):
    """No assumed column order, simplex restriction or row elimination."""
    arcs = [[] for _ in range(d + len(table))]
    for r, bands in enumerate(table):
        for i, (lo, hi) in bands.items():
            arcs[i].append((r + d, hi, (r, i)))
            arcs[r + d].append((i, -lo, (r, i)))
    bad = set()

    def visit(start, node, seen, cost, cells):
        for v, length, cell in arcs[node]:
            if v == start and cost + length < 0:
                obstruction = cells | {cell}
                assert len(obstruction) == 2*d
                bad.add(obstruction)
            if v > start and v not in seen:
                visit(start, v, seen | {v}, cost + length, cells | {cell})

    for i in range(d):
        visit(i, i, {i}, 0, frozenset())
    return bad


def moves(d, marks):
    n = len(marks)
    for i in range(d):
        yield [i] * n
    for i, k in combinations(range(d), 2):
        yield [c if c in (i, k) else None for c in marks]
    for j, i in enumerate(marks):
        for k in range(d):
            if k != i:
                yield [c if c in (i, k) else None for c in marks[:j]] + [None] + [k]*(n-j-1)


def check_mask(d, marks, rows):
    bad = cycles(d, endpoints(d, marks, rows))
    cells = [(r, i) for r, row in enumerate(rows) for i in sorted(row)]
    assert len(cells) <= 20
    n = 1 << len(cells)
    full = (1 << n) - 1
    # Every other block of 2^i bits contains cell i.
    keep = {}
    for i, e in enumerate(cells):
        bits = ((1 << (1 << i)) - 1) << (1 << i)
        for k in range(i+1, len(cells)):
            bits |= bits << (1 << k)
        keep[e] = bits
    valid = full
    for cycle in bad:
        included = full
        for e in cycle:
            included &= keep[e]
        valid &= ~included

    available = [[keep.get((j, i), 0) & keep.get((j, (i+1) % d), 0)
                  for i in range(d)] for j in range(len(rows))]
    earlier = [0]*d
    forbidden = 0
    for j, mark in enumerate(marks):
        for k in range(d):
            extension = available[j][k]
            for i in range(d):
                if i != k:
                    extension &= earlier[i]
            forbidden |= extension
        earlier[mark] |= available[j][mark]
    all_marked = full
    for marked in earlier:
        all_marked &= marked
    assert forbidden | all_marked == full ^ valid
    avoids = 0
    for move in moves(d, marks):
        allowed = full
        for j, i in enumerate(move):
            if i is not None:
                allowed &= ~available[j][i]
        avoids |= allowed
    assert valid == avoids
    return n, len(bad)


def graph_checks():
    rng = Random(15055)
    checked = retained = conflicts = 0
    for d in range(3, 7):
        for example in range(10):
            marks = list(range(d)) + [rng.randrange(d)]
            rng.shuffle(marks)
            if example == 0 and d <= 4:
                rows = [set(range(d)) for _ in marks]
            else:
                rows = [{c, (c+1) % d} for c in marks]
                for row in rows:
                    row.add(rng.randrange(d))
                if example % 3 == 0:
                    marks[-1] = (marks[-1]+1) % d
                if example % 4 == 1:
                    rows[0] = {0}
                    rows[1] = set()
                if sum(map(len, rows)) > 20:
                    rows[-1] = {marks[-1], (marks[-1]+1) % d}
            count, bad = check_mask(d, marks, rows)
            checked += 1
            retained += count
            conflicts += bad
    print('masks', checked, 'retained subsets', retained, 'negative-cycle sets', conflicts)

def savings(edges):
    # Subtract the charge from the two vertex charges. This checks the
    # matrix without invoking the triangular formula.
    matrix = []
    for j, (c, a) in enumerate(edges):
        row = []
        for t, (i, k) in enumerate(edges):
            charge = (j < t and c in (i, k)) or (j > t and k in (c, a))
            row.append(F(int(i in (c, a)) + int(k in (c, a)) - int(charge)))
        matrix.append(row)
    return matrix


def complementarity(matrix):
    """Solve on each candidate active support by Gauss-Jordan elimination."""
    m = len(matrix)
    for size in range(m, -1, -1):
        for chosen in combinations(range(m), size):
            a = [[matrix[i][j] for j in chosen] + [F(1)] for i in chosen]
            for p in range(size):
                a[p] = [x/a[p][p] for x in a[p]]
                for i in range(size):
                    if i != p:
                        a[i] = [x-a[i][p]*y for x, y in zip(a[i], a[p])]
            mass = [F(0)]*m
            for i, j in enumerate(chosen):
                mass[j] = a[i][-1]
            if any(x < 0 for x in mass):
                continue
            if all((s := sum(x*y for x, y in zip(mass, row))) >= 1
                   and (not mass[j] or s == 1) for j, row in enumerate(matrix)):
                return mass
    raise AssertionError('No complementary solution')


def row_bound(d, m):
    q, r = divmod(2*m, d)
    return ((d-r)*F(q, q+1) + r*F(q+1, q+2))/2


def correction(d, m):
    q, r = divmod(2*m, d)
    if d % 2 == 0 or q == 0 or r == 0:
        return F(0)
    if q == 1:
        return F(2**r + 1, 18*2**r)
    return F(1, 4*(q+1)**2*(q+2)**2)


def verify_law(d, edges):
    masses = complementarity(savings(edges))
    totals = [sum((x for x, e in zip(masses, edges) if i in e), F(0))
              for i in range(d)]
    assert all(0 <= x <= 1 for x in totals)
    W = sum(masses, F(0))
    assert W + correction(d, len(edges)) <= row_bound(d, len(edges))
    assert sum(x*x for x in totals)/2 + sum(x*x for x in masses) == W
    for j, (c, a) in enumerate(edges):
        charged = 4 - totals[c] - totals[a]
        charged += sum(x for t, (x, (i, k)) in enumerate(zip(masses, edges))
                       if (t > j and c in (i, k)) or (t < j and k in (c, a)))
        assert charged <= 3
    return W


def finite_checks():
    checked = equality = 0
    for d in (4, 5):
        edges = [(i, (i+s) % d) for i in range(d) for s in (-1, 1)]
        for m in range(4 if d == 4 else 5):
            attained = sharp = False
            for jobs in product(edges, repeat=m):
                checked += 1
                W = verify_law(d, jobs)
                if W == row_bound(d, m):
                    equality += 1
                    attained = True
                sharp |= W + correction(d, m) == row_bound(d, m)
            assert attained == (d % 2 == 0 or 2*m < d or 2*m % d == 0)
            assert sharp
    print('ordered edge lists', checked, 'complementary mass equal to row bound', equality)


def schedule(d, m):
    q, r = divmod(2*m, d)
    if d % 2 == 0 or q == 0:
        edges = [(i + (k % 2), i + 1 - (k % 2)) for i in range(0, d-1, 2)
                 for k in range(q + (i < r))]
    else:
        assert r == 0
        edges = [(i, (i+1) % d) for i in range(d)] * (q//2)
    assert len(edges) == m
    degrees = Counter(i for edge in edges for i in edge)
    weights = [F(1, 1+degrees[i]) for i in range(d)]
    count = Counter()
    ranked = []
    for edge in edges:
        count[edge] += 1
        ranked.append((count[edge]*weights[edge[0]], edge))
    edges = [e for _, e in sorted(ranked)]
    marks = list(range(d)) + [c for c, _ in edges]
    rows = [{i, (i+1) % d} for i in range(d)]
    rows.extend({c, (c+1) % d, a, (a+1) % d} for c, a in edges)
    prices = weights + [weights[c] for c, _ in edges]
    return marks, rows, prices, edges


def odd_schedule(d, m):
    """One path followed by a matching. Label first, then sort by price."""
    r = 2*m - d
    assert 0 < r < d and d % 2
    ranked = []
    w = F(1, 2)
    for j in range(r+1):
        ranked.append((w, j, j+1))
        w = (1-w)/2
    for j in range(r+2, d, 2):
        ranked.append((F(1, 2), j, j+1))
    ranked.sort()
    assert len(ranked) == m
    prices = [F(1)]*d
    for w, c, a in ranked:
        prices[c] -= w
        prices[a] -= w
        prices.append(w)
    assert all(x > 0 for x in prices)
    edges = [(c, a) for _, c, a in ranked]
    marks = list(range(d)) + [c for c, _ in edges]
    rows = [{i, (i+1) % d} for i in range(d)]
    rows.extend({c, (c+1) % d, a, (a+1) % d} for c, a in edges)
    return marks, rows, prices, edges


def cheapest_miss(bad, prices):
    """Minimum weighted transversal, directly on the negative cycles."""
    if not bad:
        return F(0)
    first = min(bad, key=lambda c: sorted(c))
    return min(prices[r] + cheapest_miss([c for c in bad if (r, i) not in c], prices)
               for r, i in first)


def sharpness_checks():
    tests = plays = direct = 0
    for d in range(4, 11):
        for m in range(3*d + 1):
            if d % 2 and m > d and m % d:
                continue
            path = d % 2 and d < 2*m < 2*d
            marks, rows, prices, edges = (odd_schedule if path else schedule)(d, m)
            target = row_bound(d, m) - correction(d, m)
            assert sum(x*len(r) for x, r in zip(prices, rows)) == 2*d - target
            for move in moves(d, marks):
                assert sum(prices[j] for j, i in enumerate(move)
                           if i is not None and {i, (i+1) % d} <= rows[j]) >= 1
                plays += 1
            assert verify_law(d, edges) == target
            tests += 1
            if d <= 7 and m <= 4:
                bad = cycles(d, endpoints(d, marks, rows))
                assert cheapest_miss(bad, prices) == 1
                direct += 1
    print('sharp schedules', tests, 'priced moves', plays, 'direct cell minima', direct)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('This checker requires assertions')
    graph_checks()
    finite_checks()
    sharpness_checks()
