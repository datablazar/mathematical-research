"""Round 10 interval audit, standalone. Run with python3 -B direct.py.

No manuscript helpers, packaged assignments, LP solvers or stored answers.
Inputs are explicit endpoints or generated from formulas in the report.
The oracle finds actual inconsistent circuits on row and column vertices.
Arithmetic uses integers and fractions throughout. Assertions are essential.
"""
from fractions import Fraction as F


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def summ(values):
    return sum(values, F(0))


def inner(row, coeff):
    return summ(x * y for x, y in zip(row, coeff) if x and y)


def packing(columns, capacities):
    """Maximise total nonnegative mass with specified component capacities.

    Each column is a mask of missed cells. Return primal and dual witnesses.
    The inverse of the current basis is kept exactly. Break any cycling by
    switching to Bland's rule. Additional columns are unit slack variables.
    """
    n = len(capacities)
    masks = tuple(sorted(columns))
    assert masks and masks[0] and all(x >= 0 for x in capacities)
    rhs = list(map(F, capacities))
    support = [tuple(bits(mask)) for mask in masks] + [(i,) for i in range(n)]
    price = [1] * len(masks) + [0] * n
    basis = list(range(len(masks), len(masks) + n))
    inv = [[F(i == j) for j in range(n)] for i in range(n)]
    seen = set()
    bland = False
    while True:
        if tuple(basis) in seen:
            assert not bland
            bland, seen = True, set()
        seen.add(tuple(basis))
        dual = [summ(row[j] for i, row in enumerate(inv) if price[basis[i]])
                for j in range(n)]
        entering = None
        best = F(0)
        for j, cells in enumerate(support):
            reduced = price[j] - summ(dual[e] for e in cells)
            if reduced > best:
                entering, best = j, reduced
                if bland:
                    break
        if entering is None:
            break
        column = [summ(row[e] for e in support[entering]) for row in inv]
        _, _, i = min((rhs[i] / t, basis[i], i)
                      for i, t in enumerate(column) if t > 0)
        pivot = column[i]
        inv[i] = [c / pivot for c in inv[i]]
        rhs[i] /= pivot
        for j, t in enumerate(column):
            if j == i or not t:
                continue
            inv[j] = [a - t * b for a, b in zip(inv[j], inv[i])]
            rhs[j] -= t * rhs[i]
        basis[i] = entering
    primal = {masks[j]: rhs[i] for i, j in enumerate(basis)
              if j < len(masks) and rhs[i]}
    # Verify from scratch, ignoring pivot data. These certificates suffice
    # for all supersets of the minimal omissions, since prices are positive
    # or zero and deleting more constraints cannot increase covered weight.
    assert all(x >= 0 for x in dual + list(primal.values()))
    assert all(summ(x for mask, x in primal.items() if mask >> i & 1) <= b
               for i, b in enumerate(capacities))
    assert all(summ(dual[e] for e in bits(mask)) >= 1 for mask in masks)
    total = summ(primal.values())
    assert total == inner(dual, capacities)
    return total, primal, dual


class Table:
    def __init__(self, d, rows):
        self.d = d
        self.n = len(rows)
        self.cells = [(r, i, *row[i]) for r, row in enumerate(rows)
                      for i in sorted(row)]
        self.e = len(self.cells)
        self.arcs = []
        self.cols = [0] * d
        for j, (r, i, lo, hi) in enumerate(self.cells):
            assert lo <= hi
            # x_r - y_i <= hi and y_i - x_r <= -lo.
            self.arcs.append(((i, d + r, hi), (d + r, i, -lo)))
            self.cols[i] |= 1 << j
        self.all = (1 << self.e) - 1

    def circuit(self, omitted):
        """Return a negative circuit or zero, directly checking the potential."""
        size = self.d + self.n
        dist = [0] * size
        prev = [None] * size
        arcs = [(a, b, w, j) for j in bits(self.all ^ omitted)
                for a, b, w in self.arcs[j]]
        for _ in range(size):
            updated = None
            for a, b, w, j in arcs:
                if dist[b] > dist[a] + w:
                    dist[b] = dist[a] + w
                    prev[b] = (a, w, j)
                    updated = b
            if updated is None:
                for j in bits(self.all ^ omitted):
                    r, i, lo, hi = self.cells[j]
                    assert lo <= dist[self.d + r] - dist[i] <= hi
                return 0
        x = updated
        for _ in range(size):
            x = prev[x][0]
        start = x
        cells = weight = 0
        while True:
            x, w, j = prev[x]
            assert not (cells >> j & 1)
            cells |= 1 << j
            weight += w
            if x == start:
                break
        assert weight < 0 and not cells & omitted
        return cells

    def frontier(self, local=True):
        """Solve circuit hitting by successive separation on the raw graph.

        Keep all minimal omission sets hitting circuits already found. A new
        circuit leaves its existing hitters valid and extends every nonhitter
        by one circuit cell. The latter are minimal unless they contain an
        old hitter. At termination all candidates actually fit, so they are
        exactly the minimal omission sets for the original table.
        """
        if local:
            assert all(not self.circuit(col) for col in self.cols)
        answers = {0}
        validated = set()
        while pending := answers - validated:
            omit = min(pending, key=lambda m: (m.bit_count(), m))
            bad = self.circuit(omit)
            if not bad:
                validated.add(omit)
                continue
            if local:
                assert bad.bit_count() == 2 * self.d
                assert all((bad & c).bit_count() == 2 for c in self.cols)
            old = {a for a in answers if a & bad}
            new = set()
            for j in bits(bad):
                bit = 1 << j
                blockers = [a ^ bit for a in old if a & bad == bit]
                for a in answers - old:
                    if not any(b & a == b for b in blockers):
                        new.add(a | bit)
            answers = old | new
        assert answers == validated
        for a in answers:
            assert all(self.circuit(a ^ (1 << j)) for j in bits(a))
        return answers

    def solve(self, local=True):
        masks = self.frontier(local)
        if 0 in masks:
            return F(1), len(masks)
        total, primal, _ = packing(masks, [1] * self.e)
        assert all(not self.circuit(mask) for mask in primal)
        return 1 - 1 / total, len(masks)


def pair(d, i):
    return {i, (i + 1) % d}


def scaled_row(d, observed, c, D, step):
    """Rotate a row with smallest slack (d-1)*step/D into place.

    The first two intervals have width (d-2)*step and the others have
    width D-2*step, all in integer units. Translation by a row constant
    has been suppressed. No move, cycle or conflict data are used here.
    """
    assert D % d == 0 and 0 < step * (d - 1) < D
    row = {}
    for i in observed:
        z = (i - c) % d
        left = z * (step - D // d)
        width = (d - 2) * step if z < 2 else D - 2 * step
        row[i] = left, left + width
    return row


def initial(d, i, D, complete=False):
    row = {j: (-D, 2 * D) for j in range(d)} if complete else {}
    row.update({i: (D // d, 2 * D), (i + 1) % d: (-D, 0)})
    return row


def schedule(d, extras, full_anchors=()):
    base = (d - 1) ** 2 + 1
    D = d * (d - 1) * base ** len(extras)
    rows = [initial(d, i, D, i in full_anchors) for i in range(d)]
    for j, (obs, c) in enumerate(extras):
        rows.append(scaled_row(d, obs, c, D, base ** j))
    return Table(d, rows)


def scale_example(d, w, levels):
    base = (d - 1) ** 2 + 1
    D = d * (d - 1) * base ** levels
    rows = [initial(d, i, D) for i in range(d)]
    for level in range(levels):
        for c in range(d):
            obs = {(c + j) % d for j in range(w)}
            rows.append(scaled_row(d, obs, c, D, base ** level))
    a = d if d == w else w - 1
    z = sum((a - 1) ** j for j in range(levels))
    h = 1 + (a - 2) * z
    return Table(d, rows), 1 - F(a * z + h, d * (w * z + 2 * h))


def triple_example(d, edges):
    extras = [(pair(d, i) | pair(d, j), i) for i, j in edges]
    assert all(len(obs) == 3 for obs, _ in extras)
    return schedule(d, extras)


def test_named():
    for d, w, levels in [(3, 2, 0), (3, 3, 1), (3, 3, 2),
                         (4, 3, 1), (4, 4, 1), (5, 3, 1)]:
        t, expected = scale_example(d, w, levels)
        actual, sets = t.solve()
        assert actual == expected
        print('scales', d, w, levels, 'cells', t.e, 'frontier', sets, 'Q', actual,
              flush=True)
    for d, edges, expected in [
        (4, [(0, 1)], F(13, 15)),
        (4, [(0, 1), (2, 3)], F(6, 7)),
        (4, [(0, 1), (1, 0), (2, 3)], F(35, 41)),
        (5, [(0, 1), (2, 3)], F(8, 9)),
        (5, [(1, 2), (0, 1), (3, 4)], F(31, 35)),
        (5, [(1, 2), (3, 4), (2, 3), (0, 1)], F(121, 137)),
        (5, [(j, (j + 1) % 5) for j in range(5)], F(22, 25)),
    ]:
        t = triple_example(d, edges)
        actual, sets = t.solve()
        assert actual == expected, (actual, expected)
        print('triples', d, len(edges), 'cells', t.e, 'frontier', sets,
              'Q', actual, flush=True)
    for word, expected in [('', F(5, 6)), ('1', F(7, 9)), ('12', F(7, 9)),
                           ('121', F(16, 21)), ('3211', F(3, 4)),
                           ('13211', F(3, 4)), ('213211', F(29, 39))]:
        t = schedule(3, [(range(3), int(i) - 1) for i in word])
        actual, sets = t.solve()
        assert actual == expected, (word, actual, expected)
        print('three', word or '-', 'cells', t.e, 'frontier', sets, 'Q',
              actual, flush=True)
    # My first reconstruction inadvertently put a 1/2 label before a 1/3.
    # Retain it as an exact negative control for the ordering hypothesis.
    wrong = triple_example(4, [(0, 1), (2, 3), (1, 0)])
    q, _ = wrong.solve()
    assert q == F(6, 7) > F(35, 41)
    print('control: swapped order at d=4 m=3 gives', q, '> 35/41')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    test_named()
