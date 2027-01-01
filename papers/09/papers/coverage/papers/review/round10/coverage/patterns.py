"""Pattern, universal-budget, strict-boundary and deletion controls."""
from fractions import Fraction as F
from itertools import combinations, product

from direct import Table, packing, pair, scaled_row, schedule


def ordered(d, observed, marks):
    b = (d - 1)**2 + 1
    D = d * (d - 1) * b**len(observed)
    return Table(d, [scaled_row(d, obs, c, D, b**j)
                     for j, (obs, c) in enumerate(zip(observed, marks))])


def pairs(table):
    index = {(r, i): 1 << j for j, (r, i, *_) in enumerate(table.cells)}
    out = {}
    for r, i in product(range(table.n), range(table.d)):
        try:
            out[r, i] = index[r, i] | index[r, (i + 1) % table.d]
        except KeyError:
            pass
    return out


def move_frontier(table, marks, switches=True):
    # Expand the proposed independent endpoint choices exactly.
    p = pairs(table)
    rows = range(table.n)
    vertices = [[(r, i) for r in rows] for i in range(table.d)]
    mids = [[(r, c) for r, c in enumerate(marks) if c in ab]
            for ab in combinations(range(table.d), 2)]
    flips = [[(r, c) for r, c in enumerate(marks) if r < j and c in (i, k)]
             + [(r, k) for r in rows if r > j]
             for j, i in enumerate(marks) for k in range(table.d) if i != k]
    found = set()
    for move in vertices + mids + (flips if switches else []):
        chosen = [p[item] for item in move if item in p]
        possible = {0}
        for ch in chosen:
            low = ch & -ch
            possible = {mask | e for mask in possible for e in [low, ch ^ low]}
        found.update(possible)
    return {m for m in found if not any(s != m and s & m == s for s in found)}


def check_pattern(d, observed, marks):
    t = ordered(d, observed, marks)
    frontier = t.frontier()
    assert frontier == move_frontier(t, marks)
    p = pairs(t)
    positions = set(range(d))
    second_only = 0
    # Exhaust all retained sets in these small tables using the original
    # bounds, independently of the circuit-separation routine.
    for omit in range(1 << t.e):
        have = set()
        second = False
        for j, c in enumerate(marks):
            present = {k for k in positions if (j, k) in p and not p[j, k] & omit}
            if any(positions <= have | {k} for k in present):
                second = True
            if c in present:
                have.add(c)
        first = have == positions
        second_only += int(second and not first)
        bad = bool(t.circuit(omit))
        assert bad == (first or second)
        assert bad != any(mask & omit == mask for mask in frontier)
    return 1 << t.e, second_only


def patterns():
    count = sets = via_second = 0
    for d, observed in [
        (3, [pair(3, j) for j in range(3)] + [set(range(3))]),
        (4, [pair(4, j) for j in range(4)]),
    ]:
        for marks in product(range(d), repeat=len(observed)):
            tested, only = check_pattern(d, observed, marks)
            sets += tested
            via_second += only
            count += 1
    for d, observed, marks in [
        (3, [set(), {0}, {0, 1, 2}, {1, 2}, {0, 2}, {0, 1}], [1, 0, 0, 1, 2, 0]),
        (4, [pair(4, j) for j in range(4)] + [{0, 1, 2}, {1, 2, 3}],
         [0, 1, 2, 3, 0, 2]),
        (5, [pair(5, j) for j in range(5)] + [{0, 1, 4}], [0, 1, 2, 3, 4, 0])
    ]:
        tested, only = check_pattern(d, observed, marks)
        sets += tested
        via_second += only
        count += 1
    assert via_second > 0
    print('ordered tables', count, 'all omission sets', sets,
          'forbidden only by second rule', via_second)

    # A last row with an absent mark supplies the exceptional pair.
    obs = [pair(4, i) for i in range(4)]
    marks = [0, 1, 2, 0]
    last = ordered(4, obs, marks)
    first = ordered(4, obs[-1:] + obs[:-1], marks[-1:] + marks[:-1])
    assert last.solve()[0] == F(7, 8) and first.solve()[0] == 1
    print('control: absent mark last vs first', last.solve()[0], first.solve()[0])
    # Same pattern, all eight miss budgets 1/9. The first order satisfies
    # them all and the last order refutes universality.
    assert packing(last.frontier(), [F(1, 9)] * 8)[0] == F(8, 9)
    # Pin one cell to certainty, with only the other seven funding a miss.
    exact = [0] + [F(1, 7)] * 7
    less = [0] + [F(1, 7)] * 6 + [F(1, 8)]
    assert packing(last.frontier(), exact)[0] == 1
    assert packing(last.frontier(), less)[0] == F(55, 56)
    print('nonuniform total available with pinned cell', 1, 'vs', F(55, 56))

    # With four initial/letter rows and different nonuniform capacities,
    # test whether dropping all switches is safe. For an exact witness,
    # the move frontier and the true frontier must always agree.
    obs = [pair(3, j) for j in range(3)] + [set(range(3))] * 2
    marks = [0, 1, 2, 0, 1]
    t = ordered(3, obs, marks)
    true = t.frontier()
    assert true == move_frontier(t, marks)
    restricted = move_frontier(t, marks, switches=False)
    caps = [0] + [1] * (t.e - 1)
    total = packing(true, caps)[0]
    limited = packing(restricted, caps)[0]
    assert total > limited > 0
    print('control: nonuniform packing with one cell pinned',
          total, 'without switches', limited)


def controls():
    # Integer-scaled six-cell discrepancy 6, closed radius 1 is critical.
    means = [{0: 0, 1: 0}, {1: 0, 2: 0}, {0: 6, 2: 0}]
    def thicken(radius):
        return [{i: (x - radius, x + radius) for i, x in row.items()}
                for row in means]
    actual = [Table(3, thicken(e)).solve()[0]
              for e in (0, F(999, 1000), 1, F(1001, 1000))]
    assert actual == [F(5, 6)] * 2 + [1, 1]
    print('control: closed critical radius', *(str(x) for x in actual))
    bad = Table(3, thicken(0) + [{0: (1, 1), 1: (0, 0)}])
    assert bad.circuit(bad.cols[2]).bit_count() == 4
    assert bad.solve(local=False)[0] == F(3, 4) < F(7, 9)
    print('control: invalid deletion gives', bad.solve(local=False)[0], '< 7/9')
    # Feasible: empty observations, disconnected rows, and missing column.
    for t in (Table(3, []), Table(3, [{}, {0: (0, 0)}]),
              Table(4, thicken(1))):
        assert t.solve() == (1, 1)
    # Repetition changes raw size, but not the effective-row count.
    repeated = thicken(0) + [thicken(0)[0]] * 4 + [{2: (-4, 8)}, {}]
    assert Table(3, repeated).solve()[0] == F(5, 6)
    print('empty, disconnected, missing column, duplicate supports checked')
    # Hold effective count r=6 fixed and vary which of the three anchors
    # are realised by complete rows. Every k from 0 through 3 appears.
    for mask in range(8):
        t = schedule(3, [(range(3), i) for i in [0, 1, 0]],
                     [i for i in range(3) if mask >> i & 1])
        assert t.solve()[0] == F(16, 21)
    print('r=6 all eight complete-anchor subsets give 16/21')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    patterns()
    controls()
