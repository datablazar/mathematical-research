"""Exact retrospective check for five columns and at most eleven rows of size <= 3.

No degree pruning or complementarity criterion. Use only the ordered-marks
construction and the Hall tests. All numerators and denominators are integers.
Run with Python 3.11 or newer and assertions enabled.
"""
from fractions import Fraction as Q
from itertools import combinations, product

C = tuple(range(5))
EDGES = tuple((i, (i+s) % 5) for i in C for s in (1, -1))
GOAL = Q(413, 50)


def schedule(edges):
    """Pack vertices and just one switch per triple using fraction-free pivots.

    A column of A represents a possible draw. First limit the occupancy of
    each position to 2, then total charge to each triple to 3. An individual
    charge needs that coordinate, so occupancy implies its separate bound 2.
    """
    n = 5 + len(edges)
    supports = [(i,) for i in C] + list(edges)
    A = [[int(i in pair) for pair in supports] for i in C]
    for j, pair in enumerate(edges):
        A.append([int(i in pair) for i in C] + [
            int((j < t and pair[0] in draw) or (j > t and draw[1] in pair))
            for t, draw in enumerate(edges)])
    caps = [2]*5 + [3]*len(edges)
    # Simplex dictionary with a common denominator. Rows hold basic variable
    # values minus the displayed coefficients times the nonbasic variables.
    # The last row is the objective. Initial basic variables are slacks.
    rows = [row + [cap] for row, cap in zip(A, caps)] + [[-1]*n + [0]]
    basis = list(range(n, 2*n))
    free = list(range(n))
    denom = 1
    while 50*rows[n][-1] < 413*denom:
        entering = [(f, j) for j, f in enumerate(free) if rows[n][j] < 0]
        if not entering:
            break
        _, j = min(entering)  # Bland's tie rules
        i = None
        for k in range(n):
            if rows[k][j] <= 0:
                continue
            if i is None or (rows[k][-1]*rows[i][j], basis[k]) < (
                    rows[i][-1]*rows[k][j], basis[i]):
                i = k
        assert i is not None
        pivot = rows[i]
        scale = pivot[j]
        for k, row in enumerate(rows):
            if k != i:
                c = row[j]
                rows[k] = [(scale*x - c*y)//denom for x, y in zip(row, pivot)]
                rows[k][j] = -c
        pivot[j] = denom
        basis[i], free[j] = free[j], basis[i]
        denom = scale
    law = [0]*n
    for k, b in enumerate(basis):
        if b < n:
            law[b] = rows[k][-1]
    # Independent certificate test. Ignore pivot history, objective and A.
    # Explicitly aggregate draws on both endpoints of every adjacent pair.
    assert min(law) >= 0 and denom > 0
    for i in C:
        assert law[i]+sum(m for e, m in zip(edges, law[5:]) if i in e) <= 2*denom
    for j, (a, b) in enumerate(edges):
        load = [law[a], law[b]]
        for t, mass in enumerate(law[5:]):
            if t == j:
                continue
            charged = edges[t] if t > j else edges[t][1:]
            if a in charged:
                load[0] += mass
            if t < j and b in charged:
                load[1] += mass
        assert max(load) <= 2*denom and sum(load) <= 3*denom
    assert 50*sum(law) >= 413*denom, (edges, Q(sum(law), denom))
    return law, denom


def prices():
    """Attainment. Check *all* moves, including those at initial rows."""
    # Six oriented triples, with two on 0 -> 1. Solve the cyclic
    # recurrence T_i + n_i/(1+n_i) T_(i-1) = n_i/(1+n_i).
    n = [2, 1, 1, 1, 1]
    a, b = Q(1), Q(0)
    for size in n:
        f = Q(size, size+1)
        a, b = -f*a, f*(1-b)
    v = b/(1-a)
    prices = []
    for size in n:
        v = Q(size, size+1)*(1-v)
        prices.append(v/size)
    assert v == b/(1-a)
    jobs = sorted((j*prices[i], i) for i in C for j in range(1, n[i]+1))
    triples = [(i, (i+1)%5) for _, i in jobs]
    pairs = [(i,) for i in C] + triples
    weights = prices + [prices[i] for _, i in jobs]
    assert sum((len(pair)+1)*w for pair, w in zip(pairs, weights)) == GOAL

    def cost(pos, before, split):
        return sum(w for j, (pair, w) in enumerate(zip(pairs, weights))
                   if (j < split and pair[0] in before) or
                   (j > split and pos in pair))

    costs = [cost(i, (), -1) for i in C]
    costs += [cost(None, p, len(pairs)) for p in combinations(C, 2)]
    costs += [cost(k, (pair[0], k), j) for j, pair in enumerate(pairs)
              for k in C if k != pair[0]]
    assert len(costs) == 59 and min(costs) == 1
    law, denom = schedule(triples)
    assert Q(sum(law), denom) == GOAL
    print('attaining triples', triples)
    assert all((50*w).denominator == 1 for w in weights)
    print('prices per cell in each row, units of 1/50', [int(50*w) for w in weights])
    print('moves priced', len(costs), 'minimum price', min(costs), 'total', GOAL)
    print('law numerators (vertices then switches)', law, 'sum', sum(law))
    print('increasing the target would violate the price bound')
    print('using vertices alone caps mass at 15/2 in this example')
    assert set(triples) >= {(i, (i+1)%5) for i in C}
    assert Q(15, 2) < GOAL


def run():
    prices()
    count = 0
    for s in range(7):
        # A rotation and, if needed, a reflection send the first directed
        # position pair to (0,1). This only renames coordinates and charges.
        lists = (((0, 1),) + rest for rest in product(EDGES, repeat=s-1)) if s else [()]
        representatives = 0
        for edges in lists:
            schedule(edges)
            representatives += 1
        assert representatives == 10**max(0, s-1)
        count += representatives
        print('s', s, 'checked', representatives, 'represented', 10**s, flush=True)
    print('total', count, 'representatives for', sum(10**s for s in range(7)), 'lists')
    print('coverage', 1-1/GOAL, 'denominator gain', GOAL-Q(33, 4))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O (assertions required).')
    run()
