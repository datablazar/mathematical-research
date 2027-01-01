"""Equal-length witness. Exact original-cell and all-budget comparisons."""
from fractions import Fraction as F
from itertools import combinations, product

from direct import Table, packing, summ


def witness(d, w, H, *, rowwise=False):
    # Normalised widths are H/(2d). Work here in units of 1/(2d).
    # L_i is then 2, so the shortest nonadjacent return requires 2d-4.
    rows = []
    for i in range(d):
        h = H + i if rowwise else H
        rows.append({i: (h + 2, 2*h + 2), (i + 1) % d: (0, h)})
    for c in range(d):
        h = H - c % 2 if rowwise else H
        rows.append({(c + z) % d: (0, h) for z in range(w)})
    table = Table(d, rows)
    lengths = {hi - lo for _, _, lo, hi in table.cells}
    assert min(lengths) > 0 and (len(lengths) > 1) == rowwise
    assert all(len({hi - lo for lo, hi in row.values()}) == 1 for row in rows)
    return table


def elementary(table):
    # Predict minimal omissions from the elementary draws only. A midpoint
    # drops one endpoint in each of two anchors. A vertex drops one endpoint
    # in its anchor and in every other row carrying the same adjacent pair.
    d = table.d
    idx = {(r, i): j for j, (r, i, _, _) in enumerate(table.cells)}
    def either(r, i):
        return (1 << idx[r, i], 1 << idx[r, (i + 1) % d])
    masks = set()
    for i, j in combinations(range(d), 2):
        masks.update(a | b for a in either(i, i) for b in either(j, j))
    for i in range(d):
        groups = [either(r, i) for r in range(2*d)
                  if (r, i) in idx and (r, (i+1) % d) in idx]
        masks.update(sum(s) for s in product(*groups))
    return masks


def check(d, w, H, rowwise=False):
    t = witness(d, w, H, rowwise=rowwise)
    a = w - 1 if w < d else d
    true = t.frontier()
    # Equality of the entire frontier is stronger than any finite test of
    # nonuniform capacities. It means the upward-closed omission families
    # coincide, hence so do their convex hulls with nonnegative free slack.
    assert true == elementary(t)
    assert len(true) == 2*d*(d-1) + d*2**(a+1)
    value, primal, _ = packing(true, [1] * t.e)
    q = 1 - 1 / value
    assert q == 1 - F(2*a, d*(2*a+w))
    prices = [a if r < d else 1 for r, i, lo, hi in t.cells]
    assert sum(prices) == d * (2*a + w)
    assert all(sum(c for j, c in enumerate(prices) if m >> j & 1) == 2*a
               for m in true)
    assert all(summ(x for m, x in primal.items() if m >> j & 1) == 1
               for j in range(t.e))
    # Nonuniform primal/dual check. A selected cell is pinned to certainty.
    caps = [0] + [1] * (t.e - 1)
    mass = packing(true, caps)[0]
    assert 0 < mass < value
    print('d', d, 'w', w, 'H', F(H, 2*d), 'rowwise' if rowwise else 'common',
          'cells', t.e, 'frontier', len(true), 'Q', q,
          'packing with first cell pinned', mass, flush=True)


def run():
    for d in [3, 4]:
        for w in range(2, d+1):
            check(d, w, 2*d-4)
            check(d, w, 2*d-3)
            check(d, w, 2*d-3, True)
            # At the upper endpoint the candidate loses its extremality
            # for every w>2. Below the lower endpoint a deletion fails.
            if w >= 3:
                over = witness(d, w, 2*d-2)
                assert over.solve()[0] == 1 - F(1, 2*d)
                under = witness(d, w, 2*d-5)
                assert any(under.circuit(c) for c in under.cols)
                print('control d', d, 'w', w, 'too narrow fails locality,',
                      'upper endpoint Q', 1 - F(1, 2*d))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    run()
