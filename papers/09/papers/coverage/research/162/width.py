"""Original-interval verification of the six-row example. Python 3.11+."""
from fractions import Fraction as F
from itertools import product
from math import lcm


def rows(t):
    # Start with column 0, then rotate each row.
    anchors = [(F(1, 3), F(5, 6)), (-F(1, 2), 0), None]
    complete = [(0, F(1, 2)-2*t), (-F(1, 3)+t, F(1, 6)-t),
                (-F(1, 6)-t, F(1, 3))]
    return [r[i:]+r[:i] for r in (anchors, complete) for i in range(3)]


def verify(t):
    table = rows(t)
    cells = [(i, j, lo, hi) for i, row in enumerate(table)
             for j, entry in enumerate(row) if entry for lo, hi in [entry]]
    lengths = [hi-lo for _, _, lo, hi in cells]
    assert min(lengths) >= F(1, 3) and max(lengths)-min(lengths) == 3*t
    # Use exact integer column constraints from retained cells. With three
    # columns the only obstructions are the three 2-cycles and two 3-cycles.
    unit = lcm(*(a.denominator for *_, l, h in cells for a in (l, h)))
    arcs = [(1 << i | 1 << j, (b-a) % 3 == 1, a, int(unit*(l-h)))
            for i, (r, a, l, _) in enumerate(cells)
            for j, (s, b, _, h) in enumerate(cells) if r == s and a != b]

    def feasible(mask):
        weights = [[-10*unit]*3 for _ in range(2)]
        for pair, forward, a, w in arcs:
            if mask & pair == pair:
                weights[forward][a] = max(weights[forward][a], w)
        back, ahead = weights
        return max(sum(ahead), sum(back), *(ahead[i]+back[(i+1)%3] for i in range(3))) <= 0

    for col in range(3):
        assert feasible(sum(1 << i for i, (_, j, *_) in enumerate(cells) if j != col))
    prices = [((2 if t else 1) if r < 3 else int(t != 0)) for r, *_ in cells]
    masks = [mask for mask in range(1 << len(cells)) if feasible(mask)]
    best = max(sum(p for i, p in enumerate(prices) if mask >> i & 1) for mask in masks)
    assert F(best, sum(prices)) == (F(16, 21) if t else F(5, 6))
    # Test each proposed draw against the translated intervals themselves.
    # Every subset of cells in a row has to pay for all conflicts within it.
    draws = [([1, 0, 0], 4), ([F(2, 3), F(1, 3), 0], 3)] if t else [
             ([1, 0, 0], 2)]
    mass, budget = (21, 5) if t else (6, 1)
    assert 3*sum(m for _, m in draws) == mass
    for row in table:
        for bits in range(1, 8):
            idx = [i for i, val in enumerate(row) if val and bits >> i & 1]
            if not idx:
                continue
            cost = 0
            for (v, weight), rot in product(draws, range(3)):
                delta = v[rot:]+v[:rot]
                y = [0, F(1, 3)-delta[0], F(2, 3)-sum(delta[:2])]
                if max(row[i][0]+y[i] for i in idx) > min(row[i][1]+y[i] for i in idx):
                    cost += weight
            assert cost <= len(idx)*budget
    print(f"t={t}: {len(masks)} feasible masks of 32768, price bound {best}/{sum(prices)}, allocation passes")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for t in (F(0), F(1, 12), F(1, 100), F(1, 10**9)):
        verify(t)
