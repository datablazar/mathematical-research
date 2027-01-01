"""Both signs of the odd residue and the distinction between bounds and optima."""
from fractions import Fraction as F
from itertools import combinations

from direct import triple_example


def orbit(d, p, sign, selected):
    # Unroll the affine maps T_i=n_i/(n_i+1)*(1-T_prev) around the cycle.
    # Solve for the initial value as a fixed point in exact arithmetic.
    n = [p + sign * (i in selected) for i in range(d)]
    a, b = F(1), F(0)
    for j in n:
        slope = F(j, j + 1)
        a, b = -slope * a, slope * (1 - b)
    t = b / (1 - a)
    totals = []
    for j in n:
        t = F(j, j + 1) * (1 - t)
        totals.append(t)
    assert t == b / (1 - a)
    assert all(F(min(n), 2 * (min(n) + 1)) <= s <= F(1, 2) for s in totals)
    return n, totals


def check(d, p, sign, selected, direct=False):
    h = len(selected)
    m = d * p + sign * h
    q, r = divmod(2 * m, d)
    assert d % 2 and 0 < 2 * h < d and q >= 2 and r
    k = p + sign
    b = F(1, 2 * p + 1)
    floor = ((d - r) * F(q, q + 1) + r * F(q + 1, q + 2)) / 2
    assert floor == d * p * b + sign * h * b / (p + k + 1)
    gamma = F(1, 4 * (q + 1)**2 * (q + 2)**2)
    lower = h * b**2 * (1 / (k + F(d*d, 2)) - F(1, p + k + 1))
    upper = h * b**2 * ((1 + F(d, min(p, k))) / k - F(1, p + k + 1))
    n, totals = orbit(d, p, sign, selected)
    corr = floor - sum(totals)
    assert max(gamma, lower) <= corr <= upper
    assert (lower > 2 * gamma) == (2 * (p + 1) > d * d)
    assert lower <= 0 or lower > 2 * gamma
    if direct:
        jobs = sorted((F(j, n[i]) * s, i, (i + 1) % d) for i, s in enumerate(totals)
                      for j in range(1, n[i] + 1))
        t = triple_example(d, [(i, j) for _, i, j in jobs])
        actual, count = t.solve()
        # Here we audit two inequalities. This test neither needs nor
        # claims that the example is worst over all patterns.
        assert 1 - 1 / (2 * d - floor + max(lower, gamma)) <= actual
        assert actual <= 1 - 1 / (2 * d - floor + corr)
        print('d', d, 'm', m, 'residue', sign * h, 'cells', t.e,
              'frontier', count, 'example Q', actual,
              'example denominator gain', 1 / (1 - actual) - 2 * d + floor,
              'price bound', corr, flush=True)
    return (2 * p + 1)**3 * lower / h, (2 * p + 1)**3 * upper / h


def run():
    tested = 0
    for d in [5, 7, 9]:
        for h in range(1, (d + 1) // 2):
            for sign in [-1, 1]:
                for p in [1, 2, 3, 12, 13, 25, 41, 1000000]:
                    if p + sign < 1:
                        continue
                    for selected in combinations(range(d), h):
                        lo, hi = check(d, p, sign, selected)
                        tested += 1
                        if p == 1000000:
                            assert F(9999, 10000) < lo < 1 < hi < F(10001, 10000)
    print('finite two-sided envelope tests', tested, flush=True)
    for p, sign in [(1, 1), (2, -1)]:
        for selected in [(0,), (0, 1), (0, 2)]:
            check(5, p, sign, selected, direct=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    run()
