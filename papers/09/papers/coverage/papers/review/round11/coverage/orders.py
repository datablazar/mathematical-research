"""Retrospective finite audit of the odd one-extra-triple argument.

Enumerate balanced degree patterns without using the claimed arc structure.
Allow arbitrary incident orders except for the mandatory reversal of parallel
edges. This enlarges the family of possible ordered lists. If the solution
of all saving equations is not strictly positive, any complementary solution
has a zero, a case excluded by the elementary deficit estimate.
"""
from fractions import Fraction as Q
from itertools import permutations, product


def groups(degrees):
    """Enumerate cyclic edge multiplicities from the incident sums alone."""
    matches = []
    for last in range(max(degrees)+1):
        counts = []
        prev = last
        for degree in degrees:
            prev = degree - prev
            counts.append(prev)
        if min(counts) >= 0 and prev == last:
            matches.append(counts)
    assert len(matches) == 1
    ids = iter(range(sum(degrees)//2))
    return [tuple(next(ids) for _ in range(n)) for n in matches[0]]


def local_orders(left, right):
    # Label a parallel family increasingly at the starting endpoint.
    # Its order at the finishing endpoint is forced to be decreasing.
    for order in permutations(left + right):
        if (tuple(e for e in order if e in right) == right
                and tuple(e for e in order if e in left) == left[::-1]):
            yield order


def solve(orders, n):
    # Each edge contributes its own mass and the preceding masses at
    # each end. Eliminate every other row integer-exactly at each pivot.
    rows = [[0]*n + [1] for _ in range(n)]
    for order in orders:
        for j, e in enumerate(order):
            for f in order[:j+1]:
                rows[e][f] += 1
    den = 1
    for j in range(n):
        pivot = rows[j]
        diag = pivot[j]
        assert diag > 0
        for i, r in enumerate(rows):
            if i == j:
                continue
            coef = r[j]
            for k in range(j+1, n+1):
                r[k] = (diag*r[k]-coef*pivot[k])//den
        den = diag
    nums = [r[-1] for r in rows]
    # Check against the original order equations, independently of pivots.
    savings = [0]*n
    for order in orders:
        subtotal = 0
        for e in order:
            subtotal += nums[e]
            savings[e] += subtotal
    assert savings == [den]*n
    return nums, den


def run(d):
    a = Q(1, 2**(d-1))
    gamma = (1+2*a)/(108+72*a)
    assert gamma <= Q(1, 100) < min(Q(1, 12), Q(1, 60), Q(1, 32))
    F = Q(d, 3)+Q(1, 12)
    tested = positive = equality = 0
    best = None
    # Distances 1,...,floor(d/2) cover the unordered pairs of degree-three
    # positions up to rotations and reflections of the position cycle.
    for t in range(1, d//2+1):
        degree = [2 + (i in (0, t)) for i in range(d)]
        bundles = groups(degree)
        choices = [local_orders(bundles[i-1], bundles[i]) for i in range(d)]
        for orders in product(*choices):
            tested += 1
            nums, den = solve(orders, d+1)
            if min(nums) <= 0:
                continue
            positive += 1
            deficit = F-Q(sum(nums), den)
            assert deficit >= gamma, (d, t, orders, deficit)
            if deficit == gamma:
                equality += 1
                assert t == 1
            best = deficit if best is None else min(best, deficit)
    assert best == gamma
    print('d', d, 'orders', tested, 'all positive', positive,
          'minimum deficit', best, 'ties', equality, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O (assertions required).')
    for size in (5, 7, 9, 11, 13):
        run(size)
