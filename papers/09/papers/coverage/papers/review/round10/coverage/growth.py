"""Independent continuous check of the three-counter bound through 13 steps.

Represent a final minimum by a lower envelope min_p p.x. Work backwards
through every labelled choice of updated coordinates. For each envelope,
a convex combination of at most two forms with coefficients <= P_m/2
gives an upper certificate over the *entire* nonnegative simplex sum(x)=2.
No grid or sorted-triple inequalities from the manuscript are used.
"""
from fractions import Fraction as F
from itertools import permutations, combinations

PERMS = tuple(permutations(range(3)))


def canonical(points):
    # Dominated forms cannot lower a pointwise minimum on nonnegative x.
    keep = []
    for a, b, c in sorted(points):
        if not any(y <= b and z <= c for _, y, z in keep):
            keep.append((a, b, c))
    # Simultaneous coordinate relabelling preserves the objective and the
    # three options for the next backward step.
    return min(tuple(sorted((p[i], p[j], p[k]) for p in keep))
               for i, j, k in PERMS)


def prepend(points, i):
    # Full legal updates dominate partial updates coordinatewise, and all
    # following full update maps are monotone. Substitute x_i+min(x_j,x_k)
    # into every form. Nonnegative coefficients allow distribution of min.
    out = set()
    for p in points:
        for j in range(3):
            if i != j:
                q = list(p)
                q[j] += p[i]
                out.add(tuple(q))
    return canonical(out)


def pair_cert(p, q, limit):
    low, high = F(0), F(1)
    for x, y in zip(p, q):
        if x > y:
            high = min(high, (limit - y) / (x - y))
        if y > x:
            low = max(low, (limit - y) / (x - y))
        if x == y and x > limit:
            return False
    if low > high:
        return False
    assert 0 <= low <= 1
    assert all(low * x + (1 - low) * y <= limit for x, y in zip(p, q))
    return True


def check():
    pad = [None, None, None, 1, 2, 2, 3]
    states = {((0, 0, 1), (0, 1, 0), (1, 0, 0))}
    for m in range(1, 14):
        states = {prepend(p, i) for p in states for i in range(3)}
        if m < 3:
            continue
        if m == 3:
            # Premature extrapolation P3 = P6 - P4 = 1 is false.
            result = max(min(F(2, 3) * sum(p) for p in st) for st in states)
            assert result == F(4, 3) > pad[m]
            print('control: m=3, equal starts attain', result, '> 1')
            continue
        if m >= 7:
            pad.append(pad[m - 2] + pad[m - 3])
        limit = F(pad[m], 2)
        need_pair = 0
        for st in states:
            if any(max(p) <= limit for p in st):
                continue
            need_pair += 1
            assert any(pair_cert(p, q, limit) for p, q in combinations(st, 2)), st
        # An actual legal trajectory from a permutation of (0,1,1) attains
        # the claimed optimum. The relabelling made the starting order free.
        attainable = max(min(sum(p) - p[i] for p in st)
                         for st in states for i in range(3))
        assert attainable == pad[m]
        print('m', m, 'labelled', 3**m, 'envelopes', len(states),
              'using pairs', need_pair, 'sharp minimum', attainable, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    check()
