"""Independent closed-box tests for the Pearson examples. Standard library only.

The endpoint checks use full continuous boxes. The grouping check uses raw moments.
No sorting, support restriction, stationary point search or endpoint code.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def scatter(points):
    xx = xy = yy = 0
    for (x, y), (a, b) in combinations(points, 2):
        xx += (x - a) ** 2
        yy += (y - b) ** 2
        xy += (x - a) * (y - b)
    return xx, xy, yy


def split(block, axis, direct=False):
    """Apply one tensor transform using common integer scaling within each output."""
    d = 3**axis
    left = list(block)
    right = [] if direct else list(block)
    for lo in range(0, len(block), 3 * d):
        for i in range(lo, lo + d):
            a, b, c = block[i], block[i + d], block[i + 2 * d]
            if direct:  # sample values at 0, 1/2, 1 to twice Bernstein coefficients
                left[i], left[i + d], left[i + 2 * d] = 2 * a, 4 * b - a - c, 2 * c
            else:  # de Casteljau bisection, multiply every coefficient by four
                m = a + 2 * b + c
                left[i], left[i + d], left[i + 2 * d] = 4 * a, 2 * (a + b), m
                right[i], right[i + d], right[i + 2 * d] = m, 2 * (b + c), 4 * c
    return left, right


def certify(known, boxes, square, sense, sign=1):
    """'upper' proves r <= sqrt(square); 'negative' proves r <= -sqrt(square).

    'sign' reflects the ordinate first. For upper, a nonpositive numerator
    already suffices. For negative we require a nonpositive numerator AND
    the reverse square inequality. Numerator and polynomial have degree
    at most two in each variable. Bernstein basis functions are nonnegative
    and sum to one on a cube.
    """
    assert sense in ("upper", "negative") and square >= 0
    axes = [side for box in boxes for side in box]
    d = len(axes)
    asc = [(2 * l, l + h, 2 * h) for l, h in axes]
    assert all(isinstance(x, int) for row in asc for x in row)
    numerators, slack = [], []
    for row in product(*asc):
        a, b, c = scatter(
            [(2 * x, 2 * y) for x, y in known] + list(zip(row[::2], row[1::2]))
        )
        assert a * c > 0
        numerators.append(sign * b)
        margin = square.numerator * a * c - square.denominator * b * b
        slack.append(margin if sense == "upper" else -margin)
    for i in range(d):
        numerators, _ = split(numerators, i, direct=True)
        slack, _ = split(slack, i, direct=True)
    todo = [(numerators, slack, 0)]
    leaves = depth = 0
    while todo:
        b, poly, level = todo.pop()
        nonpos, valid = max(b) <= 0, min(poly) >= 0
        if (nonpos or valid) if sense == "upper" else (nonpos and valid):
            leaves += 1
            depth = max(depth, level)
            continue
        if level >= 120 or leaves > 50000:
            raise ValueError("inconclusive")
        todo.extend(
            (u, v, level + 1)
            for u, v in zip(split(b, level % d), split(poly, level % d))
        )
    return leaves, depth


def q4():
    # Polynomial enclosure first. Lower witness is checked independently below.
    old = [(-1, -1), (0, -1), (1, 1)]
    boxes = [((-1, 2), (-2, 1))] * 2
    gap = Q(1, 10**10)
    # Use pure integer bisection for a 10^-10 upper bracket on the larger root.
    lo, hi = Q(4, 5), Q(1)
    while hi - lo >= gap:
        m = (hi + lo) / 2
        if 44 * m * m - 40 * m + 1 >= 0:
            hi = m
        else:
            lo = m
    print("quartic upper", hi, certify(old, boxes, hi, "upper"))
    # Rounded feasible witness, contained strictly inside the same bracket.
    u, v = Q(12867962264, 10**10), -Q(16084952830, 10**10)
    a, b, c = scatter(old + [(-1, v), (u, 1)])
    assert -1 <= u <= 2 and -2 <= v <= 1 and b > 0 and lo < Q(b * b, a * c) < hi
    a, b, c = scatter(old + [(-1, 1), (2, -2)])
    assert b < 0 and Q(b * b, a * c) == Q(169, 1224)
    print("quartic lower", certify(old, boxes, Q(169, 1224), "upper", -1))
    # A bound below an explicit witness must fail.
    try:
        certify(old, boxes, Q(4, 5), "upper")
    except ValueError:
        pass
    else:
        raise AssertionError("invalid ceiling accepted")


def negative():
    old = [(-2, 2), (-2, 2), (-2, 3), (-1, 3), (-1, 3)]
    boxes = [((0, 1), (0, 1))] * 3
    print("negative maximum", certify(old, boxes, Q(47, 71) ** 2, "negative"))
    hits = 0
    for rows in product(list(product((0, 1), repeat=2)), repeat=3):
        a, b, c = scatter(old + list(rows))
        if b < 0 and Q(b * b, a * c) == Q(47, 71) ** 2:
            assert sorted(rows) == [(0, 0), (0, 1), (1, 1)]
            hits += 1
        else:
            assert b <= -32 and Q(b * b, a * c) >= Q(4, 9)
    assert hits == 6


def split_group():
    old = [(1, 1), (-1, -1)] * 4 + [(1, -1), (-1, 1)] * 2
    a, b, c = scatter(old + [(Q(-1, 2), Q(-1, 2)), (Q(1, 2), Q(1, 2))] * 2)
    assert b > 0 and Q(b * b, a * c) == Q(5, 13) ** 2
    # Exact comparison with the tied relaxation using separate raw moment errors.
    e = Q(1, 10000)
    # Outer perturbations change raw xy, xx, yy by <=12*(2e+e^2).
    # The centring term changes by <=(2*2*12e+(12e)^2)/16.
    cost = 12 * (2 * e + e * e) + (48 * e + 144 * e * e) / 16
    assert cost < Q(1, 100) and (4 + cost + Q(3, 4)) / (12 - cost + Q(3, 4)) < Q(
        3, 8
    ) < Q(5, 13)
    print("split witness and tied ceiling", cost)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    q4()
    negative()
    split_group()
