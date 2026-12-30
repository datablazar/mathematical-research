"""Finite rational checks for matching subsequences and tail comparisons.

The artificial limits B=1 and A=0 or A=2 keep every computation exact.
They test the inequalities only. They cannot test noncomputability,
nonspeedability or the existence of a match for arbitrary programs.
"""
import json
from fractions import Fraction as Q


def theta(x):
    return x / (1 + abs(x))


def reference(i):
    # The second reference ratio is unbounded in both directions.
    tail = Q(1, 2**i)
    return (-tail, (-1)**i * 2**(i // 2) * tail), 1 - tail


def replacement(i, m):
    u, v = reference(i)
    tail = 1 - v
    if i % 3 == 0 and i >= m:
        delta = (-1)**(i + m) * tail / 2**(i - m)
        return (u[0] + delta, u[1] - delta), v + delta
    # Interleave positive and negative denominator errors.
    return (u[0] + 2 * tail, u[1]), v + (2 * tail if i % 3 == 2 else 0)


def discrepancy(i, columns):
    u, v = reference(i)
    return max(max(abs(a - b) for a, b in zip((*u, v), (*w, z)))
               for w, z in (replacement(i, m) for m in range(1, columns + 1)))


def matching():
    previous = comparisons = 0
    for j in range(1, 25):
        eps = Q(1, 2**j)
        # Simulate a dovetailed strict test using successively better
        # lower estimates of B. No upper estimate enters the search.
        for stage in range(previous + 1, 100):
            lower = 1 - Q(1, 2**stage)
            match = next((i for i in range(previous + 1, stage + 1)
                          if discrepancy(i, j) < eps * (lower - reference(i)[1])), None)
            if match is not None:
                break
        assert match is not None and match > previous
        previous = match
        u, v = reference(match)
        for m in range(1, j + 1):
            w, z = replacement(match, m)
            assert z < 1
            factor = (1 - z) / (1 - v)
            assert abs(factor - 1) < eps
            for a, b in zip(u, w):
                r, r_new = -a / (1 - v), -b / (1 - z)
                assert abs(r_new * factor - r) < eps
                assert abs(theta(r_new) - theta(r)) < 2 * eps / (1 - eps)
                comparisons += 1
    # Absolute closeness alone neither controls the ratio nor keeps its sign.
    controls = 0
    for i in range(29, 90):
        if i % 3 == 0:
            continue
        assert discrepancy(i, 1) < Q(1, 2**24)
        w, z = replacement(i, 1)
        if i % 3 == 1:
            assert z < 1 and -w[0] / (1 - z) == -1  # reference ratio is +1
        else:
            assert z > 1
        controls += 1
    return dict(matching_steps=j, coordinate_checks=comparisons,
                absolute_closeness_controls=controls)


def lower_bound():
    # Test the positive-part search at A=2, B=1, a=1, H=2.
    # Separate finite instances exercise both signs of the deficit.
    tests = 0
    for i in range(1, 25):
        tail = Q(1, i + 1)
        v = 1 - tail
        for r in (0, Q(1, 2), 1, 2, i + 1):
            u = 2 - r * tail
            for s in range(i + 1, 4 * (i + 1)):
                v_late = 1 - Q(1, s + 1)
                c = 1 - Q(1, s + 1)
                d = max(Q(0), u - v - c)
                if d < 2 * (v_late - v):
                    break
            else:
                raise AssertionError("strict search failed")
            assert max(0, 1 - r) * tail <= d < 2 * tail
            assert v <= v + d / 4 < 1
            tests += 1
    return dict(positive_part_checks=tests)


if __name__ == '__main__':
    print(json.dumps(matching() | lower_bound(), sort_keys=True, indent=2))
