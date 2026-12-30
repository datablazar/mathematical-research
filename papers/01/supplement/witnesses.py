"""Exact finite checks for the martingale primitive, chord tests and online quotas."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json


def primitive(count, depth=9):
    # Increasing targets in [0,1]. Stop after leaving [-2,2].
    nodes = {}

    def grow(n, i, balance, target, stopped):
        nodes[n, i] = balance
        assert abs(balance) <= 5
        if n == depth:
            return
        if stopped:
            children = (balance, balance)
        else:
            assert balance <= target
            children = (target, 2 * balance - target)
        for bit, value in enumerate(children):
            step = F(1 + ((i + bit) % 3), 4 * depth)
            grow(n + 1, 2 * i + bit, value, target + step, stopped or abs(value) > 2)
        assert children[0] + children[1] == 2 * balance
        count["stopped_nodes"] += stopped

    grow(0, 0, F(0), F(1, 8), False)
    # Integrate the leaf values. Verify every left sibling against
    # the parent and right-child values, with the wrong child as control.
    values = [F(0)]
    for i in range(2**depth):
        values.append(values[-1] + nodes[depth, i] / 2**depth)
    for n in range(depth):
        width = 2 ** (depth - n - 1)
        for i in range(2**n):
            left = 2 * i * width
            slope = (values[left + width] - values[left]) * 2 ** (n + 1)
            parent = nodes[n, i]
            assert slope == 2 * parent - nodes[n + 1, 2 * i + 1]
            count["left_sibling_slopes"] += 1
            count["wrong_child_detected"] += slope != 2 * parent - nodes[n + 1, 2 * i]
    assert count["wrong_child_detected"] and count["stopped_nodes"]


def perturbations(count):
    # Prefixes of three arbitrary scalar perturbations, extended by zero.
    # For each one-dimensional path the extra cancelling test kills every chord.
    for entries in product((-1, 0, 1), repeat=9):
        data = [entries[3 * s : 3 * s + 3] for s in range(3)] + [(0, 0, 0)]
        base = [-F(1, 2**s) - sum(map(abs, row)) for s, row in enumerate(data, 1)]
        assert all(max(p + e for e in row) < 0 for p, row in zip(base, data))
        # Each tested position admits a positive chord to a later point,
        # though the consecutive chord can be negative.
        for i in range(3):
            path = [p + row[i] for p, row in zip(base, data)]
            assert all(x < path[-1] for x in path[:-1])
            count["negative_consecutive_steps"] += sum(
                x > y for x, y in zip(path, path[1:])
            )
        count["scalar_families"] += 1
        # Read the same array as one perturbation in three dimensions.
        # Construct a path whose tested values always advance due east.
        tested = []
        for s, row in enumerate(data, 1):
            p = tuple(-v - (i == 0) * F(1, 2**s) for i, v in enumerate(row))
            tested.append(tuple(x + y for x, y in zip(p, row)))
        assert all(a[0] < b[0] and a[1:] == b[1:] for a, b in zip(tested, tested[1:]))
        count["single_vector_tests"] += 1
    assert count["negative_consecutive_steps"]


def quotas(count):
    # A mark at time zero is followed by two quotas of two marks.
    # The blocks of three separated witnesses share an endpoint.
    # Work in integer units with w1/4=16 and w2/4=1.
    def marks(history, factor):
        result = [0]
        for i, value in enumerate(history[1:], 1):
            cutoff = 16 if len(result) <= 2 else 1
            if abs(value - history[result[-1]]) >= factor * cutoff:
                result.append(i)
                if len(result) == 5:
                    break
        return result

    for start, a, b, c, delta, change in product(
        (0, 16), (-20, 0, 20, 40), (-40, 0, 40), (-20, 0, 20, 40),
        (-5, -3, 3, 5), (-5, -3, 3, 5)
    ):
        if abs(a - b) <= 32 or abs(b - c) <= 32:
            continue
        for filler in (-10, 0, 10):
            path = [start, a, filler, b, c, c + delta, c + delta + change]
            result = marks(path, 1)
            assert len(result) == 5 and result[2] <= 4
            assert sum((path[i] - path[j]) ** 2 for i, j in zip(result, result[1:])) >= 514
            wrong = marks(path, 2)
            count["doubled_threshold_misses"] += len(wrong) < 5 or wrong[2] > 4
            count["shared_endpoint_histories"] += 1
    assert count["doubled_threshold_misses"]


if __name__ == "__main__":
    counts = Counter()
    primitive(counts)
    perturbations(counts)
    quotas(counts)
    print(json.dumps(counts, sort_keys=True, indent=2))
