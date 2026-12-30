"""Exact finite checks for clock transfer. No inference about infinite runs."""
import json
from collections import Counter
from fractions import Fraction as Q


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def evaluate(p, z):
    return dot(p, (z * z, z, 1))


def scheduler():
    targets = [Q(3), Q(-5), Q(1, 8), Q(-1, 16), Q(100), Q(5, 2)]
    ranks = []
    for p in range(18):
        y = targets[p % 6]
        d = Q(1, 2 ** (p // 6 + 4))
        centre = y + d / 32
        raw = (1, -2 * centre, centre ** 2 - d ** 2 / 4)
        gain = 1 / sum(map(abs, raw))
        poly = tuple(gain * v for v in raw)
        gamma = gain * d ** 2 / 8
        assert sum(map(abs, poly)) == 1 and evaluate(poly, y) <= -gamma
        ranks.append((y, d, poly, gamma, max(1, y * y)))

    current, counts, actions = (Q(1), Q(0), Q(0)), Counter(), []
    source_checks = 0
    for j in range(1, 100):
        # The compact source is {0}. Delayed list entries eventually cover all targets.
        source = [Q(0)] + [y for i, y in enumerate(targets) if j >= 7 + 13 * i]
        scales, requests = [], []
        for p, (y, d, poly, gamma, radius) in enumerate(ranks):
            cap = min([Q(1)] + [scales[q] * ranks[q][3] / ranks[q][4] for q in range(p)])
            scales.append(Q(1, 2 ** (p + counts[p] + 4)) * cap)
            if p > j:
                continue
            dist = min(abs(y - z) for z in source)
            estimate = dist + (1 if j % 2 else -1) * d / 16
            if estimate > 7 * d / 8:
                requests.append(p)
            else:
                assert dist <= d
        if requests:
            p = min(requests)
            b, poly = scales[p], ranks[p][2]
            assert all(evaluate(poly, z) >= 0 for z in source)
            source_checks += len(source)
            actions.append((p, b, current, scales))
            counts[p] += 1
            current = tuple(x + b * v for x, v in zip(current, poly))

    assert sum(a[1] for a in actions) <= Q(1, 4)
    drops = 0
    for i, (_, _, before, scales) in enumerate(actions):
        tail = actions[i:]
        p = min(a[0] for a in tail)  # no smaller rank acts again in this prefix
        y, _, _, gamma, radius = ranks[p]
        bound = scales[p] * gamma
        assert sum(a[1] for a in tail if a[0] > p) <= bound / (4 * radius)
        assert evaluate(current, y) <= evaluate(before, y) - 3 * bound / 4
        drops += 1
    assert drops and max(counts.values()) > 1
    return dict(actions=len(actions), source_inequalities=source_checks, future_drop_bounds=drops)


def pair(n, m):
    return (n + m) * (n + m + 1) // 2 + m + 1


def delayed_removals():
    # Four finite clock examples and one partial example, with prescribed halts.
    clocks = [lambda q: q + 1, lambda q: 3 * q + 1, lambda q: q ** 2 + 13,
              lambda q: 1, lambda q: 2 * q if q < 3 else None]
    covers = isolations = 0
    for e, clock in enumerate(clocks, 1):
        for k in range(1, 11):
            if k % 3 == 0:
                continue
            n = pair(e, k)
            position = pair(n, k + 1) + 2
            outputs = [clock(i) for i in range(1, position + 1)]
            if None in outputs:
                continue
            removal = max(outputs) + 1
            for j in (1, 2, 3, position // 2, position - 1, position, position + 1):
                assert clock(j) < removal or j >= position
                covers += 1
            point = Q(1, n)
            radius = (point - Q(1, n + 1)) / 3
            assert all(abs(point - Q(1, m)) > radius for m in range(1, 2 * n + 2) if m != n)
            isolations += 1
    assert covers and isolations
    return dict(clock_cover_checks=covers, isolating_intervals=isolations)


if __name__ == '__main__':
    print(json.dumps({**scheduler(), **delayed_removals()}, indent=2, sort_keys=True))
