"""Finite checks for chords, variations and the movable priority order."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
import json


def pulses(count):
    # All orders of appearance of five positive oracle answers.
    knots = {k: F(1, 2 ** (k**3)) for k in range(1, 7)}
    for order in permutations(range(1, 6)):
        steps = []
        active = {}
        state = set()
        for s in range(10):
            before = set(state)
            if s in range(2, 7):
                state.add(order[s - 2])

            def label(k):
                return F(sum(i <= k for i in state), k)

            changes = []
            for k in active:
                if any(i <= k for i in state - before):
                    active[k] += 1
                    assert active[k] <= k
                    changes.append((k, knots[k] * (k + 2) ** active[k], label(k)))
            k = 1 + s // 2
            m = F(1 + (s % 3), 4)
            d = m * knots[k] + (1 - m) * knots[k + 1]
            pulse = [
                (k, m * knots[k], label(k)),
                (k + 1, (1 - m) * knots[k + 1], label(k + 1)),
            ]
            for i, _, _ in pulse:
                active.setdefault(i, 0)
            steps.append((d, changes, pulse))
        a = [F(0), F(0)]
        positions = []
        for d, changes, pulse in steps:
            for _, mass, val in changes:
                a[0] += mass
                a[1] += mass * val
            positions.append(
                (a[0] - d, a[1] - sum(mass * val for _, mass, val in pulse))
            )
        for s, (d, _, pulse) in enumerate(steps):
            tail = pulse + [
                term for _, changes, _ in steps[s + 1 :] for term in changes
            ]
            assert a[0] - positions[s][0] == sum(m for k, m, q in tail) >= d
            assert a[1] - positions[s][1] == sum(m * q for k, m, q in tail)
            targets = set()
            for j, (k, mass, val) in enumerate(tail):
                final = F(min(k, 5), k)
                if val == final:
                    continue
                i = next(i for i in range(j + 1, len(tail)) if tail[i][0] == k)
                assert i not in targets
                targets.add(i)
                assert tail[i][1] >= (k + 2) * mass
                count["stale_terms"] += 1
            count["tail_decompositions"] += 1


def challenges(count):
    # A simplified worker with one interval (-1/2,1/2).
    for path in product((-2, 0, 2), repeat=8):
        variation = sum(abs(x - y) for x, y in zip(path, path[1:]))
        charges = 0
        i = 0
        while i < len(path):
            if path[i] != 0:
                i += 1
                continue
            charges += 1
            if i + 1 == len(path):
                break
            if abs(path[i + 1]) < F(3, 2):
                count["retirements"] += 1
                break
            assert abs(path[i + 1] - path[i]) >= 1
            count["retries"] += 1
            i += 2
        assert charges <= 1 + variation
        count["challenge_paths"] += 1


def priorities(count):
    # Use four disjoint position lists. A position may change six times
    # including its introduction and removal. A sign can flip four times.
    for moves in product(range(5), repeat=5):
        order = [1, 2, 3, 4]
        last = {e: e - 4 for e in order}
        active = {}
        changes = Counter()

        def restart(start):
            for i in range(start, len(order)):
                e = order[i]
                if e in active:
                    changes[active[e][0]] += 1
                j = last[e] + 4
                if i:
                    prev = order[i - 1]
                    while j <= active[prev][0] + prev:
                        j += 4
                assert not changes[j]
                last[e] = j
                active[e] = (j, 0)
                changes[j] += 1

        restart(0)
        for step, e in enumerate(moves):
            if e:
                i = order.index(e)
                before = order[:i]
                order.append(order.pop(i))
                restart(i)
                assert order[:i] == before
                count["moves_to_end"] += 1
            # Model two hits at a fixed rank per stage.
            rank = min(3, step // 3)
            for _ in range(2):
                u = order[rank]
                j, hits = active[u]
                if hits == 3:
                    restart(rank)
                    count["retired_after_four_hits"] += 1
                else:
                    changes[j] += 1
                    active[u] = (j, hits + 1)
                    restart(rank + 1)
                for a, b in zip(order, order[1:]):
                    assert active[b][0] > active[a][0] + a
                    count["spacing_inequalities"] += 1
        assert max(changes.values()) <= 6
        assert len(active) == 4
        count["priority_histories"] += 1


if __name__ == "__main__":
    counts = Counter()
    pulses(counts)
    challenges(counts)
    priorities(counts)
    print(json.dumps(counts, indent=2, sort_keys=True))
