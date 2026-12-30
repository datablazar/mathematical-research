"""Finite rational checks of the compact separation and support identities."""
import json
from fractions import Fraction as Q
from itertools import product


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(k, a):
    return tuple(k * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def evaluate(p, z):
    return dot(p, (z * z, z, 1))


def lift(z):
    return scale(1 / (1 + z * z), (z * z, z))


def radius(x):
    n = x.denominator
    return (x - Q(1, n + 1)) / 3


def valley(x):
    return (Q(1), -2 * x, x * x - radius(x) ** 2)


def separation():
    # A finite model of the membership traces on T. Staggered removals
    # exercise the case where only part of a block has been removed.
    blocks, n = {}, 2
    for r in range(1, 6):
        blocks[r] = [Q(1, n + 2 * i) for i in range(r + 1)]
        n += 2 * (r + 1)
    points = {Q(0)} | {Q(1, i) for i in range(1, n)}
    anchors = points.difference(*blocks.values())
    halts = [1, 2, 4, 5]
    removal = {x: 20 * r + 5 + i for r in halts for i, x in enumerate(blocks[r])}
    arrival = {x: 20 * r + 13 + i for r in halts for i, x in enumerate(blocks[r])}
    last = {r: arrival[blocks[r][-1]] for r in halts}
    target, programmes = set(points), {}
    source_checks = deleted = 0
    for e in range(1, 7):
        # Clock g_e(j) = j + e. Each exceptional interval has two
        # increments, permitting a genuine overshoot inside the block.
        increments = {}
        for r in halts:
            x = blocks[r][min(e - 1, r)]
            increments[20 * r + 11] = valley(x)
            increments[20 * r + 12] = scale(radius(x) ** 2 / 2, valley(blocks[r][-1]))
        seq = {1: (Q(1), Q(0), Q(0))}
        for j in range(1, 125):
            seq[j + 1] = seq[j]
            if j in increments:
                p = increments[j]
                source = {x for x in points if x not in removal or
                          j + e < removal[x] or j >= arrival[x]}
                assert anchors <= source and all(evaluate(p, x) >= 0 for x in source)
                source_checks += len(source)
                seq[j + 1] = add(seq[j], p)
        programmes[e] = seq
        for r in halts:
            if e > r:
                continue
            u = min(last[r] + 1, max(1, removal[blocks[r][0]] - e))
            diff = add(seq[last[r] + 1], scale(-1, seq[u]))
            assert all(evaluate(diff, x) >= 0 for x in anchors)
            bad = [x for x in blocks[r] if evaluate(diff, x) < 0]
            assert bad == [blocks[r][e - 1]]
            target.discard(bad[0])
            deleted += len(bad)

    gaps = lower_checks = overshoots = 0
    for r in halts:
        j = arrival[blocks[r][0]] - 1
        assert set(blocks[r]) & target == {blocks[r][-1]}
        assert all(removal[x] <= j < arrival[x] for x in blocks[r])
        gaps += 1
    for e, seq in programmes.items():
        start = max([1] + [last[r] + 1 for r in halts if r < e])
        for j in range(start, 125):
            for x in target:
                index = j
                for r in halts:
                    if x in blocks[r] and removal[blocks[r][0]] <= j + e:
                        index = max(j, last[r] + 1)
                final = evaluate(seq[125], x)
                overshoots += evaluate(seq[j], x) > final
                assert evaluate(seq[index], x) <= final
                lower_checks += 1
    assert overshoots > 0
    return dict(source_inequalities=source_checks, deletions=deleted, retained_gaps=gaps,
                corrected_estimates=lower_checks, uncorrected_overshoots=overshoots)


def support():
    samples = [Q(i, 4) for i in range(-8, 9)]
    image = {x: lift(x) for x in samples}
    for x, y in product(samples, repeat=2):
        chord = add(image[x], scale(-1, image[y]))
        assert dot(chord, chord) == (x - y) ** 2 / ((1 + x * x) * (1 + y * y))
    vectors = [(Q(i, 40), Q(4 - i, 40)) for i in range(-3, 4)]
    sources = [samples[i:i + 5] for i in range(len(vectors))]
    maxima = [max(dot(v, image[z]) for z in source) for v, source in zip(vectors, sources)]
    checks = 0
    for start in range(len(vectors)):
        total, offset = (Q(0), Q(0)), Q(0)
        for end in range(start, len(vectors)):
            total = add(total, vectors[end])
            offset += maxima[end]
            left = offset - max(dot(total, image[z]) for z in samples)
            right = min(sum(maxima[i] - dot(vectors[i], image[z])
                            for i in range(start, end + 1)) for z in samples)
            assert left == right
            checks += 1
    return dict(chord_identities=len(samples) ** 2, support_blocks=checks)


if __name__ == '__main__':
    print(json.dumps({**separation(), **support()}, indent=2, sort_keys=True))
