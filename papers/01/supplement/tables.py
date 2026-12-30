"""Rational finite trees for the relative fluctuation cutoff."""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import product


def squared(x, y):
    return x * x + y * y


def value(x, y):
    return x * x + x * y - 2 * y * y + x - y


def bet(x, y, dx, dy):
    return (2 * x + y + 1) * dx + (x - 4 * y - 1) * dy


def test(depth):
    counts = Counter()
    nodes = {}

    # The sign is the one in use just after any switch at the node.
    # The polynomial remainder is bounded by 3 times the energy.
    def visit(path, x, y, sign, energy, linear, error, gains, hits):
        t = len(path)
        nodes[path] = (x, y)
        assert abs(x) <= 1 and abs(y) <= 1
        p = value(x, y)
        assert sign * p == linear + error + gains
        assert abs(error) <= 3 * energy
        account = -linear + 3 * (energy - squared(x, y))
        # |p|<=6 and the squared norm is at most 2.
        assert account >= gains - 12
        counts["nodes"] += 1
        counts["most_switches"] = max(hits, counts["most_switches"])
        if t == depth:
            return account
        children = []
        late = []
        for bit in (0, 1):
            direction = 2 * bit - 1
            dx = direction * F(1 + (sum(path) + t) % 2, 2 * depth)
            dy = direction * F((-1) ** t, depth)
            dp = value(x + dx, y + dy) - p
            first = bet(x, y, dx, dy)
            charge = squared(dx, dy)
            next_p = p + dp
            # A fixed threshold program needing the first hits+1 bits
            # is ready at both children of this node.
            assert hits < t + 1
            threshold = F(1 + sum((path + (bit,))[: hits + 1]) % 3, 32)
            switch = -sign * next_p > threshold
            new_sign = -sign if switch else sign
            gain = (new_sign - sign) * next_p
            if switch:
                assert gain > 2 * threshold
                counts["switches"] += 1
            child = visit(
                path + (bit,),
                x + dx,
                y + dy,
                new_sign,
                energy + charge,
                linear + sign * first,
                error + sign * (dp - first),
                gains + gain,
                hits + switch,
            )
            children.append(child)
            # Negative control: choose the sign after looking at the child.
            late.append(
                -new_sign * first
                + 3 * (charge - squared(x + dx, y + dy) + squared(x, y))
            )
        assert sum(children) == 2 * account
        counts["mean_tests"] += 1
        counts["failures_using_new_sign"] += int(sum(late) != 0)
        return account

    visit((), 0, 0, -1, 0, 0, 0, 0, 0)

    def certify(table, n):
        for level in range(n + 1):
            for p in product((0, 1), repeat=level):
                if p not in table or max(map(abs, table[p])) > 1:
                    return False
                if (
                    level
                    and p[-1]
                    and any(
                        2 * a != b + c
                        for a, b, c in zip(
                            table[p[:-1]], table[p[:-1] + (0,)], table[p]
                        )
                    )
                ):
                    return False
        return True

    assert certify(nodes, depth)
    # Along the all-zero path neither defect would be visible.
    for k in range(1, depth + 1):
        p = (1,) * k
        for defect in (None, (F(0), F(0))):
            table = nodes.copy()
            if defect is None:
                del table[p]
            else:
                assert table[p] != defect
                table[p] = defect
            assert all(table[(0,) * t] == nodes[(0,) * t] for t in range(depth + 1))
            assert certify(table, k - 1) and not certify(table, k)
            counts["off_path_rejections"] += 1
    assert counts["failures_using_new_sign"] > 0 and counts["most_switches"] > 2
    return counts


if __name__ == "__main__":
    print(json.dumps(test(10), indent=2, sort_keys=True))
