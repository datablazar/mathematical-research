"""Second direct check on 36 small interval tables and the reduced catalogue."""

import gzip
import itertools as it
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path


def conflicts(rows, d):
    # Enumerate simple oriented cycles of the original bipartite graph,
    # independently of the choice of a reference cycle or any marks.
    edge = {
        (r, i): 1 << j
        for j, (r, i) in enumerate((r, i) for r, row in enumerate(rows) for i in row)
    }
    out = [[] for _ in range(d)]
    for r, row in enumerate(rows):
        for i, k in it.permutations(row, 2):
            out[i].append((r, k, row[i][0] - row[k][1], edge[r, i] | edge[r, k]))
    forbidden = set()

    def visit(root, i, cols, used, total, mask):
        for r, k, weight, pair in out[i]:
            if k < root or r in used:
                continue
            if k == root:
                if total + weight > 0:
                    forbidden.add(mask | pair)
            elif k not in cols:
                visit(root, k, cols | {k}, used | {r}, total + weight, mask | pair)

    for i in range(d):
        visit(i, i, {i}, set(), 0, 0)
    return edge, forbidden


def bits(a):
    while a:
        b = a & -a
        yield b
        a -= b


def transversals(forbidden):
    fam = [0]
    for v in sorted(forbidden):
        ok = [t for t in fam if t & v]
        more = {t | b for t in fam if not t & v for b in bits(v)}
        # Members in 'more' can cover each other only if identical. Each
        # contains exactly one v-bit and their parents were incomparable.
        fam = ok + [a for a in sorted(more) if not any(t & a == t for t in ok)]
    return fam


def packing(fam, n):
    # Exact simplex via a small basis inverse. Pack minimal conflict
    # transversals with unit budgets on each cell. No special moves.
    columns = [[b.bit_length() - 1 for b in bits(a)] for a in fam] + [
        [i] for i in range(n)
    ]
    costs = [1] * len(fam) + [0] * n
    base = list(range(len(fam), len(fam) + n))
    inv = [[F(i == j) for j in range(n)] for i in range(n)]
    for step in range(10000):
        rhs = list(map(sum, inv))
        dual = [
            sum(x for i, x in enumerate(col) if costs[base[i]]) for col in zip(*inv)
        ]
        # Dantzig rule, fallback to Bland on long paths
        profit = [c - sum(dual[i] for i in s) for c, s in zip(costs, columns)]
        best = max(profit)
        if best <= 0:
            assert min(dual) >= 0 and min(rhs) >= 0
            assert sum(dual) == sum(x for i, x in enumerate(rhs) if costs[base[i]])
            assert all(
                sum(x for i, x in enumerate(rhs) if j in columns[base[i]]) == 1
                for j in range(n)
            )
            return 1 - 1 / sum(dual), step
        z = (
            profit.index(best)
            if step < 500
            else next(j for j, p in enumerate(profit) if p > 0)
        )
        direction = [sum(row[i] for i in columns[z]) for row in inv]
        _, _, piv = min(
            (rhs[i] / v, base[i], i) for i, v in enumerate(direction) if v > 0
        )
        new = [x / direction[piv] for x in inv[piv]]
        inv = [
            new if i == piv else [x - direction[i] * y for x, y in zip(row, new)]
            for i, row in enumerate(inv)
        ]
        base[piv] = z
    assert False


def check(name, rows, d, expect):
    edges, conf = conflicts(rows, d)
    assert conf and {c.bit_count() for c in conf} == {2 * d}
    fam = transversals(conf)
    q, steps = packing(fam, len(edges))
    print(
        name,
        len(edges),
        "cells",
        len(conf),
        "conflicts",
        len(fam),
        "minimal transversals",
        q,
        "steps",
        steps,
        flush=True,
    )
    assert q == expect


def equal(d, w, H):
    anchors = [{i: (1, 1 + H), (i + 1) % d: (-H, 0)} for i in range(d)]
    extras = [{(i + t) % d: (0, H) for t in range(w)} for i in range(d if w < d else 1)]
    return anchors + extras


def marked(d, schedule):
    n = len(schedule)
    b = 1 + (d - 1) ** 2
    rows = []
    for t, (i, supp) in enumerate(schedule):
        h = F(1, d * b ** (n - t))
        s = [h if k == i else 1 - h / (d - 1) for k in range(d)]
        L = [0]
        for k in range(1, d):
            L.append(L[-1] + 1 - s[k])
        U = [L[k - 1] + s[k - 1] - (k == 0) for k in range(d)]
        rows.append({j: (L[j] - F(j, d), U[j] - F(j, d)) for j in supp})
    return rows


def anchor(d):
    return [(i, {i, (i + 1) % d}) for i in range(d)]


def appendix():
    a = (32, 192)
    b = (-96, 0)
    rows = [{0: a, 1: b}, {1: a, 2: b}, {0: b, 2: a}]
    for vals in [
        [(0, 1), (-31, -30), (-62, 32)],
        [(0, 90), (58, 61), (29, 32)],
        [(0, 7), (-25, 57), (25, 32)],
        [(0, 15), (-17, -2), (-34, 32)],
    ]:
        rows.append(dict(enumerate(vals)))
    omissions = ["12--", "--23", "-3-1", "123-", "1-23", "132-", "1-23"]
    ys = [
        (0, 0, 32),
        (0, -32, -32),
        (0, 32, 0),
        (0, -64, -32),
        (0, 2, 34),
        (0, 32, -32),
        (0, 32, -18),
    ]
    for k, y in enumerate(ys):
        for row, omit in zip(rows, omissions):
            absent = str(k + 1) if k < 3 else omit[k - 3]
            translated = [
                (l + y[i], u + y[i])
                for i, (l, u) in row.items()
                if str(i + 1) != absent
            ]
            assert max(t[0] for t in translated) <= min(t[1] for t in translated)
    assert [
        tuple(
            max(rows[j][i][0] - rows[j][(i + 1) % 3][1] for j in comb) for i in range(3)
        )
        for comb in it.combinations(range(3, 7), 3)
    ] == [(30, 26, 18), (30, 26, -49), (30, -49, 18), (2, 26, 18)]
    check("appendix", rows, 3, F(3, 4))


def catalog():
    result = Counter()
    for table in json.loads(
        gzip.decompress(Path(__file__).with_name("groups.json.gz").read_bytes())
    ):
        ratios = {
            (i, j): max(
                (F(row[i][0]) / F(row[j][1]) for row in table if i in row and j in row),
                default=F(0),
            )
            for i, j in it.permutations("012", 2)
        }
        local = all(
            ratios[i, j] * ratios[j, i] <= 1 for i, j in it.combinations("012", 2)
        )
        joint = local and all(
            ratios["0", i] * ratios[i, j] * ratios[j, "0"] <= 1
            for i, j in [("1", "2"), ("2", "1")]
        )
        r = sum(len(row) == 3 for row in table) + len(
            {frozenset(row) for row in table if len(row) == 2}
        )
        result["total"] += 1
        result["local"] += local
        result["joint"] += joint
        result["r>=3"] += joint and r >= 3
    print(result, flush=True)
    assert result == {"total": 466, "local": 457, "joint": 457, "r>=3": 66}


def scale(d, w, M):
    rows = [{i: (F(1, d), 2), (i + 1) % d: (-1, 0)} for i in range(d)]
    b = 1 + (d - 1) ** 2
    for t in range(M):
        h = F(1, d * b ** (M - t))
        for i in range(d):
            s = [h if k == i else 1 - h / (d - 1) for k in range(d)]
            L = [0]
            for k in range(1, d):
                L.append(L[-1] + 1 - s[k])
            U = [L[k - 1] + s[k - 1] - (k == 0) for k in range(d)]
            rows.append(
                {
                    j: (L[j] - F(j, d), U[j] - F(j, d))
                    for j in [(i + k) % d for k in range(w)]
                }
            )
    return rows


def expected(d, w, M):
    a = d if w == d else w - 1
    Z = sum((a - 1) ** j for j in range(M))
    H = (a - 2) * Z + 1
    return 1 - F(a * Z + H, d * (w * Z + 2 * H))


if __name__ == "__main__":
    catalog()
    appendix()
    for d in range(3, 6):
        for w in range(2, d + 1):
            a = w if w == d else w - 1
            for H in (d - 2, d - 1):
                check(
                    ("equal", d, w, H),
                    equal(d, w, H),
                    d,
                    1 - F(2 * a, d * (2 * a + w)) if H < d - 1 else 1 - F(1, 2 * d),
                )
    for d, r, v in [(5, 1, F(31, 35)), (5, 3, F(121, 137))]:
        path = [(F(1, 3) + F(1, 6) * F(-1, 2) ** j, j) for j in range(r + 1)]
        path += [(F(1, 2), j) for j in range(r + 2, d, 2)]
        triples = [(j, {j, (j + 1) % d, (j + 2) % d}) for w, j in sorted(path)]
        check(("odd", d, r), marked(d, anchor(d) + triples), d, v)
    for word, v in [("121", F(16, 21)), ("3211", F(3, 4)), ("213211", F(29, 39))]:
        table = marked(3, anchor(3) + [(int(j) - 1, {0, 1, 2}) for j in word])
        check(("word", word), table, 3, v)

    for d, w, M in [(3, 3, 1), (4, 4, 1), (5, 5, 1), (3, 3, 2), (4, 3, 2)]:
        check(("scales", d, w, M), scale(d, w, M), d, expected(d, w, M))
    for k in range(3):
        word = "213211"
        table = marked(3, anchor(3) + [(int(j) - 1, {0, 1, 2}) for j in word])
        for i in range(3):
            table[i] = {i: (F(1, 3), 2), (i + 1) % 3: (-1, 0)}
            if i >= k:
                table[i][(i + 2) % 3] = (-1, 2)
        check(("complete anchors", 3 - k), table, 3, F(29, 39))
    for mask in (1, 2, 3, 5):
        word = "213211"
        table = marked(3, anchor(3) + [(int(j) - 1, {0, 1, 2}) for j in word])
        for i in range(3):
            table[i] = {i: (F(1, 3), 2), (i + 1) % 3: (-1, 0)}
            if (1 << i) & mask:
                table[i][(i + 2) % 3] = (-1, 2)
        check(("complete anchors mask", mask), table, 3, F(29, 39))
