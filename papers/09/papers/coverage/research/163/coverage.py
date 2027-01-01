"""Original inequalities for the six-row family. Pure Python, exact arithmetic.

For fixed covered cells the constraints on row and column offsets are affine
in t. Endpoint witnesses can be interpolated. For the opposite bound we
exhibit a strict cycle on (0, 1/6] for every way of missing price <= 4.
"""
from fractions import Fraction as Q
from itertools import combinations, product

END = Q(1, 6)


def table(t):
    rows = [[(Q(1, 3), Q(5, 6)), (-Q(1, 2), 0), None],
            [(0, Q(1, 2)-2*t), (-Q(1, 3)+t, Q(1, 6)-t), (-Q(1, 6)-t, Q(1, 3))]]
    return [r[i:]+r[:i] for r in rows for i in range(3)]


def compatible(rows):
    # For each column pair the ranges of its difference must intersect.
    for j in range(3):
        k = (j+1) % 3
        edges = [(r[j][0]-r[k][1], r[j][1]-r[k][0]) for r in rows if r[j] and r[k]]
        if max(lo for lo, hi in edges) > min(hi for lo, hi in edges):
            return False
    return True


def primal():
    start, end = table(Q(0)), table(END)
    for t in (Q(0), END):
        row = table(t)[3]
        reverse = [row[(i+1)%3][0]-row[i][1] for i in range(3)]
        assert reverse == [-Q(5,6)+3*t, -Q(1,3), -Q(1,3)]
        assert [Q(1,3)-row[i][0]+row[(i+1)%3][1] for i in range(3)] == [Q(1,2)-t,1-t,1-t]
    assert compatible(start) and compatible(end)
    assert not compatible(table(END + Q(1, 10**9)))
    # Each draw fixes y. For a given row, list the pairs conflicting
    # at EITHER endpoint. All other pairs remain compatible throughout.
    for r0, r1 in zip(start, end):
        cells = {i for i, v in enumerate(r0) if v}
        costs = {}
        for d, mass in [([1, 0, 0], 4), ([Q(2, 3), Q(1, 3), 0], 3)]:
            for i in range(3):
                v = d[i:] + d[:i]
                y = [0, Q(1, 3)-v[0], Q(2, 3)-v[0]-v[1]]
                conflicts = {(a,b) for a,b in combinations(sorted(cells), 2)
                             for r in (r0, r1)
                             if max(r[j][0]+y[j] for j in (a,b))
                             > min(r[j][1]+y[j] for j in (a,b))}
                assert len(conflicts) <= 1
                for pair in conflicts:
                    costs[pair] = costs.get(pair, 0) + mass
        # Each pair's cost splits between its two endpoints. Find a split
        # with every cell missing at most 5 of the 21 units of mass.
        def fits(split):
            loads = [0]*3
            for ((a,b), cost), x in zip(costs.items(), split):
                loads[a] += x
                loads[b] += cost-x
            return max(loads) <= 5
        assert any(fits(s) for s in product(*(range(c+1) for c in costs.values())))
    print("Uniform allocation through 1/6 passes. Deletion fails just above 1/6.")


def dual():
    start, end = table(Q(0)), table(END)
    cells = [(r,j) for r,row in enumerate(start) for j,c in enumerate(row) if c]
    # A directed cycle chooses one retained pair for each forward edge.
    obstacles = []
    for rows in product(range(6), repeat=3):
        used = {(r,k) for j,r in enumerate(rows) for k in (j,(j+1)%3)}
        if not used <= set(cells):
            continue
        def total(data):
            return sum(data[r][j][0]-data[r][(j+1)%3][1] for j,r in enumerate(rows))
        if total(start) >= 0 and total(end) > 0:
            obstacles.append(used)
    count = 0
    for n in range(5):
        for omitted in combinations(cells,n):
            if sum(2 if r < 3 else 1 for r,j in omitted) <= 4:
                assert any(c.isdisjoint(omitted) for c in obstacles)
                count += 1
    assert count == 547
    print(f"Strict cycles defeat all {count} omission sets costing at most four on (0, 1/6].")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    primal()
    dual()
