"""Exact checks of grouped corner searches and compressed face matrices."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "research/146"))
from rectangle import bounds


def score(points):
    x2 = y2 = xy = 0
    for (x, y), (u, v) in combinations(points, 2):
        x2 += (x-u)**2
        y2 += (y-v)**2
        xy += (x-u)*(y-v)
    return F(xy*abs(xy), x2*y2)


def check_negative():
    fixed = ((-9, 7), (-8, 8))
    total = cases = 0
    for side in [((0,1), (0,2)), ((1,1), (-1,1)), ((0,2), (1,1)),
                 ((-1,1), (0,1)), ((0,0), (0,0))]:
        for k, m in [(1,1), (2,1), (2,2), (3,2), (3,3)]:
            first = ((0,1), (0,1))
            raw = [score(fixed+p+q) for p in product(tuple(product(*first)), repeat=k)
                   for q in product(tuple(set(product(*side))), repeat=m)]
            assert max(raw) < 0
            out = []
            for p, q in product(range(m+1), repeat=2):
                added = tuple((side[0][j<p], side[1][j<q]) for j in range(m))
                best = bounds(fixed+added, k, *first)[1]
                out.append(best.signed_square)
            assert max(raw) == max(out)
            cases += 1
            total += len(raw)
    print(f"{cases} negative cases, {total} labelled corner choices, including segments and points")


def check_faces():
    # The two types each contribute two free locations on disjoint sides.
    # Compare every Gram and cross entry using expanded row differences,
    # with direct products aggregated only by location.
    count = 0
    for mult in product(range(1, 4), repeat=4):
        weights = (1, 1, *mult)
        rows_x = [(1,0,0), (3,0,0), (0,1,0), (0,0,0), (0,0,1), (2,0,0)]
        rows_y = [(0,0,0), (1,0,0), (0,0,0), (0,1,0), (2,0,0), (0,0,1)]
        def gram(X, Y, i, j):
            rows = [(x[i], y[j]) for x, y, w in zip(X, Y, weights) for _ in range(w)]
            direct = sum((a-c)*(b-d) for (a,b),(c,d) in combinations(rows, 2))
            v = sum(w*x[i] for w,x in zip(weights,X))
            u = sum(w*y[j] for w,y in zip(weights,Y))
            z = sum(w*x[i]*y[j] for w,x,y in zip(weights,X,Y))
            assert direct == sum(weights)*z-v*u
            return direct
        for i,j in product(range(3), repeat=2):
            gram(rows_x, rows_x, i, j)
            gram(rows_y, rows_y, i, j)
            b = gram(rows_x, rows_y, i, j)
            if i and j:
                assert b == -mult[2*i-2]*mult[2*j-1]
            count += 3
    print(f"{count} matrix entries match expansion, including the rank-one cross block")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_negative()
    check_faces()
