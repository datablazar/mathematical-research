"""Seven-record checks and exact local challenges on rational grids. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'research' / '146'))
from rectangle import bounds

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def score(points):
    # Ordered by signed square, evaluated from pair differences.
    p = q = f = 0
    for (x, y), (a, b) in combinations(points, 2):
        p += (x-a)*(x-a)
        q += (y-b)*(y-b)
        f += (x-a)*(y-b)
    return f*f*(1 if f >= 0 else -1)/(Q(1)*p*q)


def seven():
    old = [(-1, -1), (1, 1)]*2 + [(-1, 1), (1, -1)]
    edge = (Q(-1, 2), Q(1, 2))
    assert score(old+[(0, 0)]) == Q(1, 3)**2
    assert score(old+[(edge[1], edge[1])]) == bounds(old, 1, edge, edge)[1].signed_square == Q(31, 87)**2
    eps = Q(1, 100)
    delta = 2*eps + 2*eps**2
    assert (1-eps)**2 - eps**2 == Q(98, 100)
    assert 0 < Q(1, 3)-delta < Q(1, 3)+delta < Q(98, 100)/2
    assert (1+2*eps)/2 < 1-2*eps
    extreme = [(x*(1+x*y*eps), y*(1+x*y*eps)) for x, y in old]
    ceiling = Q(10601, 30203)
    assert score(extreme+[(0, 0)]) == ceiling**2
    assert ceiling < Q(351, 1000) < Q(31, 87)
    print("Seven records: centre 1/3, maximum 31/87, perturbed intersection ceiling", ceiling)


def search(old, k, box, sense, rng):
    # Work in sixteenths, brute force each coordinate independently on its grid.
    # No sorting, support restriction or corner preselection.
    axes = [tuple((16-i)*l+i*h for i in range(17)) for l,h in box]
    data = [[16*x, 16*y] for x, y in old]
    data.extend([[rng.choice(axis) for axis in axes] for _ in range(k)])
    order = [(i, j) for i in range(len(old), len(data)) for j in range(2)]
    for _ in range(5):
        rng.shuffle(order)
        moved = False
        for i, j in order:
            rest = data[:i]+data[i+1:]
            x, y = zip(*[row[::1-2*j] for row in rest])
            n = len(data)
            p, q = sum(x), sum(y)+data[i][1-j]
            a = n*sum(t*t for t in x)
            b = n*sum(t*u for t, u in zip(x, y))
            best = data[i][j]
            top, den = None, None
            for t in axes[j]:
                f = b+n*t*data[i][1-j]-(p+t)*q
                d = a+n*t*t-(p+t)**2
                num = sense*f*abs(f)
                if top is None or num*den > top*d:
                    top, den, best = num, d, t
            moved |= data[i][j] != best
            data[i][j] = best
        if not moved:
            break
    assert all(16*l <= t <= 16*h for row in data[len(old):] for t,(l,h) in zip(row,box))
    return score(data)


def stress():
    rng, starts = Random(73177), Random(98127)
    deg = neg = zero = 0
    for trial in range(1024):
        while True:
            old = [(rng.randint(-5,5),rng.randint(-5,5)) for _ in range(rng.randint(2,7))]
            if all(len(set(xs))>1 for xs in zip(*old)):
                break
        k = rng.randint(1,5)
        box = [sorted([rng.randint(-6,6),rng.randint(-6,6)]) for _ in range(2)]
        deg += any(l==h for l,h in box)
        low, high = bounds(old,k,*box)
        neg += high.signed_square < 0
        zero += high.signed_square == 0
        for sense, end in [(-1,low),(1,high)]:
            extra = [(x,y) for n,x,y in end.witness for _ in range(n)]
            assert len(extra) == k and all(l<=a<=h for xy in extra for a,(l,h) in zip(xy,box))
            assert score(old+extra)==end.signed_square
            for _ in range(2):
                assert sense*search(old,k,box,sense,starts) <= sense*end.signed_square, trial
    print("1024 boxes, 2048 witnesses, 4096 searches, no breach")
    print("Degenerate boxes",deg,"negative maxima",neg,"zero maxima",zero)


seven()
stress()
