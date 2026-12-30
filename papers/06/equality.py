"""Exact finite checks of the Chebyshev equality classification. Python 3.10+."""
from fractions import Fraction as F
from math import prod
import json


def check(condition):
    if not condition:
        raise ArithmeticError("Failed rational identity")


def weights(nodes, top):
    return [abs(prod((top-y)/(x-y) for y in nodes if x != y)) for x in nodes]


def moments(nodes, top, w, n):
    check(sum(w[::2]) == n and sum(w[1::2]) == n-1)
    vals = []
    for j in range(1, len(nodes)):
        xs = top**j + sum(v*x**j for x, v in zip(nodes[1::2], w[1::2]))
        ys = sum(v*x**j for x, v in zip(nodes[::2], w[::2]))
        check(xs == ys)
        vals.append(str(xs))
    return vals


def run():
    for n in range(2, 1001):
        nodes = [F(1), F(0)]
        w = weights(nodes, n)
        check(w == [n, n-1])
        moments(nodes, n, w, n)
    for m in range(2, 1001):
        nodes = [F(1), F(1, 2), F(0)]
        top = F(m+1, 2)
        w = weights(nodes, top)
        check(all(v.denominator == 1 for v in w))
        moments(nodes, top, w, m*m)
    nodes = [F(1), F(3, 4), F(1, 4), F(0)]
    hits = []
    for a in range(5, 1205):
        top = F(a, 4)
        n = F(a*(a-3)**2, 4)
        w = weights(nodes, top)
        values = moments(nodes, top, w, n)
        valid = all(v.denominator == 1 for v in w)
        check(valid == (a % 12 in (0, 1, 3, 4, 7, 9)))
        if a == 5:
            check(n == 5 and w == [F(x, 3) for x in (10, 10, 5, 2)])
        if valid:
            check(n.denominator == 1)
            hits.append(a)
            if len(hits) == 1:
                check(a == 7 and n == 28 and w == [14, 21, 14, 6])
                check(values == ["35/2", "119/8", "455/32"])
                gap = top**4 - sum((-1)**i*v*x**4 for i, (v, x) in enumerate(zip(w, nodes)))
                check(gap == F(63, 32))
                first = dict(a=a, degree=int(n), moments=values, fourth_gap=str(gap))
    return dict(linear_cases=999, square_cases=999, cubic_cases=1200,
                admissible_count=len(hits), residues=sorted({a % 12 for a in hits}),
                first_cubic_equality=first)


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
