"""Exact upper certificate for the five-record example, SymPy 1.14.

No use of sorting, support count, optimum coordinates to split domains,
stationary correlation search or the manuscript's endpoint solver.
"""
from itertools import combinations_with_replacement
from sympy import (Poly, Rational as Q, expand, prod, sqrt, symbols,
                   minimal_polynomial)

if not __debug__:
    raise RuntimeError("Keep Python assertions on")

u, v, z = symbols("u v z")
s = (10 + sqrt(89))/22


def scatter(two):
    # Raw moments, including all five records.
    x, y = zip((-1, -1), (0, -1), (1, 1), *two)

    def form(a, b):
        return expand(5*sum(i*j for i, j in zip(a, b))-sum(a)*sum(b))

    return form(x, x), form(y, y), form(x, y)


def edges(t):
    return [(-1, t-2), (2, t-2), (t-1, -2), (t-1, 1)]


def samples(tests):
    # All possible sign changes lie among the roots of the nonzero norms.
    norms = []
    for expr in tests:
        f = expand(expr)
        if f != 0:
            conjugate = f.xreplace({sqrt(89): -sqrt(89)})
            norms.append(expand(f*conjugate))
    p = Poly(prod(norms)*u*(u-3), u, domain="QQ").sqf_part()
    # Include endpoints in the isolation polynomial. Neighbouring intervals
    # may initially touch, so refine until a rational gap is present.
    eps = Q(1, 10)
    while True:
        boxes = [iv for iv, mult in p.intervals(inf=0, sup=3, eps=eps)]
        assert boxes[0] == (0, 0) and boxes[-1] == (3, 3)
        if all(a[1] < b[0] for a, b in zip(boxes, boxes[1:])):
            break
        eps /= 10
    return [(a[1]+b[0])/2 for a, b in zip(boxes, boxes[1:])]


def sign(expr):
    # Compare two rationals after at most one squaring.
    const, coeff = expand(expr).as_coeff_Add()
    coeff = expand(coeff/sqrt(89))
    assert const.is_Rational and coeff.is_Rational
    if const < 0:
        return -sign(-expr)
    if coeff >= 0:
        return int(const != 0 or coeff != 0)
    assert const**2 != 89*coeff**2
    return 1 if const**2 > 89*coeff**2 else -1


def certify(i, j):
    p, q, f = scatter([edges(u)[i], edges(v)[j]])
    h = Poly(s*p*q-f**2, v)
    assert h.degree() <= 2
    a, b, c = [h.nth(k) for k in (2, 1, 0)]
    tests = [c, 9*a+3*b+c, a, b, 6*a+b, b*b-4*a*c]
    points = samples(tests)
    for x in points:
        left, right, bend, start, end, disc = [sign(t.subs(u, x)) for t in tests]
        assert min(left, right) >= 0, (i, j, x)
        assert not (bend > 0 and start < 0 < end and disc > 0), (i, j, x)
    return len(points)


winner = [(-1, (3-sqrt(89))/4), ((sqrt(89)-3)/5, 1)]
assert all(-1 <= x <= 2 and -2 <= y <= 1 for x, y in winner)
p, q, f = scatter(winner)
assert f > 0 and expand(s*p*q-f*f) == 0
assert minimal_polynomial(sqrt(s), z) == 44*z**4-40*z**2+1
p, q, f = scatter([(-1, -Q(8, 5)), (Q(13, 10), 1)])
assert f > 0 and 100*f*f > 88*p*q
counts = [certify(i, j) for i, j in combinations_with_replacement(range(4), 2)]
print("Ten closed faces, sign intervals", counts)
print("Attainment, quartic degree and lowered-ceiling rejection passed.")
