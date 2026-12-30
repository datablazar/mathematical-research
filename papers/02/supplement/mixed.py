"""Mixed-domain quadratic. Rational checks of separation and priority."""

from fractions import Fraction as F
from itertools import product
import json


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def square(r, loss=0):
    return (F(1), -2*r, r*r-loss)


def cone():
    exterior = interior = 0
    for u, v, t in product(range(-5, 6), repeat=3):
        w = u, v, t
        if t > 0 and u*t >= v*v or t == 0 and v == 0 and u >= 0:
            interior += 1
            bad = 0
            for n in range(1, 31):
                z = F(1, n)
                loss = ((z - F(1, n+1))/2)**2
                bad += dot(w, square(z, loss)) < 0
            assert bad <= 1
        else:
            exterior += 1
            choices = [F(0), F(16), F(-16)] + ([F(v, t)] if t else [])
            assert min(dot(w, square(r)) for r in choices) < 0
    return dict(inside=interior, outside=exterior)


def history(reuse):
    P = F(1), F(0), F(0)
    issued = set()
    active = {}
    attempts = [0] * 12
    injuries = actions = 0
    # Supply pending requests in staggered order, including reactivations.
    for p in [11, 9, 10, 7, 11, 5, 6, 8, 3, 4, 7, 1, 2] + list(range(12)):
        if p in active:
            continue
        k = attempts[p]
        attempts[p] += 1
        b = F(1, 2**(p+k+4)) * min([F(1)] + [val[0] for q, val in active.items() if q < p])
        if p % 2 == 0 or p == 11:
            n = 1 + (p if reuse else p+12*k)
            z = F(1, n)
            loss = ((z-F(1, n+1))/2)**2
            w = (z*z, z, 1)
            Q = square(z, loss)
            assert n not in issued, "used a listed coordinate twice"
            issued.add(n)
        else:
            z = F(p, 3)
            Q = tuple(x / (1+z)**2 for x in square(z))
            w = (F(-1), F(0), F(0))
        bound = max(F(1), *map(abs, w))
        gap = -dot(w, Q)
        assert gap > 0
        current = dot(w, P)
        for q in list(active):
            if q > p:
                injuries += 1
                del active[q]
        active[p] = b*gap/(4*bound), w, current-3*b*gap/4
        P = tuple(x+b*y for x, y in zip(P, Q))
        actions += 1
        assert sum(map(abs, P)) <= 2
        for _, v, ceiling in active.values():
            assert dot(v, P) <= ceiling
        for n in range(1, 60):
            if n not in issued:
                assert dot((F(1, n*n), F(1, n), 1), Q) >= 0
    return dict(actions=actions, erased_marks=injuries, issued=len(issued))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization flags.")
    correct = history(False)
    try:
        history(True)
    except AssertionError as error:
        assert str(error) == "used a listed coordinate twice"
    else:
        raise AssertionError("Reuse control passed")
    print(json.dumps(dict(directions=cone(), finite_history=correct,
                          rejected_reuse=True), indent=2))
