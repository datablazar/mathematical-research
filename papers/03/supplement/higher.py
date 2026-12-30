"""Exact examples for the divided differences and higher derivative tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, product
from math import comb, factorial
import json


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def choose(xs, i, k):
    left = right = i
    for _ in range(k):
        if left and (right + 1 == len(xs) or
                     xs[left] - xs[left-1] <= xs[right+1] - xs[right]):
            left -= 1
        else:
            right += 1
    return left


def geometry(out):
    for hs in product((1, 4, 1024), repeat=6):
        xs = list(accumulate(hs, initial=0))
        for k in range(1, 6):
            blocks = [choose(xs, i, k) for i in range(len(xs))]
            for i, h in enumerate(hs):
                a, b = sorted(blocks[i:i+2])
                check(0 <= b-a <= k+1, "too many shifts")
                check(a == b or xs[b+k]-xs[a] <= (2*k+1)*h, "wide hull")
                out["neighbour_checks"] += 1
                out["coincident_blocks"] += int(a == b)
                # Taking k right neighbours whenever possible can fail.
                a, b = (min(j, len(hs)-k) for j in (i, i+1))
                if a != b and xs[b+k]-xs[a] > (2*k+1)*h:
                    out["one_sided_failures"] += 1
    check(out["one_sided_failures"], "one-sided control failed to fail")


def differences(x, y, k):
    rows = [list(y)]
    for j in range(1, k+1):
        old = rows[-1]
        rows.append([(old[i+1]-old[i]) / (x[i+j]-x[i])
                     for i in range(len(old)-1)])
    return rows


def plus(f, g):
    z = [Q(0)] * max(len(f), len(g))
    for i, a in enumerate(f):
        z[i] += a
    for i, b in enumerate(g):
        z[i] += b
    return z


def times(f, g):
    z = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            z[i+j] += a*b
    return z


def compose(f, g):
    p = [Q(0)]
    for a in reversed(f):
        p = plus(times(p, g), [a])
    return p


def at(f, x, j=0):
    result = Q(0)
    for i in range(len(f)-1, j-1, -1):
        result = result*x + f[i]*comb(i, j)*factorial(j)
    return result


def polynomial(x, rows, a):
    p, basis = [Q(0)], [Q(1)]
    for j, row in enumerate(rows):
        p = plus(p, times([row[a]], basis))
        basis = times(basis, [-x[a+j], Q(1)])
    return p


def step(k):
    z = [Q(0)]*(k+1) + [Q((-1)**j*comb(k, j), k+j+1)
                        for j in range(k+1)]
    return [a/sum(z) for a in z]


def patch(out):
    for hs in ((1, 4, 3, 8, 2, 1, 16, 2), (1,)*8, (128, 1, 1, 64, 1, 128, 2, 1)):
        x = [Q(t, 256) for t in accumulate(hs, initial=0)]
        y = [Q(((i+2)**3-7*i) % 11, 16) for i in range(len(x))]
        for k in range(1, 6):
            rows = differences(x, y, k)
            polys = [polynomial(x, rows, a) for a in range(len(x)-k)]
            for a, (f, g) in enumerate(zip(polys, polys[1:])):
                linear = [rows[k][a+1] - rows[k][a]]
                for t in x[a+1:a+1+k]:
                    linear = times(linear, [-t, Q(1)])
                check(plus(f, linear) == g, "shift formula")
                out["newton_shifts"] += 1
            for i in range(len(x)-1):
                f, g = [polys[choose(x, j, k)] for j in (i, i+1)]
                u, v = x[i], x[i+1]
                w = compose(step(k), [-u/(v-u), 1/(v-u)])
                blend = plus(f, times(w, plus(g, [-t for t in f])))
                check(at(blend, u) == y[i] and at(blend, v) == y[i+1],
                      "interpolated values")
                for j in range(k+1):
                    check(at(blend, u, j) == at(f, u, j), "left jet")
                    check(at(blend, v, j) == at(g, v, j), "right jet")
                    out["endpoint_jets"] += 2
                # Replace the step with the affine parameter.
                bad = plus(f, times([-u/(v-u), 1/(v-u)], plus(g, [-t for t in f])))
                wrong = any(at(bad, t, j) != at(p, t, j)
                            for p, t in ((f, u), (g, v)) for j in range(1, k+1))
                out["affine_blend_failures"] += int(wrong)
    check(out["affine_blend_failures"], "affine control failed to fail")


def shrinking(out):
    for base in (2, 3):
        x = [1-Q(1, base**i) for i in range(1, 66)]
        for degree in range(2, 8):
            y = [1-(1-t)**degree for t in x]
            rows = differences(x, y, degree-1)
            for r in range(1, degree):
                i = 0
                while i+r+1 < len(x):
                    n = i+1
                    while n+r < len(x) and any(
                            row[i] and abs(row[n]) > abs(row[i])/2
                            for row in rows[1:r]):
                        n += 1
                    j = n+r
                    if j >= len(x):
                        break
                    h = x[j]-x[i]
                    M = [max(abs(t) for t in row[i:j+1-level])
                         for level, row in enumerate(rows[:r+1])]
                    for k in range(1, r+1):
                        check(abs(y[j]-y[i]) <= 2**(k-1)*factorial(k)*h**k*M[k],
                              "grouped increment")
                        out["block_bounds"] += 1
                        if k > 1:
                            check(M[k-1] <= 2*k*h*M[k], "recursive estimate")
                            out["recursive_bounds"] += 1
                    i = j
            # A raw gap can be tiny compared with the distance to the endpoint.
            u, v = Q(1, 2), Q(1, 2) + Q(1, 2**20)
            if degree >= 3:
                num = ((1-u)**degree-(1-v)**degree)/(v-u)**(degree-1)
                check(num > 1000, "small-gap control")
                out["small_gap_examples"] += 1


if __name__ == "__main__":
    result = Counter()
    geometry(result)
    patch(result)
    shrinking(result)
    print(json.dumps(dict(result), indent=2, sort_keys=True))
