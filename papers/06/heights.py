"""Differentiate all raw power sums at rational root locations.

Independently compare the resulting first and second derivatives with
the polynomial integrals in the proof. All checks use rational arithmetic.
Densities are checked by their partial fraction formula."""

import itertools
import json
from fractions import Fraction as Q
from math import prod


def inv(a):
    n = len(a)
    r = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        for j in range(i, n):
            if r[j][i]:
                r[i], r[j] = r[j], r[i]
                break
        assert r[i][i] != 0
        z = r[i][i]
        r[i] = [x / z for x in r[i]]
        for j in range(n):
            if i != j:
                z = r[j][i]
                r[j] = [x - z * y for x, y in zip(r[j], r[i])]
    return [x[n:] for x in r]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def poly(roots):
    coeff = [Q(1)]
    for t in roots:
        coeff = [x - t * y for x, y in zip([Q(0)] + coeff, coeff + [Q(0)])]
    return coeff


def integral(f, a, b):
    return sum(c * (b ** (i + 1) - a ** (i + 1)) / (i + 1) for i, c in enumerate(f))


def check(s):
    k = len(s) - 2
    r = s[0]
    assert s[1] == 1 and s[-1] == 0 and r > 1
    assert all(x > y for x, y in itertools.pairwise(s))
    den = [prod(x - y for y in s if x != y) for x in s]
    c = [den[0] / d for d in den]  # signed masses at all nodes
    h = [(-1) ** i * sum(c[: i + 1]) for i in range(k + 1)]
    assert all(a > 0 for a in h)
    assert all(sum(a * x**j for a, x in zip(c, s)) == 0 for j in range(k + 1))
    free = [0] + list(range(2, k + 1))
    orders = list(range(1, k + 1))
    jac = [[c[j] * power * s[j] ** (power - 1) for j in free] for power in orders]
    u = inv(jac)

    def dc(a, j):
        return (-1) ** j * int(j == a or j == a + 1)

    z = {}
    for a in orders:
        rhs = [
            (-1) ** (a + 1) * (s[a] ** power - s[a + 1] ** power) for power in orders
        ]
        z[a] = {j: dot(row, rhs) for row, j in zip(u, free)}
    q = poly(s[2:-1])
    qr = prod(r - x for x in s[2:-1])
    qp = qr * sum(1 / (r - x) for x in s[2:-1])
    qi = {j: prod(s[j] - s[i] for i in free[1:] if i != j) for j in free[1:]}
    for a in orders:
        assert z[a][0] == abs(integral(q, s[a + 1], s[a])) / qr
        for i in free[1:]:
            f = poly([r] + [s[j] for j in free[1:] if j != i])
            assert (r - s[i]) * abs(c[i] * qi[i]) * z[a][i] == (-1) ** a * integral(
                f, s[a + 1], s[a]
            )
            assert (
                abs(c[i] * qi[i]) * s[i] * (1 - s[i]) * (r - s[i]) == r * (r - 1) * qr
            )
    # Gap dynamics.  Q/(t-s_i)/(t-s_{i+1}) has no singularities.
    denom = den[0]
    qfull = [poly(s[:i] + s[i + 2 :]) for i in range(k + 1)]
    principal = poly([r] + s[2:-1])
    rows = [Q(0)] * (k + 1)
    for j in orders:
        top = s[j]
        bot = s[j + 1]
        mass = (-1) ** j * h[j] * integral(principal, bot, top) / denom
        assert mass > 0
        for i in orders:
            f = mass - (-1) ** j * h[j] * integral(qfull[i], bot, top) / denom
            df = h[j] * (z[j].get(i, Q(0)) - z[j].get(i + 1, Q(0))) / (s[i] - s[i + 1])
            assert f == df
            assert f <= 0 if i == j else f > 0
            rows[i] += f

        # Test the log interpolation identity without irrational powers.
        for num in (1, 2, 4):
            t = Q(num, 5)
            x = top - t * (top - bot)
            density = abs(h[j] * prod(x - w for w in s) / denom)
            assert density**2 * sum(1 / (x - w) ** 2 for w in s) <= 2
            ratios = [(bot - w) / (top - w) for w in s[1:] if w != top and w != bot]
            bend = prod((1 - t + t * v) ** 5 / v**num for v in ratios)
            left = (density / ((top - bot) * t * (1 - t))) ** 5
            right = (h[j] * (r - x)) ** 5 * bend
            right /= (
                abs(c[j] * (r - top)) ** (5 - num) * abs(c[j + 1] * (r - bot)) ** num
            )
            assert left == right

            # Both forms of K(x,x) in the single-coordinate estimate.
            diag = r * (r - 1) * qp / qr + sum(
                w * (1 - w) * (r - x) ** 2 / ((r - w) * (x - w) ** 2) for w in s[2:-1]
            )
            alternative = x * (1 - x) * (r - x) * sum(1 / (x - w) ** 2 for w in s[2:-1])
            alternative -= ((1 - 2 * x) * (r - x) + x * (1 - x)) * sum(
                1 / (x - w) for w in s[2:-1]
            )
            assert diag == alternative >= 0
    for i in orders:
        assert (
            rows[i]
            == (integral(qfull[i], Q(1), r) - integral(principal, Q(1), r)) / denom
        )
        assert rows[i] <= (r - 1) / (2 * r)
    assert 0 < sum(h[j] * z[j][0] for j in orders) == integral(q, Q(1), r) / qr <= r - 1
    matrix = []
    for a in orders:
        row = []
        for b in orders:
            rhs = []
            for power in orders:
                x = 0
                for j in free:
                    x += (
                        power
                        * s[j] ** (power - 1)
                        * (dc(a, j) * z[b][j] + dc(b, j) * z[a][j])
                    )
                    if power > 1:
                        x += (
                            power
                            * (power - 1)
                            * c[j]
                            * s[j] ** (power - 2)
                            * z[a][j]
                            * z[b][j]
                        )
                rhs.append(-x)
            hess = dot(u[0], rhs)
            assert -qr * hess == qp * z[a][0] * z[b][0] + sum(
                abs(c[j] * qi[j]) * z[a][j] * z[b][j] for j in free[1:]
            )
            if a != b:
                assert hess > 0
                lo = s[a + 1]
                hi = s[a]
                x = (3 * lo + 2 * hi) / 5
                lo = s[b + 1]
                hi = s[b]
                y = (2 * lo + 3 * hi) / 5
                p1 = r * (r - 1) * qp / qr + sum(
                    t * (1 - t) * (r - x) * (r - y) / ((r - t) * (x - t) * (y - t))
                    for t in s[2:-1]
                )
                p2 = (
                    x * (1 - x) * (r - y) * sum(1 / (x - t) for t in s[2:-1])
                    - y * (1 - y) * (r - x) * sum(1 / (y - t) for t in s[2:-1])
                ) / (y - x)
                assert p1 == p2
                p3 = (1 - 2 * x) * (r - y) / (y - x) - (1 - 2 * y) * (r - x) / (y - x)
                assert p3 == 2 * r - 1
            row.append(hess)
        matrix.append(row)
    if k == 1:
        assert matrix[0][0] == 0
    else:
        v = [[-x for x in row] for row in matrix]
        while v:
            assert v[0][0] > 0
            v = [
                [v[i][j] - v[i][0] * v[0][j] / v[0][0] for i in range(1, len(v))]
                for j in range(1, len(v))
            ]


def main():
    cases = entries = nontrivial = gap_tests = 0
    for k in range(1, 11):
        # Evenly and unevenly spaced grids, with two severe endpoint clusters.
        for exponent in (1, 2, 3, 5, "left", "right"):
            if exponent == "left":
                inside = [Q(1, 2**j) for j in range(1, k)]
            elif exponent == "right":
                inside = [1 - Q(1, 2**j) for j in reversed(range(1, k))]
            else:
                inside = [Q(k - j, k) ** exponent for j in range(1, k)]
            for r in (Q(1) + Q(1, 4096), Q(3, 2), Q(1901)):
                check([r, Q(1)] + inside + [Q(0)])
                cases += 1
                entries += k * k
                nontrivial += k * (k - 1)
                gap_tests += 3 * k
    print(
        json.dumps(
            {
                "orders": 10,
                "configurations": cases,
                "hessian_entries": entries,
                "positive_mixed_partials": nontrivial,
                "gap_flow_entries": entries,
                "interpolation_and_density_checks": gap_tests,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
