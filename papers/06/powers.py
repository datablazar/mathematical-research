"""Exact signs of the first and second derivatives for positive powers.

The scaled locations are rational d-th powers. The scaled exponents are
m/d, so all evaluations including the endpoint values are rational.
"""

import json
from fractions import Fraction as Q

from heights import dot, inv


def check(base, d, powers):
    k = len(powers)
    assert powers[0] == d and base[1] == 1 and base[-1] == 0
    orders = range(1, k + 1)
    # Signed masses, with the first fixed at one. The constant row checks size.
    exponents = (0, *powers)
    values = [[x**m for x in base[1:]] for m in exponents]
    c = [Q(1)] + [dot(row, [-(base[0] ** m) for m in exponents]) for row in inv(values)]
    assert all(sum(v * x**m for v, x in zip(c, base)) == 0 for m in exponents)
    assert all((-1) ** i * x > 0 for i, x in enumerate(c))
    h = [(-1) ** i * sum(c[: i + 1]) for i in orders]
    assert min(h) > 0
    free = [0, *range(2, k + 1)]

    def first(m, j):
        return Q(m, d) * base[j] ** (m - d)

    def second(m, j):
        return Q(m * (m - d), d * d) * base[j] ** (m - 2 * d)

    def dc(i, j):
        return (-1) ** j if j in (i, i + 1) else 0

    jac = [[c[j] * first(m, j) for j in free] for m in powers]
    inverse = inv(jac)
    slopes = {}
    for i in orders:
        rhs = [(-1) ** (i + 1) * (base[i] ** m - base[i + 1] ** m) for m in powers]
        slopes[i] = {j: dot(row, rhs) for j, row in zip(free, inverse)}
        assert slopes[i][0] > 0
    neg = []
    for a in orders:
        row = []
        for b in orders:
            rhs = [
                sum(
                    first(m, j) * (dc(a, j) * slopes[b][j] + dc(b, j) * slopes[a][j])
                    + c[j] * second(m, j) * slopes[a][j] * slopes[b][j]
                    for j in free
                )
                for m in powers
            ]
            row.append(dot(inverse[0], rhs))
        neg.append(row)
    assert neg == [list(row) for row in zip(*neg)]
    curvature = -neg[0][0]
    while neg:
        assert neg[0][0] > 0
        neg = [
            [neg[i][j] - neg[i][0] * neg[0][j] / neg[0][0] for j in range(1, len(neg))]
            for i in range(1, len(neg))
        ]
    return h, slopes[1][0], curvature


def main():
    cases = entries = 0
    for k in range(2, 7):
        for d in (2, 3):
            for step in (1, 2):
                powers = [d + l * step + (l * (l - 1)) // 2 for l in range(k)]
                for cluster in (1, 2):
                    base = [Q(k + 1 - i, k) ** cluster for i in range(k + 2)]
                    check(base, d, powers)
                    cases += 1
                    entries += k * k
    h, dr, ddr = check([Q(4, 3), Q(1), Q(1, 3), Q(0)], 1, [1, 2])
    assert h == [1, 1]
    # p_1=1/8, p_2=1/4. Raw ratio is the eighth power of the scaled one.
    s = Q(4, 3)
    raw = 8 * s**6 * (s * ddr + 7 * dr**2)
    assert raw > 0
    print(
        json.dumps(
            {
                "grids": cases,
                "hessian_entries": entries,
                "scaled_ratio": str(s),
                "derivative": str(dr),
                "scaled_second": str(ddr),
                "raw_second": str(raw),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
