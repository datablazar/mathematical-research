"""Private independent arithmetic checks of the two inverse arguments.

Run from the repository root using python3 -B papers/review/round10/inverse/check.py.
Only the Python standard library is used. No data or random generator is needed.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, factorial, prod, sqrt, sin, pi, atan, tan, asin

H = F(1, 2)


def rising(x, n):
    return prod((x + i for i in range(n)), start=F(1))


def combine(a, b, order):
    out = {}
    for (i, j), x in a.items():
        for (p, q), y in b.items():
            if i + j + p + q <= order:
                key = i + p, j + q
                out[key] = out.get(key, 0) + x * y
    return out


def direct(c2, extra, order):
    """Expand exp(+t q/2) by individual monomials on the two uniform balls.

    Retain each even cross term separately, without any determinant computation.
    Here c2 contains the squares of the non-unit cosines.
    """
    m, n = len(c2), len(c2) + extra
    coefficients = {(0, 0): F(1)}
    for value in c2:
        a = 1 / (1 - value)
        block = {}
        for i in range(order + 1):
            for j in range(order + 1 - i):
                block[i, j] = rising(H, i) * rising(H, j) * sum(
                    (a / 2) ** (i + j - 2 * r) * (a * a * value) ** r
                    / (factorial(i - r) * factorial(j - r) * factorial(2 * r))
                    for r in range(min(i, j) + 1)
                )
        coefficients = combine(coefficients, block, order)
    for _ in range(extra):
        block = {(0, j): H**j * rising(H, j) / factorial(j) for j in range(order + 1)}
        coefficients = combine(coefficients, block, order)
    result = [F(0)] * (order + 1)
    for (i, j), term in coefficients.items():
        result[i + j] += term / (rising(m * H + 1, i) * rising(n * H + 1, j))
    return result


def recover(data, m, extra):
    """Solve the triangular system without using the true cosines."""
    order = len(data) - 1
    factor = {(0, j): rising(extra * H, j) / factorial(j) for j in range(order + 1)}
    h, residual = [], data[:]
    for j in range(order + 1):
        diagonal = [F(0)] * (order + 1)
        for (p, q), val in factor.items():
            diagonal[p + q] += val / (
                2 ** (p + q) * rising(m * H + 1, p) * rising((m + extra) * H + 1, q)
            )
        assert diagonal[j] > 0
        h.append(residual[j] / diagonal[j])
        residual = [a - h[-1] * b for a, b in zip(residual, diagonal)]
        factor = combine(factor, {(1, 0): 1, (0, 1): 1, (1, 1): -1}, order)
    assert all(x == 0 for x in residual)
    square = [sum(h[i] * h[j - i] for i in range(j + 1)) for j in range(order + 1)]
    polynomial = [F(1)]
    for j in range(1, order + 1):
        polynomial.append(-sum(polynomial[i] * square[j - i] for i in range(j)))
    return h, polynomial


def cauchy(data, h, m):
    """Compare the large-s expansions in 1/s after removing the common part.

    Divide by the common leading constant. The moments of T=1/(1+V^2)
    for a standard Cauchy V are beta moments. Here j counts the perturbation
    power in H and n the total degree in 1/s.
    """
    for n, ball in enumerate(data):
        rhs = sum(
            (-1) ** j * h[j] * comb(j, n - j) * 2 ** (2 * j - n)
            * rising((m + 1) * H, j) / rising((m + 2) * H, j)
            for j in range((n + 1) // 2, n + 1)
        )
        assert rhs == (-1) ** n * rising(m + 1, n) * ball


def check_rank_one():
    """Compare the Gaussian rank-one Cauchy mean with nearest-line integration."""
    errors = []
    for angle in [0, pi / 120, pi / 6, pi / 4, pi / 2]:
        for s in [F(1, 32), 1, 8, 1024]:
            a = 1 + 2 * s
            # Integrate the radial transform on the angular sectors of the two lines.
            left = atan(tan(angle / 2) / sqrt(a))
            right = atan(tan((pi - angle) / 2) / sqrt(a)) if angle else pi / 2
            direct_value = (left + right) * 2 / (pi * sqrt(a))
            # Evaluate the Cauchy integral via V=tan(theta) then u=sin(theta).
            cauchy_value = 2 / (pi * sqrt(a)) * asin(sqrt(a / (a + s * s * sin(angle)**2)))
            errors.append(abs(direct_value - cauchy_value))
    assert max(errors) < 1e-11
    return len(errors), max(errors)


def main():
    count, matched, cases = 0, 0, 0
    options = [F(0), F(1, 9), F(1, 2), F(63, 64)]
    for m in range(1, 5):
        for c2 in combinations_with_replacement(options, m):
            order = m + 2
            target = [F(1)] + [F(0)] * order
            for value in c2:
                for j in range(order, 0, -1):
                    target[j] -= target[j - 1] / (1 - value)
            for extra in (0, 1, 3):
                data = direct(c2, extra, order)
                h, recovered = recover(data, m, extra)
                assert target == recovered
                cases += 1
                count += len(recovered)
                if extra == 0:
                    cauchy(data, h, m)
                    matched += len(data)
    # Deliberately use an incorrect second-ball dimension for unequal ranks.
    wrong = direct([F(1, 2)], 1, 3)
    assert recover(wrong, 1, 0)[1] != [1, -2, 0, 0]
    print(f"Passed {cases} ball inversions and {count} rational polynomial coefficient checks.")
    print(f"Matched {matched} rational coefficients between ball and Cauchy expansions.")
    print("Rejected a wrong-dimension control in the unequal-rank case.")
    length, error = check_rank_one()
    print(f"Rank-one angular checks including c=1 and c=0: {length}, largest absolute error {error:.3g}.")


if __name__ == "__main__":
    main()
