"""Moving two visits on C. Check the characteristic coefficients, not eigenvectors.

Each column of the derivative is computed by polarising a quadratic
determinant pencil using pair differences. SymPy, exact arithmetic.
"""

from itertools import combinations

from sympy import Matrix, cos, eye, pi, simplify, sin, sqrt, symbols


def row(t):
    return Matrix(
        [
            cos(pi * t / 2),
            sin(pi * t / 2),
            2 * cos(2 * pi * t / 3),
            2 * sin(2 * pi * t / 3) / sqrt(3),
        ]
    )


def pencil(K, z):
    # det([[zG,B],[B',H]]) has roots equal to the two squared cosines.
    block = K.copy()
    block[:2, :2] = z * K[:2, :2]
    return block.det(method="berkowitz").expand()


def coeff(K):
    p = pencil(K, z)
    return Matrix([p.coeff(z, j) for j in (2, 1, 0)])


dates = (0, 1, 3, 4, 5, 7, 9, 10, 12)
x, z = symbols("x z")
values = {t: row(t) for t in dates}
gram = sum(
    (
        (values[t] - values[u]) * (values[t] - values[u]).T
        for t, u in combinations(dates, 2)
    ),
    0 * eye(4),
)
C = coeff(gram)
assert list(C) == [39 * 186624, -13 * 186624, 186624]


def column(t):
    slope = row(x).diff(x).subs(x, t) / pi
    change = sum(((values[t] - values[u]) * slope.T for u in dates), 0 * eye(4))
    change = change + change.T
    # The derivative of a determinant is a sum with one varying column.
    result = 0 * C
    for i in range(4):
        B = gram.copy()
        B[:, i] = change[:, i]
        result += coeff(B)
    normal = result / C[0] - C * result[0] / C[0] ** 2
    return Matrix([-normal[1], normal[2]]).applyfunc(simplify)


J = Matrix.hstack(column(1), column(3))
assert simplify(J.det() - (89 + 12 * sqrt(3)) / 79092) == 0
assert sum((column(t) for t in dates), Matrix([0, 0])).applyfunc(simplify) == Matrix(
    [0, 0]
)
print("Trace and determinant Jacobian divided by pi:", J)
print("determinant divided by pi^2:", simplify(J.det()))
print("Verified the local rank and the all-date translation control.")
