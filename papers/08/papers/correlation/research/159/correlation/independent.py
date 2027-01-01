"""Check face derivatives, sharp degrees and the examples using SymPy."""

from itertools import combinations, product

from sympy import Matrix, Poly, diff, expand, eye, sign, simplify, sqrt, symbols
from sympy import Rational as Q


def pm(rows):
    diffs = [(a - c, b - d) for ((a, b), (c, d)) in combinations(rows, 2)]
    return [
        expand(sum(x * y for x, y in v))
        for v in ([(x, x) for x, y in diffs], [(y, y) for x, y in diffs], diffs)
    ]


def s2(rows):
    P, D, F = pm(rows)
    return simplify(sign(F) * F**2 / (P * D))


def blocks(rows, w, z):
    d = [(a - c, b - d) for ((a, b), (c, d)) in combinations(rows, 2)]

    def marg(k, free):
        zeros = {u: 0 for u in free}
        return Matrix(
            [[expand(p[k]).subs(zeros)] + [diff(p[k], u) for u in free] for p in d]
        )

    X = marg(0, w)
    Y = marg(1, z)
    G, H, B = X.T * X, Y.T * Y, X.T * Y
    S = H.inv() * B.T
    return G, H, B, S, G.inv() * B * S


u, v, s, t, l, r = symbols("u v s t l r")
seven = [(0, 0), (0, 1), (1, 1), (u, -1), (v, 0), (0, s), (1, t)]
G, H, B, S, M = blocks(seven, [u, v], [s, t])
print("Grams", G, H, B)
assert M * 42 == Matrix([[22, -5, -2], [-14, 28, 7], [-2, 10, 4]])
assert S * 14 == Matrix([[4, -6, -1], [-2, -4, -3], [12, -4, -3]])
p = Poly(84 * (l * eye(3) - M).det(), l)
assert p.as_expr() == 84 * l**3 - 108 * l**2 + 32 * l - 1
assert all(p.eval(i) % 11 for i in range(11))
assert Poly(p.as_expr().subs(l, r * r), r).is_irreducible
a, b = Q(85777924, 10**8), Q(85777925, 10**8)
print("root cuts", [p.eval(i) for i in (0, Q(1, 4), a, b)])
assert [sign(p.eval(i)) for i in (0, Q(1, 4), a, b)] == [-1, 1, -1, 1]
h = Matrix(
    [35 * l**2 - 29 * l + 1, 14 * l**2 - 18 * l + Q(1, 2), 14 * l**2 - 15 * l + 1]
)
assert all(Poly(j, l).rem(p).is_zero for j in (M - l * eye(3)) * h)


def positive(poly):
    q = Poly(expand(poly.subs(l, a + (b - a) * l)), l)
    assert q.nth(0) + sum(min(c, 0) for c in q.all_coeffs()[:-1]) > 0


for Hh, lows in [(h, (-2472, -835)), (S * h, (528, 1240))]:
    positive(Hh[0])
    for i, low in enumerate(lows, 1):
        positive(1000 * Hh[i] - low * Hh[0])
        positive((low + 1) * Hh[0] - 1000 * Hh[i])
print("normalisation signs and brackets pass")
# Check all eight varying entries in the four full squares.
vars = symbols("a0:8")
coords = [
    (Q(y, 1000) + x / 1000)
    for x, y in zip(vars, (-2472, -1000, -835, 0, -1, 528, 999, 1240))
]
rows = seven[:3] + list(zip(coords[::2], coords[1::2]))
P, D, F = pm(rows)
# Use the power basis with all variables in [0,1]. Sum all negative coefficients for a lower bound and all positives for an upper bound.
for j, bound in [(1, -58), (3, -16), (4, 7), (6, 49)]:
    Z = D if j % 2 else P
    expr = Poly(expand((diff(F, vars[j]) * Z - F * diff(Z, vars[j]) / 2) * 1000), *vars)
    c = expr.coeff_monomial(1)
    lo = c + sum(min(y, 0) for m, y in expr.terms() if any(m))
    hi = c + sum(max(y, 0) for m, y in expr.terms() if any(m))
    print("full square derivative", j, (lo, hi), float(lo), float(hi))
    assert hi < bound if bound < 0 else lo > bound
five = [(-1, -1), (0, -1), (1, 1)]
assert [s2(five + [q, q]) for q in product([-1, 2], [-2, 1])] == [
    Q(5, 6),
    Q(1, 96),
    -Q(5, 51),
    Q(169, 204),
]
assert [s2(five + [q, q]) for q in [(-1, -Q(5, 3)), (Q(4, 3), 1)]] == [
    Q(27, 32),
    Q(31, 36),
]
seen = []
for x in (-1, 2):
    P, D, F = pm(five + [(x, u)] * 2)
    print("mono-vertical", x, expand(diff(F, u) * D - F * diff(D, u) / 2))
for y in (-2, 1):
    P, D, F = pm(five + [(u, y)] * 2)
    print("mono-horizontal", y, expand(diff(F, u) * P - F * diff(P, u) / 2))
left_top = five + [(-1, v), (u, 1)]
assert blocks(left_top, [u], [v])[-1] * 22 == Matrix([[13, 5], [16, 7]])
assert pm(left_top) == [
    14 + 2 * u + 4 * u**2,
    20 + 4 * v**2,
    10 + 5 * u - 4 * v - u * v,
]
assert (
    s2(five + [(-1, (3 - sqrt(89)) / 4), ((sqrt(89) - 3) / 5, 1)])
    == (10 + sqrt(89)) / 22
)
assert Poly(44 * r**4 - 40 * r * r + 1, r).is_irreducible
P, D, F = pm(five + [(u, -2), (2, v)])
assert [P, D, F] == [
    26 - 4 * u + 4 * u**2,
    26 + 6 * v + 4 * v**2,
    16 - 7 * u + 8 * v - u * v,
]
du = expand(diff(F, u) * P - F * diff(P, u) / 2)
dv = expand(diff(F, v) * D - F * diff(D, v) / 2).subs(u, -1)
print(
    "perpendicular",
    du,
    dv,
    [du.subs({u: i, v: j}) for i, j in product([-1, 2], [-2, 1])],
)
assert s2(five + [(-1, -2), (2, 1)]) == Q(128, 153)
assert s2(five + [(-1, -Q(8, 5)), (Q(13, 10), 1)]) == Q(1560001, 1766016)
fixed = [(-2, 2)] * 2 + [(-2, 3)] + [(-1, 3)] * 2
corners = {}
for i, j in product(range(4), repeat=2):
    points = fixed + [(int(k < i), int(k < j)) for k in range(3)]
    assert pm(points)[-1] <= -32
    corners[i, j] = s2(points)
assert corners.pop((1, 2)) == -(Q(47, 71) ** 2) and max(corners.values()) <= -Q(4, 9)
print("runner-up", max(corners.values()))
fixed = [(-1, -1)] * 2 + [(1, 1)] * 2 + [(-1, 1), (1, -1)]
assert s2(fixed + [(Q(1, 2), Q(1, 2))]) == Q(31, 87) ** 2
assert (
    s2(
        [
            (Q(101 if x * y > 0 else 99, 100) * x, Q(101 if x * y > 0 else 99, 100) * y)
            for x, y in fixed
        ]
    )
    == Q(10601, 30203) ** 2
)
assert s2(fixed * 2 + [(Q(1, 2), Q(1, 2))] * 4) == Q(19, 51) ** 2
assert s2(fixed * 2 + [(Q(1, 2), Q(1, 2)), (-Q(1, 2), -Q(1, 2))] * 2) == Q(5, 13) ** 2
print("all checks passed")
