"""Deterministic quadrature tests for the two inverse results. NumPy only.

The reference integrals for rank two work directly in the principal planes.
We integrate the two affine functions of the first squared radius on either
side of their crossing. No Cauchy, Gaussian or inverse identity is used in
the reference calculation. These comparisons are numerical, not enclosures.
"""

from math import pi, prod, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def nodes(n):
    x, w = leggauss(n)
    return (x + 1) / 2, w / 2


def angular(angles, n):
    # In dimension four the first plane receives a uniform share of the
    # squared length, independent of both uniform angles. Angles are in
    # (0,pi) relative to each bisector. Reflection interchanges the powers.
    t, u = nodes(n)
    t *= pi / 2
    weight = u[:, None] * u[None, :]
    (a, b), (c, d) = [
        (np.cos(t - angle / 2) ** 2, np.cos(t + angle / 2) ** 2) for angle in angles
    ]
    a, b = a[:, None], b[:, None]
    c, d = c[None, :], d[None, :]
    # In a half of the quadrants one projection wins both planes.
    # In the other half max(ra+(1-r)d,rb+(1-r)c) changes at r=cross.
    den = (a - b) + (c - d)
    cross = np.divide(c - d, den, out=np.zeros_like(den), where=den > 0)
    mid = a * cross + d * (1 - cross)
    return (
        (weight / 2, a, c),
        (weight * cross / 2, c, mid),
        (weight * (1 - cross) / 2, mid, a),
    )


def reference(angles, n):
    pieces = angular(angles, n)
    return np.array(
        [
            sum(
                (p * sum(x**i * y ** (j - i) for i in range(j + 1))).sum() / (j + 1)
                for p, x, y in pieces
            )
            for j in range(4)
        ]
    )


def summary_from_data(angles, n):
    parts = angular(angles, n)

    # Integrate (1+2sW)^-2 exactly over a uniform linear segment.
    def transform(y):
        s = (1 + sqrt(1 + y)) / y
        return (1 + 2 * s) * sum(
            (p / ((1 + 2 * s * x) * (1 + 2 * s * z))).sum() for p, x, z in parts
        )

    # y=b*(1-u^2)^2 removes both endpoint singularities.
    u, w = nodes(90)

    def B(b):
        return sum(
            4
            * sqrt(b)
            * (1 - t * t)
            * v
            / sqrt(2 - t * t)
            * transform(b * (1 - t * t) ** 2)
            for t, v in zip(u, w)
        )

    return np.diff([B(b) for b in (1, 2, 3)])


def summaries(a):
    m = len(a)
    u, w = nodes(48)
    r = np.arange(1, m + 1)[:, None] + u[None, :]
    p = prod(1 + b / r for b in a)
    return np.sum(w / np.sqrt(p * r), axis=1)


def check_rank_two():
    x, w = nodes(128)
    cases = [
        (0, 0),
        (0, pi / 2),
        (pi / 2, pi / 2),
        (0.16, 0.69),
        (pi / 7, pi / 6),
        (0, 0.45),
        (np.arcsin(2 / pi),) * 2,
    ]
    # The two nine-visit pairs of squared principal cosines from the paper.
    for poly in ((39, -13, 1), (780, -292, 25)):
        cases.append(tuple(np.arccos(np.sqrt(np.roots(poly)))))
    raw, errors, s_errors = [], [], []
    for angles in cases:
        a = np.sin(angles) ** 2
        T = a[0] * np.cos(x * pi / 2) ** 2 + a[1] * np.sin(x * pi / 2) ** 2
        A, B = w @ np.sqrt(T), w @ (T**1.5)
        raw.append(reference(angles, 108))
        for d in (4, 5, 8, 30):
            # Embedding dimension four in dimension d multiplies by an
            # independent Beta(2,(d-4)/2) fraction of the squared radius.
            mu = raw[-1] * np.cumprod([1, 4 / d, 6 / (d + 2), 8 / (d + 4)])
            errors.extend(
                [
                    abs(mu[0] - 1),
                    abs(A - d * mu[1] + 2),
                    abs(d * (d + 2) * mu[2] - 6 * d * mu[1] + 4),
                    abs(
                        3 * A
                        + 2 * d * (d + 2) * mu[2]
                        - d * (d + 2) * (d + 4) * mu[3] / 3
                        - B
                    ),
                ]
            )
        s_errors.extend(abs(summary_from_data(angles, 96) - summaries(a)))
    assert np.max(abs(raw[1][1:3] - raw[6][1:3])) < 1e-10
    assert abs(raw[1][3] - raw[6][3]) > 0.002
    assert max(errors) < 2e-8 and max(s_errors) < 3e-5, (max(errors), max(s_errors))
    print("Independent angular checks:", len(cases), "pairs, four ambient dimensions.")
    print(
        f"Largest moment residual {max(errors):.3g}, largest transformed expectation residual {max(s_errors):.3g}."
    )
    print("Equal first and second moments, unequal third moments at d=4:")
    for i in (1, 6):
        print("  ", " ".join(f"{z:.10f}" for z in raw[i][1:]))


def check_general():
    x, w = nodes(80)
    for m in range(1, 8):
        r = x[None, :] + np.arange(1, m + 1)[:, None]
        for a, b in [
            (np.zeros(m), np.ones(m)),
            (np.full(m, 0.63), np.linspace(0, 0.7, m)),
            (np.ones(m), np.ones(m)),
            (np.arange(m) % 2, np.zeros(m)),
        ]:
            P, Q = [prod(1 + value / r for value in t) for t in (a, b)]
            h = w / (np.sqrt(r * P * Q) * (np.sqrt(P) + np.sqrt(Q)))
            K = np.stack([(h / r**j).sum(axis=1) for j in range(1, m + 1)], axis=1)
            sign, _ = np.linalg.slogdet(K)
            assert sign == (-1) ** (m * (m - 1) // 2)
            delta = (np.poly(-a) - np.poly(-b))[1:]
            assert (
                np.linalg.norm(summaries(a) - summaries(b) + K @ delta, np.inf) < 8e-15
            )
    print(
        "28 positive-weight matrix identities and determinant signs passed for m=1,...,7."
    )
    # Two positive root lists differing only in their last coefficient.
    for m in range(1, 6):
        A = np.arange(1.0, m + 1)
        p = np.poly(A)
        p[-1] += 0.05
        B = np.sort(np.roots(p))
        assert np.all(np.isreal(B)) and min(B) > 0

        def distances(t, A=A, B=B):
            angle = max(abs(np.arcsin(np.sqrt(t * A)) - np.arcsin(np.sqrt(t * B))))
            return angle, max(abs(summaries(t * A) - summaries(t * B)))

        a, b = distances(0.16 / m)
        c, d = distances(0.08 / m)
        assert 1.38 < a / c < 1.5 and 0.70 < b / d / 2**m < 1.1
    print("Five scaled root-pair tests consistent with the sharp exponent.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use an interpreter with assertions enabled.")
    check_rank_two()
    check_general()
