"""Equal first and second moments at fixed frequencies 1 and 11.

Run with Python 3.10+ and assertions. Uses the rank-two moment identity in
the paper. Exact checks use rational turns, root cycles and Laurent
coefficients. The last check refits the printed dates in floating point.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import asin, cos, fsum, pi, sin, sqrt

E = (F(0), F(11, 20), F(13, 20), F(2, 3), F(5, 6), F(17, 20), F(19, 20), F(3, 2))
# F dates are j/4 + b*r, where r=asin(2/pi)/(12*pi) lies in (0,1/24).
SQUARES = ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 0), (3, 1), (6, 0))


def exact_e():
    assert len(E) == 8 and E[0] == 0 and E[-1] == F(3, 2)
    assert all(x < y for x, y in pairwise(E))
    # Restore the initial quarter turn. A common translation just rotates
    # each sine/cosine basis. Integer shifts do nothing at both frequencies.
    turns = sorted((t + F(1, 4)) % 1 for t in E)
    groups = [[t for t in turns if (11 * t - sign * t) % 1 == 0] for sign in (1, -1)]
    assert sorted(groups[0] + groups[1]) == turns
    for group in groups:
        assert len(group) == 4 and sorted((-t) % 1 for t in group) == group
    # The centered cosine is common and nonconstant. Each sine is odd
    # on both groups and changes sign only on the second at frequency 11.
    assert {F(1, 12), F(1, 4)} <= set(turns)
    # In each group the sum of exp(4*pi*i*t) is -1: adding the phase 0
    # produces one full pentagon, or a diameter plus a full triangle.
    def augmented(group):
        return sorted([F(0)] + [(2 * t) % 1 for t in group])

    assert augmented(groups[0]) == [F(j, 5) for j in range(5)]
    assert augmented(groups[1]) == sorted(
        [F(0), F(1, 2)] + [F(1, 6) + F(j, 3) for j in range(3)]
    )
    energies = [(len(g) - F(-1)) / 2 for g in groups]
    assert energies == [F(5, 2), F(5, 2)]  # sine cross product is zero
    print("E: each sine group has energy 5/2. Squared principal cosines 1, 0.")


def square_sum(k):
    # Sum exp(2*pi*i*k*t) as a Laurent polynomial in z=exp(2*pi*i*r).
    # Count powers of i separately. Opposite fourth roots cancel.
    counts = Counter((k * b, (k * j) % 4) for j, b in SQUARES)
    out = {}
    for n in {key[0] for key in counts}:
        assert counts[n, 1] == counts[n, 3]
        real = counts[n, 0] - counts[n, 2]
        if real:
            out[n] = real
    return out


def exact_f():
    assert len(SQUARES) == 8 and SQUARES[0] == (0, 0) and SQUARES[-1] == (6, 0)
    for (j, a), (k, b) in pairwise(SQUARES):
        # Linear gaps are positive inside the open interval of possible r.
        gaps = [F(k - j, 4) + (b - a) * t for t in (0, F(1, 24))]
        assert min(gaps) >= 0 and max(gaps) > 0
    # Complex columns exp(+-2*pi*i*f*t)/sqrt(8) are centered orthonormal
    # bases of the complexified real planes. The cross block has diagonal
    # zero and off-diagonal entries S_12/8 and its conjugate.
    assert all(square_sum(k) == {} for k in (1, 11, 2, 22, 10))
    assert square_sum(12) == {0: 4, 12: 4}
    prod = Counter()
    for j, a in square_sum(12).items():
        for k, b in square_sum(-12).items():
            prod[j + k] += F(a * b, 64)
    # (2 + z^12 + z^-12)/4 = 1 - sin^2(12*pi*r) = 1 - 4/pi^2.
    assert dict(prod) == {0: F(1, 2), 12: F(1, 4), -12: F(1, 4)}
    print("F: both squared principal cosines equal 1 - 4/pi^2.")


def moments():
    # Coefficients in u=1/pi. A=E sqrt(T), B=E T^(3/2).
    # For E use the integrals of sin and sin^3 on [0,pi] divided by pi.
    # For F the square root is the constant 2u.
    def raw(a, b):
        d = 7
        mean = [F(2 * (j == 0) + x, d) for j, x in enumerate(a)]
        second = [(6 * d * x - 4 * (j == 0)) / (d * (d + 2)) for j, x in enumerate(mean)]
        third = [
            3 * (3 * x + 2 * d * (d + 2) * y - z) / (d * (d + 2) * (d + 4))
            for x, y, z in zip(a, second, b)
        ]
        return mean, second, third

    left = raw([0, 2, 0, 0], [0, F(4, 3), 0, 0])
    right = raw([0, 2, 0, 0], [0, 0, 0, 8])
    assert left[:2] == right[:2]
    assert [7 * x for x in left[0]] == [2, 2, 0, 0]
    assert [63 * x for x in left[1]] == [8, 12, 0, 0]
    assert [693 * (x - y) for x, y in zip(right[2], left[2])] == [0, 4, 0, -24]
    print("Common mean 2(1+1/pi)/7 and second moment (8+12/pi)/63.")
    print("Third moment F minus E = 4(pi^2-6)/(693*pi^3) > 0 since pi > 3.")


def floating(dates, g=11):
    def dot(x, y):
        return fsum(a * b for a, b in zip(x, y))

    def plane(f):
        basis = []
        for func in (cos, sin):
            x = [func(2 * pi * f * t) for t in dates]
            avg = fsum(x) / len(x)
            x = [a - avg for a in x]
            for v in basis:
                d = dot(v, x)
                x = [a - d * b for a, b in zip(x, v)]
            norm = sqrt(dot(x, x))
            assert norm > 1e-6
            basis.append([a / norm for a in x])
        return basis

    p, q = plane(1), plane(g)
    a, b, c, d = [dot(x, y) for x in p for y in q]
    return a * a + b * b + c * c + d * d, (a * d - b * c) ** 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    exact_e()
    exact_f()
    moments()
    r = asin(2 / pi) / (12 * pi)
    dates = [j / 4 + b * r for j, b in SQUARES]
    v = 1 - 4 / pi**2
    for times, pair in [(list(map(float, E)), (1, 0)), (dates, (2 * v, v**2))]:
        assert max(abs(x - y) for x, y in zip(floating(times), pair)) < 1e-12
    assert abs(floating(dates, g=9)[0] - 2 * v) > 1e-2
    print("Direct centered fits and changed-frequency control passed at span 3/2.")
