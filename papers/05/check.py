"""Exact finite checks for the transfer and directional observations in 05."""

from fractions import Fraction
from itertools import product


def transfer(base):
    # Each P_j has frequencies indexed by signed digits. The coefficient
    # of exp(i e.s) after integrating the positive kernel is the sum over
    # digits d with identical torus frequency, weighted by both expansions.
    n = 4
    modes = [(base**j, (-base)**j) for j in range(n)]
    digits = list(product((-1, 0, 1), repeat=n))
    freq = {d: tuple(sum(a*b for a, b in zip(d, axis)) for axis in zip(*modes))
            for d in digits}
    weight = {d: Fraction(1, 2**sum(map(abs, d))) for d in digits}
    wrong = 0
    for j in range(n + 1):
        for e in digits:
            actual = weight[e] * sum(weight[d] for d in digits
                                     if not any(d[j:]) and freq[d] == freq[e])
            expected = 0 if any(e[j:]) else weight[e] ** 2
            wrong += actual != expected
    return wrong


def observations():
    # Two-point fields, with twice the diagonal readings to avoid halves.
    # a, b, c are the pure, mixed and other pure entries of the Hessian.
    fields = list(product(range(-1, 2), repeat=2))
    count = 0
    for a, b, c in product(fields, repeat=3):
        plus = tuple(x + 2*y + z for x, y, z in zip(a, b, c))
        minus = tuple(x - 2*y + z for x, y, z in zip(a, b, c))
        for k in range(5):
            # Probability k/4 on +45 degrees and 1-k/4 on -45 degrees.
            raw = tuple(k*x + (4-k)*y for x, y in zip(plus, minus))
            for norm in (lambda v: sum(map(abs, v)), lambda v: max(map(abs, v))):
                x, y = norm(b), norm(a) + norm(c)
                separate = k*norm(plus) + (4-k)*norm(minus)
                assert abs(separate - 8*x) <= 8*y
                assert abs(norm(raw) - 2*abs(2*k-4)*x) <= 8*y
                if k == 2 and y == 0 and x:
                    assert norm(raw) == 0 and separate == 8*x
                count += 1
    return count


if __name__ == "__main__":
    assert transfer(5) == 0
    # Base one repeats modes after two steps and breaks dissociation.
    failures = transfer(1)
    assert failures > 0
    print("Transfer, 405 exact coefficients verified. Repeated-mode control failures", failures)
    print("Directional averages, paired checks of the two bounds", observations())
