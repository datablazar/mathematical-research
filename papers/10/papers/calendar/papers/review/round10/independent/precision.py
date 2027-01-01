"""Exact integer-d certificate for the rank-two confidence radii.

Run with python3 -B. The polynomial proof uses seven consecutive dimensions,
rather than a computer algebra simplifier or a scan over the parameter range.
"""
from fractions import Fraction as F
from math import factorial, prod


# Coefficients of p_i w^i, p_i=d(d+2)...(d+2i-2).
G = (-2, 1)
J = (2, -5, F(5, 3), F(-1, 9))
UNCORRECTED = (F(-14, 3), 5, 0, F(-1, 9))
H = (4, -6, 1, 0)


def rising(d, i):
    return prod(d + 2*j for j in range(i))


def marginal(d, i):
    return F(2**i * factorial(i), rising(d, i))


def squared(d, coeffs):
    return sum(a*b*rising(d, i)*rising(d, j)*marginal(d, i+j)
               for i, a in enumerate(coeffs) for j, b in enumerate(coeffs))


def closed_form(d):
    poly = 27*d**4 - 236*d**3 + 2548*d**2 - 5264*d + 5760
    return F(4*(d-2)*poly, 3*rising(d+2, 5))


def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out


def bound_certificate(coeffs, bound):
    # Each summand after clearing p_6 has degree at most six. Hence the
    # Newton polynomial in binom(d-4,i), i=0,...,6 is exact for all d.
    gaps = [rising(d, 6) * (bound-squared(d, coeffs)) for d in range(4, 11)]
    newton = differences(gaps)
    assert all(a >= 0 for a in newton)
    return ", ".join(map(str, newton))


def log_interval(x):
    # log((1+x)/(1-x)), bounding the positive tail geometrically.
    n = 20
    lower = 2*sum(x**(2*j+1)/(2*j+1) for j in range(n))
    return lower, lower + 2*x**(2*n+1)/((2*n+1)*(1-x*x))


def atan_interval(x):
    lower = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
    return lower, lower + x**33/33


def cutoffs():
    # log(80) = 6 log(2) + log(5/4), and Machin's formula for pi.
    l2, h2 = log_interval(F(1, 3))
    l54, h54 = log_interval(F(1, 9))
    lo, hi = 6*l2+l54, 6*h2+h54
    a, b = atan_interval(F(1, 5))
    c, e = atan_interval(F(1, 239))
    pi_lo, pi_hi = 16*a-4*e, 16*b-4*c
    assert 646156 < 147456*lo < 147456*hi < 646157
    lower = 64*lo/(1-2/pi_hi)**2
    upper = 64*hi/(1-2/pi_lo)**2
    assert 2123 < lower < upper < 2124


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use an interpreter with assertions enabled.")
    assert J == tuple(a+F(5, 3)*b for a, b in zip(UNCORRECTED, H))
    for d in range(4, 11):
        assert squared(d, J) == closed_form(d)
        coefficients = (8570880, 4604160, 953920, 95040, 4400)
        assert 3*rising(d+2, 5)*(36-closed_form(d)) == sum(
            a*(d-4)**i for i, a in enumerate(coefficients))
        assert squared(d, G) == F(4*(d-2), d+2)
        for coeffs in (G, H, J):
            assert sum(a*rising(d, i)*marginal(d, i) for i, a in enumerate(coeffs)) == 0
    # Orthogonal 2-planes in dimension 4 give W uniform on [1/2,1].
    def orthogonal(coeffs):
        return sum(a*rising(4, i)*(2-F(1, 2**i))/(i+1) for i, a in enumerate(coeffs))
    assert [orthogonal(v) for v in (G, H, J)] == [1, 0, F(1, 3)]
    print("G and J marginal formulas and both endpoint means passed.")
    print("Newton coefficients for p_6 times (36 - E J^2):", bound_certificate(J, 36))
    assert squared(1000, UNCORRECTED) > 36
    print("Removing the quadratic correction breaks the marginal bound at d=1000.")
    for v, tuning, radius in [(8, F(1, 2), 4), (72, F(1, 6), 12)]:
        assert tuning**2 == F(2, v) and radius**2 == 2*v
        assert -tuning*radius + v*tuning**2/2 == -1
        assert -tuning*radius/2 + v*tuning**2/2 == 0
    print("Both tail exponents passed. Halving either radius loses the bound.")
    cutoffs()
    print("95% first strict diameter improvement: 646157 (arcsin), 2124 (arccos).")
