"""Exact cross-check of the rank-two population bound. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def excess(x, y):
    # A nonnegative decomposition on [0,1]^2, independent of concavity.
    return (3*x*(1-x) + 3*y*(1-y) + x*(1-y) + 5*y*(1-x))


def check():
    # The bivariate quadratic identity is determined on this 3 by 3 grid.
    points = [Q(0), Q(1, 2), Q(1)]
    for x, y in product(points, repeat=2):
        assert excess(x, y) == 4*(x+2*y)-3*(x+y)**2
    # For ANY distribution of X in [0,1], T = X^2. Check the exact slack
    # identity on asymmetric and degenerate rational test laws.
    for values in product([Q(i, 4) for i in range(5)], repeat=3):
        def mean(fn):
            return sum(w*fn(x) for x, w in zip(values, (1, 2, 4))) / 7
        a = mean(lambda x: x)
        b = mean(lambda x: x**3)
        h = mean(lambda x: x*x)
        v = mean(lambda x: (x*x-h)**2)
        slack = 3*(h-a*a)**2 + mean(lambda x: (x-a)**2*excess(x, a))
        assert 4*(b-a**3)-3*v == slack >= 0
        assert (b == a**3) == (len(set(values)) == 1)
    # E cos^(2j) u is the constant Fourier coefficient. Expand at
    # T = 1 - delta cos^2 u, by the binomial recurrence, through order 2.
    def coeff(p, order=2):
        terms = [Q(1)]
        for j in range(1, order+1):
            terms.append(terms[-1]*(j-1-p)/j)
        return [c*comb(2*j, j)/4**j for j, c in enumerate(terms)]
    a, b = coeff(Q(1, 2)), coeff(Q(3, 2))
    cube = [sum(a[i]*a[j]*a[n-i-j] for i in range(n+1)
                for j in range(n-i+1)) for n in range(3)]
    assert Q(3, 4)*(Q(3, 8)-Q(1, 2)**2) == Q(3, 32)
    assert [u-v for u, v in zip(b, cube)] == [0, 0, Q(3, 32)]
    # A feasible near-orthogonal case disproves 1/10. From j=2 onward
    # the binomial coefficient magnitudes are below 1 and decrease.
    delta = Q(1, 64)
    def series(p):
        return sum(v*delta**j for j, v in enumerate(coeff(p, 8)))
    error = delta**9 / (1-delta)
    first = series(Q(1, 2))
    third = series(Q(3, 2))
    lower = (third-error-(first+error)**3)/delta**2
    upper = (third+error-(first-error)**3)/delta**2
    assert Q(3, 32) < lower < upper < Q(1, 10)
    print("At delta = 1/64 the ratio lies strictly between 3/32 and 1/10.")
    print("125 test laws, nonnegative slack identity and sharp coefficient 3/32 checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
