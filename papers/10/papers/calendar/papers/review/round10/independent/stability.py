"""Offline interval checks of the rank-two stability inequalities.
Uses the actual arcsine moments. See Theorem 3.2 of the paper for the uniform proof.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import isqrt

SCALE = 10**40


def arctan_bounds(m):
    # Alternating series for arctan(1/m), with 32 and 33 terms.
    lo = sum(F((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(32))
    return lo, lo + F(1, 65*m**65)


l5, u5 = arctan_bounds(5)
l239, u239 = arctan_bounds(239)
# Machin's identity
PI_LO, PI_HI = 16*l5-4*u239, 16*u5-4*l239


def root(x):
    k = isqrt(SCALE**2*x.numerator//x.denominator)
    return F(k, SCALE), F(k+1, SCALE)


def moment(h, b, power):
    # Enclose E[(h+b cos(2u))^power] at powers 1/2 and 3/2.
    if h == 0:
        return F(0), F(0)
    if b == h:
        # The nonzero endpoint is 2h. Integrate |cos u| or |cos u|^3.
        lo, hi = root(2*h)
        factor = 2 if power == F(1, 2) else 8*h/3
        return lo*factor/PI_HI, hi*factor/PI_LO
    lo, hi = root(h)
    if power == F(3, 2):
        lo, hi = h*lo, h*hi
    q = (b/h)**2
    total = term = F(1)
    n = 0
    while True:
        # Odd powers vanish, E[cos(2u)^n] / E[cos(2u)^(n-2)] = (n-1)/n.
        # Absolute successive ratios never exceed q, also at n=2.
        n += 2
        term *= q*(power-n+2)*(power-n+1)/n**2
        total += term
        tail = abs(term)*q/(1-q)
        if tail*SCALE < 1:
            assert total > tail
            return lo*(total-tail), hi*(total+tail)


def geometry(pair):
    x, y = pair
    h, b = (x+y)/2, (y-x)/2
    return h, b, moment(h, b, F(1, 2)), moment(h, b, F(3, 2))


if __name__ == "__main__":
    grid = [F(i, 16) for i in (0, 1, 4, 8, 12, 15, 16)]
    states = sorted(map(geometry, combinations_with_replacement(grid, 2)))
    count = 0
    for (h, b, a, c), (H, B, A, C) in combinations(states, 2):
        lower = (C[0]-c[1])/3 if B >= b else A[0]-a[1]
        assert 16*lower >= 4*(H**2-h**2)+abs(B**2-b**2) >= (H-h+abs(B-b))**2
        count += 1
    print(count, "distinct pairs passed including ties, zero and unit endpoints")
    for j in (2, 6, 12, 20, 32, 48):
        s = F(1, 2**j)
        _, _, a, c = geometry((1-2*s, F(1)))
        # The matched list is (A^2, A^2). Its B equals A^3.
        assert 1-a[1]**2 >= s
        assert s*s/3 < c[0]-a[1]**3 <= c[1]-a[0]**3 < s*s/2
    print("Six near-right-angle splits passed through s=2^-48")
