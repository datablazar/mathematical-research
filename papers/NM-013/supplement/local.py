"""Arithmetic stress tests for local recovery. No numerical Fourier inversion.

The moment model replaces the test by a signed atomic quadrature and the
smooth functions by a Lagrange dual basis. The tail test is an exponent
budget. Neither checks the uniform constants in the analytic estimates.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod, comb
from random import Random


def check(cond):
    if not cond:
        raise AssertionError("local recovery check failed")


def atom_weights(nodes, x):
    """Evaluate all Lagrange basis polynomials at x."""
    return [prod((x - a)/(k - a) for a in nodes if k != a) for k in nodes]


def moment_split():
    rng = Random(1212)
    count = wrong = 0
    for degree in range(1, 8):
        grid = [Q(2*j - degree, degree) for j in range(degree+1)]
        inputs = [(Q(rng.randrange(-10, 11), 10), Q(rng.randrange(-10, 11), 10),
                   Q(rng.randrange(-6, 7), 7)) for _ in range(5)]
        inputs.append((Q(0), Q(0), -sum(c for x, y, c in inputs)))
        for w, v in [(1, 1), (1, 2), (2, 3), (1, 8), (7, 3)]:
            basis = [(atom_weights(grid, x / 8**w),
                      atom_weights(grid, y / 8**v), c) for x, y, c in inputs]
            mass = {(x, y): sum(ax[i]*ay[j]*c for ax, ay, c in basis)
                    for i, x in enumerate(grid) for j, y in enumerate(grid)}
            check(sum(mass.values()) == 0)
            for a, b in product(range(degree+1), repeat=2):
                if a+b > degree:
                    continue
                mu = sum(c * x**a * y**b for x, y, c in inputs)
                child = sum(c*x**a*y**b for (x, y), c in mass.items())
                check(8**(a*w+b*v)*child == mu)
                if a+b:
                    check(abs(child) <= abs(mu)/8)
                wrong += 8**(a+b)*child != mu
                count += 1
    check(wrong > 0)
    print(f"Moment splitting. {count} moments, {wrong} failures using unweighted scaling.")


def bounds():
    cases = 0
    for lam, degree, inv in product([(1, 1), (1, 2), (2, 3), (1, 8),
                                     (2, 5, 7), (1, 3, 6, 9, 12)],
                                    (1, 2, 9, 64), (1, 2, 4, 16, 64, 512)):
        D, L, d = sum(lam), max(lam), len(lam)
        zeta = Q(1, inv)
        P = D+10
        M = D+(d+3)*L+degree+5
        # Choose integers strictly beyond each threshold.
        order = max(D + L*(M+degree)+2, (P+D+L*M+3)*(inv+1)+1)
        moments = L*order + degree + L + 1
        for r in (1, degree):
            check(D-r+moments-L*order > 0)
            check(D-r+L*(M+degree)-order < -1)
        check(D+L*M+1-order*zeta/(1+zeta) < -P-2)
        check(D-M+(d+2)*L < 0)
        check(d-P < 0)
        cases += 1
    print(f"Two Fourier tails, rescaled remainder and common envelope. {cases} exact budgets.")


def branches():
    # At the limiting successor bounds, all words arriving at time k
    # must have total weight no larger than 4^{-k}. Missing a lag factor
    # is detected by an independent count using binomial multiplicities.
    checked = wrong = 0
    for h in (1, 2, 3, 6, 14, 40):
        states = [Q(1)]
        for k in range(1, 141):
            nxt = states[k-1]/8
            if k >= h:
                nxt += states[k-h]/(2*4**h)
            terms = [(k-h*j, j) for j in range(1+k//h)]
            direct = sum(Q(comb(i+j, j), (2*4**h)**j * 8**i) for i, j in terms)
            broken = sum(Q(comb(i+j, j), 8**(i+j)) for i, j in terms)
            check(0 < nxt == direct <= Q(1, 4**k))
            wrong += broken > Q(1, 4**k)
            states.append(nxt)
            checked += 1
    check(wrong > 0)
    print(f"Delayed recurrence. {checked} coefficients, {wrong} violations without the long discount.")


def dini():
    # Nonnegative increments grouped at a later time. The rearranged
    # total charge equals the tail sum with the first terms omitted.
    for length in (0, 1, 2, 10, 100, 300):
        masses = [Q(1, (k+1)**3) for k in range(length+1)]
        tails = [sum(masses[k+1:]) for k in range(length+1)]
        check(sum(tails) == sum(i*v for i, v in enumerate(masses)))
        for delay in (0, 1, 3, 12, 209):
            charge = sum(max(delay, i)*v for i, v in enumerate(masses))
            check(charge == delay*sum(masses) + sum(tails[delay:]))
    print("Boundary masses. Tail sums and grouping verified at 30 lengths and delays.")


if __name__ == "__main__":
    moment_split()
    bounds()
    branches()
    dini()
