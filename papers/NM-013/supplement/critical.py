"""Exact controls on the sign test and the estimates close to L1.

Only the standard library is needed. These finite calculations test identities,
small Fourier examples and scale budgets, not asymptotic analytic assertions.
"""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("exact sign-test check failed")


def polynomial(roots):
    """Ascending coefficients of the finite difference polynomial."""
    c = [F(1)]
    for k in roots:
        c = [a - b / (2**k) for a, b in zip(c + [F(0)], [F(0)] + c)]
    return c


def filters():
    cases = missing = 0
    for a, p in product(range(2, 14), range(2, 33, 2)):
        # Independently select all formal half-line jets that obstruct either
        # vanishing to order p or parity through order 2a-2 after division.
        roots = [j for j in range(p + 2 * a - 1)
                 if (j < p or j % 2) and (j % 2 == 0 or j >= 2 * a - 1)]
        expected = [*range(0, p, 2), *range(2 * a - 1, 2 * a + p - 2, 2)]
        require(sorted(expected) == roots and len(roots) == p)
        c = polynomial(roots)
        for j in range(p + 2 * a + 1):
            jet = sum(d * 2**(j * i) for i, d in enumerate(c))
            require((jet == 0) == (j in roots))
        # Omitting one factor is detectable at its own jet.
        for j in roots:
            alt = polynomial([r for r in roots if r != j])
            require(sum(d * 2**(j * i) for i, d in enumerate(alt)) != 0)
            missing += 1
        cases += 1
    print(f"Filters. {cases} pairs of orders, {missing} deleted-factor controls.")


def lift(p, q, m, n):
    """Construct the polynomial, including all modulations, with zero phases.

    Small m,n deliberately force mixed terms. The perturbation and separation
    use an independent large auxiliary size N0. They need not realise the
    limiting lower estimate. The degree budgets are checked separately.
    """
    l1, l2 = q // gcd(p, q), p // gcd(p, q)
    n0 = m ** (2 * p + 2)
    delta = F(1, n0)
    scale = 2 ** ((n0**8 - 1).bit_length())
    A = {h: F(m - abs(h), 2 * m) if h else F(1) for h in range(1 - m, m)}
    require(delta * sum(abs(h)**p * v for h, v in A.items()) < F(1, 4))
    g = {(0, 0): F(1)}
    corrected = {(0, 0): (F(0), F(1))}
    ideal = {(0, 0): (F(0), F(1))}
    families = [0, 0]
    broken = 0
    for j in range(1, n + 1):
        K = scale**j
        k, t = K**l1, K**l2
        require(k**p == t**q)
        next_g = dict(g)
        for (x, y), c in g.items():
            require(2 * abs(x) < k and 2 * abs(y) < t)
            for h, b in A.items():
                for eps in (-1, 0, 1):
                    if h == eps == 0:
                        continue
                    X, Y = x + h * k, y + eps * t
                    key = (X, Y)
                    require(key not in corrected)
                    if eps == 0:
                        d = c * b
                        v = (F(0), d)
                        w = (-d * Y**q / (h * k)**p, d * X**p / (h * k)**p)
                        families[0] += 1
                    else:
                        d = c * b * delta / 2
                        v = (d, -d * h**p)
                        w = (d * Y**q / t**q, -d * X**p / k**p)
                        families[1] += 1
                    # The unmodified T uses A_p with *positive* symbol h^p.
                    if v[1]:
                        require(key not in next_g)
                        next_g[key] = v[1]
                    require(X**p * w[0] + Y**q * w[1] == 0)
                    broken += X**p * v[0] + Y**q * v[1] != 0
                    corrected[key], ideal[key] = w, v
        require(next_g[0, 0] == 1)
        require({k: v[1] for k, v in ideal.items() if v[1]} == next_g)
        g = next_g
    for (x, y), w in corrected.items():
        require(corrected[-x, -y] == w and ideal[-x, -y] == ideal[x, y])
        require(abs(x) <= 2 * m * k and abs(y) <= 2 * t)
    require(sum(families) == len(corrected) - 1 and 0 < broken < sum(families))
    return tuple(families + [broken])


def spectra():
    tot = [0, 0, 0]
    pairs = [(2, 2), (4, 2), (2, 4), (6, 4), (4, 6), (12, 2)]
    for p, q in pairs:
        counts = lift(p, q, 3, 3)
        tot = [a + b for a, b in zip(tot, counts)]
    print(f"Six exact Fourier lifts. {tot[0]} axial-centre and {tot[1]} modulated modes.")
    print(f"Without correction {tot[2]} violations. With correction zero.")


def budgets():
    count = 0
    for p in (2, 4, 6, 12, 20):
        for eta in (F(1), F(1, 2), F(1, 4)):
            for exponent in (2 * p + 2, 8 * p + 9, 20 * p + 23, 60 * p + 67):
                # n=2^exponent makes all scale choices exact. Bisect for floor roots.
                n = 2**exponent
                a = 2 ** (exponent // (2 * p + 2))
                b = 2 * a
                while b - a > 1:
                    middle = (a + b) // 2
                    if middle ** (2 * p + 2) <= n:
                        a = middle
                    else:
                        b = middle
                m = a
                logR = 8 * exponent * eta.denominator
                R = 2**logR
                require(m**(2*p+2) <= n and (m + 1)**(2*p+2) > n)
                require(m**(p+1) <= isqrt(n))
                require(n**3 * exponent * m**2 < R)
                require((n**2 * exponent)**eta.denominator * m < R)
                for e in (1, 2, 3, 5):
                    for l in range(1, exponent // (2*p+2) + 1):
                        if 2**(l*e) <= m // 2:
                            require(R >= 2**(l+1))
                            # Radius r=2^-l, admissible spacing and scale.
                            require(F(1, 2**(l*e)) >= F(2, m))
                count += 1
    print(f"Scale budgets. {count} power-of-two examples, including rough densities.")


def near_one():
    # q = 1 + 1/d. Set r=x^(2d), a=y^(2d), so every root below is rational.
    count = 0
    vals = (F(0), F(1, 3), F(4, 5), F(1), F(1001, 1000), F(2))
    for d, x, y in product((1, 2, 4, 8, 16, 64, 256), vals, vals):
        r, a = x**(2*d), y**(2*d)
        q = F(d + 1, d)
        gap = r*x*x - a*y*y - q*y*y*(r - a)
        require(r*(x - y)**2 <= gap)
        require((x**(d+1) - y**(d+1))**2 <= d*gap)
        require(r*x*x <= q*r*y*y + gap)
        if x == 0 or y == 0:
            require(gap >= 0)
        count += 1
    # At q=1 the first two inequalities reduce to 0 <= 0 for all radii.
    print(f"Powers. {count} rationally parametrised tangent checks, d up to 256.")


def paths():
    rng = Random(9403)
    # A complete nonstationary binary tree with non-uniform node probabilities.
    # P,N are arbitrary submartingales made by subtracting nonnegative drifts.
    # X has no drift restriction. Its square root is rational by construction.
    events = mixed = paths_checked = 0
    for depth in range(1, 8):
        for _ in range(24):
            nodes = 2**depth
            tree = range(1, nodes)
            bias = {i: F(rng.randrange(1, 10), 10) for i in tree}
            prob = {1: F(1)}
            for i in tree:
                prob[2*i] = prob[i]*bias[i]
                prob[2*i+1] = prob[i]*(1-bias[i])

            def cond(data, i):
                return bias[i]*data[2*i] + (1-bias[i])*data[2*i+1]

            def sub():
                data = {i: F(rng.randrange(18)) for i in range(nodes, 2*nodes)}
                for i in reversed(tree):
                    data[i] = cond(data, i)*F(rng.randrange(5, 11), 10)
                return data

            P, N = sub(), sub()
            W = {i: F(rng.randrange(12), rng.randrange(1, 6))
                 for i in range(1, 2*nodes)}
            X = {i: w*w for i, w in W.items()}
            drift = sum(prob[i]*abs(cond(X, i)-X[i]) for i in tree)
            energy = sum(prob[i]*(W[i]-W[i//2])**2 for i in range(2, 2*nodes))
            charge = maximum = distance = F(0)
            hits = 0
            for i in range(nodes, 2*nodes):
                branch = [i >> k for k in range(depth + 1)]
                if any(P[j] <= N[j] for j in branch):
                    hits += 1
                    charge += prob[i]*P[i]
                distance += prob[i]*(W[i]-W[1])**2
                maximum += prob[i]*max(X[j] for j in branch)
                paths_checked += 1
            budget = min(P[1], N[1]) + sum(
                prob[i]*(cond(P, i)-P[i]+cond(N, i)-N[i]) for i in tree)
            require(charge <= budget)
            require(distance <= 2*drift + 4*energy)
            require(maximum <= 2*X[1] + 2*drift + 4*energy)
            events += 1
            mixed += 0 < hits < nodes
    require(mixed > 20)
    print(f"Overlap, running maxima and endpoint bridge. {events} trees, "
          f"{paths_checked} paths, {mixed} nontrivial hit sets.")
    # Omitting the two drifts can be fatal: P_0=N_0=0 and P_1=N_1=1.
    require(min(0, 0) < 1)


def moving():
    bad = 0
    for n in range(40):
        D = [F((-1)**k, k+1) for k in range(n+1)]
        L = [F(k+1, 2**k) for k in range(n+1)]
        ann = sum(D[k]*(L[k] - L[k+1]) for k in range(n))
        change = sum((D[k]-D[k+1])*L[k+1] for k in range(n))
        require(D[0]*L[0] == ann + change + D[n]*L[n])
        bad += D[0]*L[0] != ann - change + D[n]*L[n]
    require(bad >= 38)
    print(f"Summation by parts. {bad}/40 failures after reversing the direction term.")


if __name__ == "__main__":
    filters()
    spectra()
    budgets()
    near_one()
    paths()
    moving()

