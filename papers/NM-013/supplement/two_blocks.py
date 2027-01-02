"""Independent finite tests for the two constructions in peaks.tex. Standard library only.
The band test uses actual m,n,R and only the first two indices. Powers of R and
all weights and Fourier coefficients are exact. The tests do not certify asymptotics.
"""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def ceil_lg(n):
    return (n - 1).bit_length()


def binexp(z):
    """Floor(log2(z)), positive rational."""
    k = z.numerator.bit_length() - z.denominator.bit_length()
    return k - (z < F(2) ** k)


def check_field(f, g, p, r):
    keys = (f.keys() | g.keys()) - {(0, 0)}
    assert f.get((0, 0), 0) == 0 and g[(0, 0)] == 1
    for z in (f, g):
        assert all(z.get((-x, -y), 0) == a for (x, y), a in z.items())
    errors = sum(
        x**p * f.get((x, y), 0) + y**r * g.get((x, y), 0) != 0 for x, y in keys
    )
    return len(keys), errors


def normdiff(f, f0):
    return sum(abs(f.get(k, 0) - f0.get(k, 0)) for k in f.keys() | f0.keys())


def band(p, r, l1, l2, tiny):
    d = p * l1
    assert d == r * l2
    m, n = 4, 4 ** (2 * p + 2)
    R = 2 ** ceil_lg(n**8)
    delta = F(1, n * R ** (2 * d + 4) if tiny else n)
    # Fourier coefficients of 1 + F_m/sqrt(m) and its normalised square.
    B = {h: F(m - abs(h), m * 2) + (h == 0) for h in range(1 - m, m)}
    A = defaultdict(F)
    for (h, a), (k, b) in product(B.items(), repeat=2):
        A[h + k] += a * b
    assert A[0] == 1 + F(2, 2) + F(2 * m * m + 1, 3 * m * m)
    c2 = A[0]
    A = {h: v / c2 for h, v in A.items()}
    assert delta * sum(h**p * v for h, v in A.items()) < 1 / c2
    f, g = defaultdict(F), defaultdict(F, {(0, 0): F(1)})
    u, v = defaultdict(F), defaultdict(F, {(0, 0): F(1)})
    for j in (1, 2):
        kappa = R ** (2 * j - 1)
        K, L = kappa**l1, kappa**l2
        past = dict(g)
        # Build independent ideal recurrences and corrected Fourier increments.
        g.clear()
        for ((x, y), a), (h, b) in product(past.items(), A.items()):
            X = x + h * K
            g[X, y] += a * b
            if h:
                weight = a * b / (h * K) ** p
                u[X, y] -= y**r * weight
                v[X, y] += X**p * weight
            for Y in (y - L, y + L):
                weight = delta * a * b / 2
                f[X, Y] += weight
                if h:
                    g[X, Y] -= h**p * weight
                u[X, Y] += Y**r * weight / kappa**d
                v[X, Y] -= X**p * weight / kappa**d
    total, bad = check_field(u, v, p, r)
    _, raw_bad = check_field(f, g, p, r)
    assert not bad and raw_bad > 0
    weighted = normdiff(u, f) / delta + normdiff(v, g)
    target = F(n**2 * m**2, R)
    assert weighted <= target
    # The first horizontal correction at X=K_2+K_1, Y=L_1 is proportional to
    # delta. Giving that past mode the stale amplitude 1/n breaks the estimate.
    X, Y = R ** (3 * l1) + R**l1, R**l2
    assert f.get((X, Y), 0) == 0 and u[X, Y] / delta == A[1] ** 2 / (2 * R ** (2 * d))
    stale = u[X, Y] / (n * delta**2)
    if tiny:
        assert stale > 1 and stale > target
    print(
        "band",
        (p, r, l1, l2),
        "lg_delta",
        binexp(delta),
        "modes",
        total,
        "bad",
        bad,
        "raw_bad",
        raw_bad,
        "lg_weighted",
        binexp(weighted),
        "lg_target",
        binexp(target),
        "lg_stale",
        binexp(stale),
    )
    return weighted


def sweep(p, r, l1, l2):
    d, n = p * l1, 32
    assert d == r * l2
    R = 2 ** ceil_lg(n**8)
    A = {0: F(1), 1: F(2, 3), -1: F(2, 3), 2: F(1, 6), -2: F(1, 6)}
    g = {0: F(1)}
    f, err = defaultdict(F), defaultdict(F)
    for j in (1, 2):
        K, L = R ** ((2 * j - 1) * l1), R ** ((2 * j) * l2)
        g = {x + h * K: a * b for (x, a), (h, b) in product(g.items(), A.items())}
        assert len(g) == 5**j
        for X, a in g.items():
            for h in range(1 - n, n):
                if not h:
                    continue
                w = F(n - abs(h), n * n)
                f[X, h * L] += w * a
                err[X, h * L] -= w * (X**p * a) / (L**r * h**r)
    raw = {(x, 0): a for x, a in g.items()}
    total, bad = check_field(f, raw | err, p, r)
    _, raw_bad = check_field(f, raw, p, r)
    cost = sum(map(abs, err.values()))
    # Direct l1 coefficient bound for just these two indices.
    assert cost <= F(4 * 3**p * (3 + 9), n * R**d)
    assert not bad and raw_bad > 0
    print(
        "sweep",
        (p, r, l1, l2),
        "modes",
        total,
        "bad",
        bad,
        "raw_bad",
        raw_bad,
        "lg_correction",
        binexp(cost),
    )


def jumps():
    # For these lists all nonnegative monotone tests are nonnegative linear
    # combinations of threshold tests. Try both inclusions at every node.
    cases = checks = failure_controls = 0
    c0, C0 = F(1, 128), 32
    for b, off, lam in product((40, 64, 127, 255), (-1, 0, 1), (1, 2, 5, 13)):
        n = 2**b + off
        M = n.bit_length() - 1
        K = 2 * M  # stress the extension beyond the initial M terms
        c = c0 / 2**lam
        dyadic = [F(1, 2**k) for k in range(1, K + 1)]
        listed = [F(1, 2)]
        ell = F(1)
        while n * ell >= C0:
            if ell <= c0:
                listed.append(c / (n * ell))
            ell /= 2**lam
        assert len(listed) > 1
        gap = 12 + 2 * lam
        # In moduli.tex we need comparable upper nodes, since omega(t)/t
        # may oscillate. Test L=M+9, i.e. n smaller than 2**L by a fixed
        # factor. For threshold jumps sum 1/t over accepted nodes exactly.
        L = M + 9
        values = sorted(set(dyadic + listed))
        # Counterexample when omitting the constant-direction argument.
        assert sum(x >= F(1, 2) for x in listed[1:]) == 0 and dyadic[0] == F(1, 2)
        failure_controls += 1
        cases += 1

        def suffix(seq, weighted):
            xs = sorted(seq)
            sums = [F(0)] * (len(xs) + 1)
            for i in range(len(xs) - 1, -1, -1):
                sums[i] = sums[i + 1] + (1 / xs[i] if weighted else 1)
            return lambda t, b: sums[b(xs, t)]

        first = suffix(dyadic[:M], False)
        full = suffix(dyadic, False)
        ref = suffix(listed, False)
        ratio = suffix(dyadic[:L], True)
        rev = suffix(listed, True)
        for t in values:
            for bisection in (bisect_left, bisect_right):
                jump = (t, bisection)
                assert first(*jump) <= gap * ref(*jump)
                assert full(*jump) <= 2 * first(*jump)
                assert ratio(*jump) <= gap * 2**gap * rev(*jump)
                checks += 1
    print(
        "jump lists",
        cases,
        "thresholds",
        checks,
        "lost_endpoint_controls",
        failure_controls,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Two-block exact tests and monotone jumps")
    for args in ((2, 2, 1, 1), (4, 2, 1, 2), (2, 4, 2, 1), (6, 4, 2, 3)):
        ordinary = band(*args, False)
        tiny = band(*args, True)
        assert tiny <= 2 * ordinary
        sweep(*args)
    jumps()
    print("PASS")
