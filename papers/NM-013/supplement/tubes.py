"""Independent exact stress checks. Requires only Python 3.11+."""

from fractions import Fraction as F
from itertools import product
from math import comb
from functools import cache


def require(ok):
    if not ok:
        raise AssertionError("adversarial check failed")


def log_bracket(m):
    """Rational bounds on log(m) for 1<=m<=2 using 2 atanh(z)."""
    z = (m - 1) / (m + 1)
    require(0 <= z <= F(1, 3))
    lo = 2 * sum(z**j / j for j in range(1, 34, 2))
    return lo, lo + 2 * z**35 / (35 * (1 - z * z))


@cache
def scaled_log(m):
    k = m.bit_length() - 1
    u, v = log_bracket(F(2))
    x, y = log_bracket(F(m, 2**k))
    return 64 * (k * u + x), 64 * (k * v + y)


def cell(m):
    x, y = scaled_log(m)
    require(x // 1 == y // 1)
    return x // 1


def collisions():
    # Evaluate tube membership exactly for the symmetric parabola arms.
    # A nearby point exists iff the image of the allowed x interval meets the y interval.
    # Tube radius two, including both boundary endpoints.
    def close(u, v, c):
        return (
            c * max(0, abs(u) - 2) ** 2 <= abs(v) + 2
            and c * (abs(u) + 2) ** 2 >= abs(v) - 2
        )

    # For beta=2, 1<=|c|<=2 and delta>12 the error in g is at most 31/delta.
    # g'=2, X=2, t=1/64, A=10000, cell modulus 1024. All integer witnesses
    # below survive the cell congruence, defeating a partition by residues alone.
    data = hits = 0
    worst = F(0)
    for p in [1, 2, 5, 10, 12, 20, 40, 80, 128, 256]:
        q = 1 + F(2, 2**p)
        lo, hi = scaled_log(1 + 2**p)
        for h in [2**14, 2**15, 1024 * 37, 2**18]:
            a0 = h * (1 + 2**p)
            u = a0 - h
            require(a0 * a0 - h * h == q * u**2)
            for eps1, eps2 in product(range(-2, 3), repeat=2):
                # Test actual points, both within 2 of a common arm. The two
                # observations have cell residues (0,2) modulo 1024.
                a, b = a0 + eps1, h + eps2
                y = a0 * a0 + 2 * a0 * eps1 + 2
                yp = h * h + 2 * h * eps2 + 2
                require(abs(a * a - y) <= 2 and abs(b * b - yp) <= 2)
                require(u % 1024 == (y - yp) % 1024 == 0)
                data += 1
                if not close(u, y - yp, q):
                    continue
                d = a - b
                x = F(b, d)
                root = (q - 1) / 2
                require(d > 12 and b > 10000 and x <= 2)
                require(abs(1 + 2 * x - q) <= F(31, d))
                require(abs(x - root) <= x / 640)
                worst = max(worst, abs(x - root) / x)
                shift = cell(a) - cell(b)
                require(shift > 0 and hi - 2 <= shift <= lo + 2)
                hits += 1
    require(100 < hits < data and worst > 0)
    print(
        f"Quadratic tubes: {hits}/{data} same-residue collisions. All in forbidden bins."
    )
    print(f"Largest relative inverse error {worst}. Rational enclosures for log bins.")
    # beta=3/2. Exact powers via Pythagorean triples, up to extremely close ratios.
    last = None
    for m in [2, 3, 7, 30, 2**20, 10**20, 10**60]:
        a, b, d = m * m + 1, 2 * m, m * m - 1
        q = F(a**3 - b**3, d**3)
        require(a * a - b * b == d * d and q > 1 and (last is None or q < last))
        last = q
    require(0 < last - 1 < F(1, 10**119))
    # beta=1 defeats the colouring premise, even in a single residue class.
    require(all(3 * i - 3 * j == 3 * (i - j) for i in range(101) for j in range(i)))
    print("Fractional powers: seven exact collisions with q>1, last q-1 below 10^-119.")
    print(
        "Controls: residues alone fail. On a straight line all exact differences return."
    )


def gram():
    # Exchangeable signs with fixed sum s approximate the sharp abstract constant.
    # These test the Hilbert lemma, not a particular two-dimensional measure.
    for s in [3, 5, 7, 11, 21, 101]:
        n = (s * s + 1) // 2
        k = (n + s) // 2
        first = F(2 * k - n, n)
        cross = 1 - F(4 * k * (n - k), n * (n - 1))
        require(cross == F(1, n))
        require(n * first**2 == 2 - F(1, n))
        if n <= 25:
            require(1 - F(4 * comb(n - 2, k - 1), comb(n, k)) == cross)
    print(f"Gram: exact energy 2-1/n at the off-diagonal limit, through n={n}.")
    # A single atom breaks the conclusion when the cross-term hypothesis is dropped.
    require(3 * 1**2 > 2)
    print(
        "Control: three identical characters at one atom exceed the bound without separation."
    )


def endpoint():
    # Exact dyadic layer sums. No logarithm in the checker.
    for n in [0, 1, 2, 4, 16, 40, 200]:
        for p in [0, 1, 5, 50, 100]:
            cost = 1 + sum(2**k * min(F(1, 2**k), F(2**n, 4**k)) for k in range(n + p))
            require(cost == n + 3 - F(2, 2**p) and cost <= n + 3)
    # Weak (1,1) alone leaves a divergent truncated harmonic cost.
    require(sum(2**k * F(1, 2**k) for k in range(500)) == 500)
    print(
        "Endpoint: 35 exact tail sums. Control: the weak first tail alone grows with the cap."
    )


if __name__ == "__main__":
    collisions()
    gram()
    endpoint()
