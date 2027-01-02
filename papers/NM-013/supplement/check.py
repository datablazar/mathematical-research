"""Exact controls for the opposite-frequency example and Fejer line argument."""

from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run the exact checks without optimisation")

pairs = 0
for x, y in product(range(-12, 13), repeat=2):
    if x == y == 0:
        continue
    a, b = x * x + y, x * x - y
    assert a * a + b * b == 2 * (x**4 + y * y) > 0
    pairs += 1
assert 1**2 - 1 == 0 and 1**2 + 1 == 2
print(pairs, "nonzero frequencies checked, including a one-sided rank loss")

cases = 0
for k in ((1, 0), (0, -3), (2, -4), (3, 1)):
    for n in range(max(map(abs, k)), 129):
        m = n // max(map(abs, k))
        # Count pairs with fixed difference in the squared exponential sum.
        coeff = {j: F(m - abs(j), m) for j in range(1 - m, m)}
        assert coeff[0] == 1 and sum(coeff.values()) == m
        assert all(abs(j * x) <= n for j in coeff for x in k)
        for t in (F(1, m), F(1, 4)):
            if m < 4:
                continue

            def radius(j):
                return max(abs(k[0]) * F(2) ** j, abs(k[1]) * F(2) ** (2 * j))

            j = next(i for i in range(-16, 1) if radius(i) >= t)
            assert radius(j - 1) < t <= radius(j) <= 4 * t
            assert t + F(1, m) <= 2 * radius(j)
            cases += 1
print(cases, "arc endpoint checks for weights (1,2). No maximal estimate tested.")


def projected_blocks():
    """Integer products with six factors for the mixed example in the introduction."""
    # Each digit represents the constant or one of two exponential terms.
    # A projection never changes frequency. Use squared lengths throughout.
    nonzero = perturbed = single = comparisons = 0
    for base in (2, 4, 8):
        r = base * base
        n = 6
        seen = {}
        for digits in product((-1, 0, 1), repeat=n):
            x = sum(d * r**j for j, d in enumerate(digits, 1))
            y = sum(d * r ** (2 * j) for j, d in enumerate(digits, 1))
            assert (x, y) not in seen
            active = [j for j, d in enumerate(digits, 1) if d]
            seen[x, y] = F(1, 2 ** len(active))
            if not active:
                assert x == y == 0
                continue
            nonzero += 1
            j = max(active)
            sign = digits[j - 1]
            assert abs(F(x, r**j) - sign) <= F(1, r - 1)
            assert abs(F(y, r ** (2 * j)) - sign) <= F(1, r * r - 1)
            # Project (1,-1) onto the real kernel of the row (x^4, y^2).
            a, b = x**4, y**2
            denom = a * a + b * b
            px, py = F(b * (a + b), denom), -F(a * (a + b), denom)
            assert a * px + b * py == 0
            assert (px - 1) * px + (py + 1) * py == 0
            err = ((px - 1) ** 2 + (py + 1) ** 2) / 2
            assert err == F((a - b) ** 2, 2 * denom) <= F(16, r * r)
            if len(active) == 1:
                assert err == 0
                single += 1
            elif err:
                perturbed += 1
            for split in range(1, n + 1):
                # Relative frequency separation, without choosing a smoothing
                # bump or inferring an L1 multiplier norm from pointwise values.
                first = F(abs(x), r**split * base)
                second = F(abs(y), r ** (2 * split + 1))
                if j <= split:
                    assert max(first, second) <= F(2, 3)
                else:
                    assert first >= F(4, 3) and second >= F(4, 3)
                comparisons += 1
        assert seen[0, 0] == 1 and len(seen) == 3**n and sum(seen.values()) == 2**n
    assert perturbed > 0 and single == 36
    print(
        nonzero,
        "nonzero frequencies,",
        single,
        "single terms,",
        perturbed,
        "mixed terms changed by the projection.",
    )
    print(comparisons, "exact comparisons at the six intermediate scales.")


projected_blocks()
