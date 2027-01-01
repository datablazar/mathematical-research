"""Finite checks for the projection and plane examples. No continuum estimates are tested."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def elimination():
    """Coordinate projections in R^4. Compare every removal order with closure."""

    @lru_cache(None)
    def outcomes(family):
        choices = [m for m in family if m & (m - 1) == 0]
        if not choices:
            return frozenset({(0, family)})
        terminal = set()
        for k in choices:
            compressed = frozenset(m & ~k for m in family if m & ~k)
            for removed, tests in outcomes(compressed):
                terminal.add((k | removed, tests))
        return frozenset(terminal)

    count = 0
    example = frozenset((1, 3, 14))
    require(
        outcomes(example) == {(3, frozenset((12,)))}, "extra direction after projection"
    )
    # The third test has rank three at first. It becomes rank two only after
    # the second coordinate has been removed.
    require((14).bit_count() == 3 and (12).bit_count() == 2, "rank check")
    for mask in range(1 << 15):
        family = frozenset(m for m in range(1, 16) if mask >> (m - 1) & 1)
        # A surviving coordinate set is viable iff no original test meets
        # it in exactly one coordinate. Take the union of every viable set.
        keep = 0
        for candidate in range(1, 16):
            if all((m & candidate).bit_count() != 1 for m in family):
                keep |= candidate
        expected = frozenset(m & keep for m in family if m & keep)
        require(outcomes(family) == {(15 ^ keep, expected)}, family)
        count += 1
    print(
        f"All {count:,} coordinate projection families: order independence and maximal quotient."
    )


def planes():
    # u=(1,1,0,0)/sqrt(2). The spectra of PMP and M^{1/2} P M^{1/2}
    # agree off zero. In each coordinate plane this is half a rank-one
    # downdate of I. Work with exact products u_i*u_j.
    uu = [[F(int(i in (0, 1) and j in (0, 1)), 2) for j in range(4)] for i in range(4)]
    eta, c = F(1, 16), F(1, 8)
    for i, j in [(0, 2), (1, 3)]:
        a, b, d = (1 - uu[i][i]) / 2, -uu[i][j] / 2, (1 - uu[j][j]) / 2
        require(a + d == F(3, 4) and a * d - b * b == F(1, 8), "nonzero eigenvalues")
        require(eta < c and 2 * c * c < F(1, 4) ** 2, "positivity margin")
    require(eta - c == -F(1, 16), "negative witness")
    # Control plane containing u. At x=(1,-1,0,0)/sqrt(2), the radial
    # second derivative vanishes. The other one is eta^2/sqrt(1+eta^2)-c.
    require(eta**4 < c * c * (1 + eta * eta), "failed plane control")
    print(
        "Two plane tests have slack. The witness is -1/16 and the rotated control fails."
    )



elimination()
planes()
