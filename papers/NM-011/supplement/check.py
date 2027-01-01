"""Exact finite checks for Sharp regularity in monomial division.

Run python3 -B check.py and compare stdout with expected/python.txt. Standard library
only. Each row a is the integer vector r-s. Any such list is realised by
taking r large enough coordinatewise. No numerical tolerances are used.

These tests check the finite formula and examples. They cannot establish
the two analytic implications relating the formula to local regularity.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations, permutations, product
from math import gcd
from random import Random


def require(condition, *detail):
    if not condition:
        raise AssertionError(detail)


def feasible(rows, *, ordered=False):
    """Fourier-Motzkin over Q. A row (a, strict) means a.w < 0 or <= 0.

    A projected bound is strict if either of its two parents is strict.
    All eliminations and positive rescalings use integers.
    """
    if ordered:
        # Write w_i as a sum of successive gaps w_j-w_{j+1} (nonnegative)
        # and w_last (positive). Thus the coefficients become prefix sums.
        # Keep w_last first so it is the last variable eliminated.
        rows = [(tuple(accumulate(c))[::-1], mode) for c, mode in rows]
    while True:
        reduced = {}
        for a, strict in rows:
            g = gcd(*a)
            if not g:
                if strict:
                    return False
                continue
            if ordered:
                if min(a) >= 0 and (strict or a[0] > 0):
                    return False
                if max(a) <= 0 and (not strict or a[0] < 0):
                    continue
            if g > 1:
                a = tuple(x // g for x in a)
            reduced[a] = strict or reduced.get(a, False)
        if not reduced:
            return True
        # Eliminate the last variable. Unpaired one-sided constraints
        # place no restriction on the variables left after projection.
        upper, lower, rows = [], [], []
        for a, strict in reduced.items():
            if a[-1] == 0:
                rows.append((a[:-1], strict))
            elif a[-1] > 0:
                upper.append((a[:-1], a[-1], strict))
            else:
                lower.append((a[:-1], -a[-1], strict))
        if ordered:
            # Add the sign constraint on the gap being eliminated.
            n = len(next(iter(reduced)))
            lower.append(((0,) * (n - 1), 1, n == 1))
        for a, p, strict_a in upper:
            for b, q, strict_b in lower:
                c = tuple(q * x + p * y for x, y in zip(a, b))
                rows.append((c, strict_a or strict_b))


def block_ok(active, block, cap, strict):
    """Use positive decreasing weights inside one group of comparable scales.

    'active' contains (row, deficit in earlier groups). Later groups have
    zero relative weight at every scale indexed by this block.
    """
    rows = []
    p, q = cap.numerator, cap.denominator
    for row, deficit in active:
        a = tuple(row[j] for j in block)
        for i, x in enumerate(a):
            # When x=0, Q_i is a convex combination of the deficit and
            # Q_{i+1}, with positive weight on Q_{i+1} inside the group.
            # The next bound implies this row, including for strict tests.
            if x == 0 and i + 1 < len(a) and q * deficit <= p:
                continue
            # Multiply Q_i <= p/q by q w_i. Earlier positions in the
            # current group already contribute to the integer deficit.
            c = (0,) * i + (q * (deficit + x) - p,) + tuple(q * y for y in a[i + 1 :])
            if min(c) >= 0 and (strict or max(c) > 0):
                return False  # all weights are positive
            rows.append((c, strict))
            if x < 0:
                break  # the current position is admissible, later ones are not
            deficit += x
    return feasible(rows, ordered=True)


def below(diffs, cap, *, strict=False, cuts=True):
    """Decide tau <= cap (or tau < cap). Disable cuts for a negative control.

    Enumerate every ordered partition and every order within each block.
    Admissibility and the deficit depend only on the set of earlier indices,
    so a suffix search can be shared between several prefixes.
    """
    if any(min(a) >= 0 for a in diffs):
        return False  # ordinary monomial divisibility gives infinite regularity
    cap = F(cap)
    indices = tuple(range(len(diffs[0])))

    @lru_cache(None)
    def suffix(remaining):
        if not remaining:
            return True
        previous = tuple(j for j in indices if j not in remaining)
        active = [
            (a, sum(a[j] for j in previous))
            for a in diffs
            if all(a[j] >= 0 for j in previous)
        ]
        sizes = range(len(remaining), 0, -1) if cuts else (len(remaining),)
        for size in sizes:
            for block in permutations(remaining, size):
                if block_ok(active, block, cap, strict) and suffix(
                    tuple(j for j in remaining if j not in block)
                ):
                    return True
        return False

    return suffix(indices)


def subsets(items, limit=None):
    for n in range(1, min(len(items), limit or len(items)) + 1):
        yield from combinations(items, n)


def obstruction_by_groups(diffs):
    """Independent k=0 formulation. Ignore the order within each group.

    Find positive weights giving all surviving rows nonpositive scalar
    product on the group. Only rows identically zero there pass to the next
    group. A complete removal witnesses failure of continuous division.
    """

    def remove(left, active):
        if not active:
            return True
        for group in subsets(left):
            rows = [(tuple(a[j] for j in group), False) for a in active]
            rows += [(tuple(-int(i == j) for i in group), True) for j in group]
            if feasible(rows):
                survivors = tuple(a for a in active if all(a[j] == 0 for j in group))
                if remove(tuple(j for j in left if j not in group), survivors):
                    return True
        return False

    return remove(tuple(range(len(diffs[0]))), diffs)


def solve_ones(matrix):
    """Direct rational row reduction for M x = 1. Ignore singular M."""
    m = len(matrix)
    a = [list(map(F, row)) + [F(1)] for row in matrix]
    for i in range(m):
        pivot = next((j for j in range(i, m) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(m):
            if i != j and a[j][i]:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(row[-1] for row in a)


def convex_witness(diffs):
    """Direct convex domination, with neither Fourier-Motzkin nor weights.

    Choose a nonempty coordinate set I, using only rows zero off I. A convex
    combination strictly positive on I can be scaled to A lambda >= 1,
    lambda >= 0, and conversely. If feasible, this pointed polyhedron has
    a vertex. With m positive coefficients at a vertex, m independent
    coordinate inequalities bind, giving the square systems below.
    """
    if any(not any(a) for a in diffs):
        return True  # the target itself is listed
    coords = tuple(range(len(diffs[0])))
    for subset in subsets(coords):
        allowed = tuple(
            a for a in diffs if all(a[j] == 0 for j in coords if j not in subset)
        )
        for support in subsets(allowed, len(subset)):
            if any(max(a[j] for a in support) <= 0 for j in subset):
                continue
            for binding in combinations(subset, len(support)):
                solution = solve_ones([[a[j] for a in support] for j in binding])
                if solution is None or min(solution) < 0:
                    continue
                if all(
                    sum(a[j] * v for a, v in zip(support, solution)) >= 1
                    for j in subset
                ):
                    return True
    return False


def planar_threshold(diffs):
    """In two variables use intersections of affine lines on [0,1].

    With no divisor, a second admissible scale has a negative final entry,
    so its constant value cannot exceed the first-scale line.
    """

    def one_order(lines):
        points = {F(0), F(1)}
        for (a, b), (c, d) in combinations(lines, 2):
            if b != d:
                u = F(c - a, b - d)
                if 0 <= u <= 1:
                    points.add(u)
        return min(max(a + b * u for a, b in lines) for u in points)

    return min(one_order(diffs), one_order([(b, a) for a, b in diffs]))


def check_zero(diffs):
    yes = not below(diffs, 0)
    require(yes == (not obstruction_by_groups(diffs)), "successive groups", diffs)
    require(yes == convex_witness(diffs), "strict convex domination", diffs)
    return yes


def check_rational(diffs, value):
    """Test both conventions at the endpoint and on opposite sides."""
    for delta, strict, expected in (
        (0, False, True),
        (0, True, False),
        (-F(1, 101), False, False),
        (F(1, 101), True, True),
    ):
        require(
            below(diffs, value + delta, strict=strict) == expected,
            "rational threshold",
            diffs,
            value,
            delta,
            strict,
        )


def small_lists():
    for d, radius, size in [(2, 2, 4), (3, 1, 3)]:
        universe = [
            a for a in product(range(-radius, radius + 1), repeat=d) if min(a) < 0
        ]
        total = continuous = 0
        for diffs in subsets(universe, size):
            total += 1
            continuous += check_zero(diffs)
            if d == 2:
                check_rational(diffs, planar_threshold(diffs))
        print(
            f"d={d} exhaustive nondivisor lists, |a_j| <= {radius}, 1 to {size} rows:"
            f" {total}, continuous {continuous}, obstructed {total - continuous}"
        )
        if d == 2:
            print(f"  planar envelope: {4 * total} exact strict/weak comparisons")
    rng = Random(470319)
    universe = [a for a in product(range(-2, 3), repeat=4) if min(a) < 0]
    samples = [tuple(rng.sample(universe, rng.randint(2, 7))) for _ in range(100)]
    continuous = sum(map(check_zero, samples))
    print(
        f"d=4 seeded lists: {len(samples)}, continuous {continuous},"
        f" obstructed {len(samples) - continuous}"
    )
    print("  tau > 0, successive positive-weight groups and convex vertices agree")


def family(d):
    path = [
        tuple(int(j == i) - int(j == i + 1) for j in range(d)) for i in range(d - 1)
    ]
    return tuple(path + [(-1, 1) + (0,) * (d - 3) + (1,)])


def bracket(diffs, oracle, bits, label, scale=1):
    """Bisect using exact algebraic signs, checking the grouped LP at every step."""
    lo, hi = 0, 1 << bits
    denominator = hi
    probes = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        cap = scale * F(mid, denominator)
        expected = oracle(cap)
        require(below(diffs, cap) == expected, "irrational threshold", label, cap)
        probes += 1
        if expected:
            hi = mid
        else:
            lo = mid
    left, right = scale * F(lo, denominator), scale * F(hi, denominator)
    require(
        not below(diffs, left) and below(diffs, right, strict=True), label, left, right
    )
    print(f"{label}: {left} < tau < {right} ({probes + 2} LP tests)")


def irrational_checks():
    for d in range(3, 8):
        rows = family(d)

        def oracle(c, d=d):
            t = 1 - c
            return t ** (d - 1) + 2 * t - 2 <= 0

        if d == 3:
            require(rows == ((1, -1, 0), (0, 1, -1), (-1, 1, 1)), rows)
            for c in (F(p, q) for q in range(1, 25) for p in range(q + 1)):
                require(
                    below(rows, c) == ((2 - c) ** 2 <= 3) == oracle(c), "2-sqrt(3)", c
                )
            print("xyz / (y^2 z, x^2, x z^2): 324 rational comparisons with 2-sqrt(3)")
        bracket(rows, oracle, 24, f"degree family d={d}")

    # Different chamber formula: minimise max(2u-1, 2v-1, 1-uv) on
    # [0,1]^2. Outside the descending order at least one score is >= 1.
    # The minimum, at u=v=sqrt(3)-1, equals 2 sqrt(3)-3. Dilating all
    # exponents gives the same test well above the first integer boundary.
    other = ((-1, 2, 0), (0, -1, 2), (1, 0, -1))
    for m in (1, 7):
        rows = tuple(tuple(m * x for x in a) for a in other)
        bracket(
            rows,
            lambda c, m=m: (c + 3 * m) ** 2 >= 12 * m * m,
            30,
            f"alternate triple, scale {m}",
            m,
        )


def symbol_supports():
    """Independently project the seven symbols in Example 8.2."""
    symbols = (
        (1, 1, 1, 2),
        (0, 2, 1, 2),
        (2, 0, 0, 4),
        (1, 0, 2, 2),
        (4, 0, 0, 0),
        (0, 4, 0, 0),
        (0, 0, 4, 0),
    )
    require({2 * sum(a[:3]) + a[3] for a in symbols} == {8}, "homogeneity")

    def cases(columns):
        found = {}
        for support in subsets(tuple(range(4))):

            def project(a, support=support):
                return tuple(x for j, x in enumerate(a) if j not in support)

            r = project(columns[0])
            parities = {sum(a) % 2 for a in columns if project(a) == r}
            if len(parities) == 2:
                found[support] = "mixed"
                continue
            rows = tuple(
                tuple(x - y for x, y in zip(r, project(a)))
                for a in columns
                if project(a) != r
            )
            if any(min(a) >= 0 for a in rows):
                found[support] = "divisor"
            elif not rows:
                found[support] = "forced"
            else:
                found[support] = rows
        return found

    status = cases(symbols)
    require(len(status) == 15 and status[(0, 1, 2, 3)] == "mixed", status)
    require(list(status.values()).count("divisor") == 13, status)
    rows = status[(3,)]
    require(set(family(3)) <= set(rows) and len(rows) == 6, rows)
    # Removing every even-order term destroys the obstruction to a real vector at full support.
    require(
        cases([a for a in symbols if sum(a) % 2])[(0, 1, 2, 3)] == "forced",
        "even orders removed",
    )
    # The 4th power of x is needed on the x-axis in the smooth test.
    require(cases(symbols[:4] + symbols[5:])[(0,)] != "divisor", "missing x^4")
    print(
        "Symbol test: 15 supports, 1 mixed, 13 ordinary divisors, 1 critical axis. Both deletion controls passed."
    )
    bracket(rows, lambda c: (2 - c) ** 2 <= 3, 40, "seven symbols, last axis")


def controls():
    require(feasible([((1, -1), False), ((-1, 1), False), ((-1, 0), True)]))
    require(not feasible([((1, -1), True), ((-1, 1), False)]))
    # Check the efficient gap substitution against explicit ordering
    # inequalities, using the unmodified elimination in the opposite order.
    rng = Random(470320)
    for d in range(1, 5):
        order = [((0,) * j + (-1, 1) + (0,) * (d - 2 - j), False) for j in range(d - 1)]
        order.append(((0,) * (d - 1) + (-1,), True))
        for _ in range(250):
            rows = [
                (tuple(rng.randint(-3, 3) for _ in range(d)), bool(rng.randrange(2)))
                for _ in range(rng.randint(1, 6))
            ]
            require(
                feasible(rows, ordered=True) == feasible(rows + order), "gap LP", rows
            )
    print("1,000 mixed strict/weak LPs: gap substitution matches explicit ordering")
    for rows in [((0, 0),), ((1, 0), (-2, 1))]:
        require(not below(rows, 10**6) and check_zero(rows), "divisor", rows)
    check_rational(((-1, 3), (3, -1)), 2)  # x^3 y^3 / (x^4, y^4)
    check_rational(((-1,), (-3,)), -1)
    require(check_zero(((-3, 4), (1, -1))), "unequal convex weights")
    # The common first variable gives a spurious zero if all later
    # candidate scales are discarded. Retaining them gives tau=1.
    hidden = ((0, 2, -1), (0, -1, 2))
    require(check_zero(hidden))
    check_rational(hidden, 1)
    print(
        "Controls: strict inequalities, divisors, negative and integral thresholds,"
        " unequal convex weights and a common factor passed"
    )
    # Every finite positive weighting is strictly above the endpoint.
    # A cut after the first two variables attains it in the compact formula.
    for n in (1, 2, 4):
        rows = ((-1, n, n), (n, -1, n))
        check_rational(rows, n - 1)
        require(not below(rows, n - 1, cuts=False), "missing cut", n)
        require(check_zero(rows) == (n > 1), "zero threshold", n)
    print("Negative control: forbidding scale cuts misses all 3 endpoints (0, 1, 3)")


if __name__ == "__main__":
    print("Sharp regularity in monomial division | exact finite checks")
    controls()
    small_lists()
    irrational_checks()
    symbol_supports()
    print("PASS: all finite checks agree. The analytic implications require proof.")
