#!/usr/bin/env python3
"""Exact finite tests for Sections 2, 6, 7 and 8 of Sharp regularity in monomial division.

Run with Python 3.13, e.g. python3.13 -I -B TraceTests.py. No input files or
external packages are needed. The output is deterministic, including under -O.

The trace check uses g = x^r. For nonempty J its trace at order r_J is a
nonzero germ, even if the complementary factor vanishes at the origin. All
other orders give zero. Section 7 thus keeps precisely the nonempty subsets
of the coordinates with r_j < max_s s_j. Compare the full and projected
criteria at seven rational cutoffs, and check the zero threshold separately
using compact weights and the convex criterion of Section 6.

This tests finite consequences of the formulas. It does not verify the
Taylor or regularity arguments for arbitrary smooth germs. The different
linear systems here share one integer elimination routine.
"""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from random import Random

Index = tuple[int, ...]
Family = tuple[Index, ...]
# Each row is (coefficients including a final constant, strict).
Row = tuple[tuple[int, ...], bool]

SEED = 93271
# Dimension, attempted draws, expected nondivisible draws. Repeats across draws count.
SAMPLE = ((2, 2000, 754), (3, 2000, 1062), (4, 320, 205))
CUTOFFS = (Fraction(1, 100000), Fraction(1, 4), Fraction(1, 2),
           Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3))


def require(condition, detail):
    """Keep all checks active under Python optimisation."""
    if not condition:
        raise AssertionError(detail)


def feasible(rows: list[Row], n: int) -> bool:
    """Fourier–Motzkin elimination over the reals with integer arithmetic.

    A row means c[0] x[0] + ... + c[n-1] x[n-1] + c[n] < 0, or <= 0.
    A lower and upper bound are compatible strictly if either is strict.
    One-sided bounds disappear when their variable is eliminated.
    """
    require(all(len(c) == n + 1 for c, _ in rows), "wrong row dimension")
    current = set(rows)
    while n:
        upper, lower, rest = [], [], set()
        for c, strict in current:
            if c[0] > 0:
                upper.append((c, strict))
            elif c[0] < 0:
                lower.append((c, strict))
            else:
                rest.add((c[1:], strict))
        for a, sa in upper:
            for b, sb in lower:
                row = tuple(a[0] * y - b[0] * x for x, y in zip(a[1:], b[1:]))
                rest.add((row, sa or sb))
        n -= 1
        current = rest
    return all(c[0] < 0 or (not strict and c[0] == 0) for c, strict in current)


def subsets(indices):
    """All nonempty subsets in order of size."""
    for size in range(1, len(indices) + 1):
        yield from combinations(indices, size)


def project(index: Index, coordinates) -> Index:
    return tuple(index[j] for j in coordinates)


def ordinary(r: Index, family: Family) -> bool:
    return any(all(sj <= rj for sj, rj in zip(s, r)) for s in family)


def block_feasible(diffs: Family, start: int, end: int, p: Fraction, strict: bool) -> bool:
    """Test Q < p or Q <= p at every admissible scale of the block [start,end).

    The last weight of this block is normalised to 1. Its column is therefore
    the affine constant. A cut removes the later tail, but every earlier
    difference still enters Delta and admissibility.
    """
    length = end - start
    rows = []
    for j in range(length - 1):
        c = [0] * length
        c[j], c[j + 1] = -1, 1
        rows.append((tuple(c), False))  # w[j+1] <= w[j], ties allowed
    for a in diffs:
        if any(v < 0 for v in a[:start]):
            continue
        delta = sum(a[:start])
        for i in range(start, end):
            c = [0] * (i - start) + [p.denominator * v for v in a[i:end]]
            c[i - start] += p.denominator * delta - p.numerator
            rows.append((tuple(c), strict))
            if a[i] < 0:
                break  # The current scale is admissible, all later ones fail.
            delta += a[i]
    return feasible(rows, length - 1)


@cache
def tau_ge(r: Index, family: Family, p: Fraction) -> bool:
    """tau >= p iff no order with positive weights has every admissible Q < p.

    Strict inequalities persist under small perturbations of zero ratios,
    so one block suffices. The divisor convention is tau = +infinity.
    """
    if ordinary(r, family):
        return True
    d = len(r)
    for order in permutations(range(d)):
        diffs = tuple(tuple(r[j] - s[j] for j in order) for s in family)
        if block_feasible(diffs, 0, d, p, strict=True):
            return False
    return True


def tau_gt(r: Index, family: Family, p: Fraction, *, cuts=True) -> bool:
    """tau > p iff no compact ratio tuple has all admissible Q <= p.

    Every zero ratio starts a fresh block of independent positive weights.
    Suppressing these cuts deliberately implements the wrong comparison.
    """
    if ordinary(r, family):
        return True
    d = len(r)
    for order in permutations(range(d)):
        diffs = tuple(tuple(r[j] - s[j] for j in order) for s in family)
        for mask in range(1 << (d - 1) if cuts else 1):
            edges = [0] + [i for i in range(1, d) if mask & (1 << (i - 1))] + [d]
            if all(block_feasible(diffs, lo, hi, p, strict=False)
                   for lo, hi in zip(edges, edges[1:])):
                return False
    return True


def convex(r: Index, family: Family) -> bool:
    """Seek a convex combination strictly below r on B and agreeing off B."""
    if r in family:
        return True
    coords = range(len(r))
    for block in subsets(coords):
        candidates = [s for s in family if all(s[j] == r[j] for j in coords if j not in block)]
        n = len(candidates)
        if n == 0:
            continue
        rows = [(tuple(-int(i == j) for j in range(n)) + (0,), False) for i in range(n)]
        rows.extend([((1,) * n + (-1,), False), ((-1,) * n + (1,), False)])
        for j in block:
            rows.append((tuple(s[j] - r[j] for s in candidates) + (0,), True))
        if feasible(rows, n):
            return True
    return False


def traces(r: Index, family: Family):
    low = tuple(j for j, rj in enumerate(r) if rj < max(s[j] for s in family))
    for coords in subsets(low):
        yield project(r, coords), tuple(sorted({project(s, coords) for s in family}))


def trace_tests():
    """Draw r_j in 0..5, a size in 1..4 and generator entries in 0..4 uniformly.

    Duplicate generators within each list collapse before ordinary divisibility
    is tested. A draw with an ordinary divisor is omitted, without replacement
    by a new draw. The generator and coordinate order is fixed by the code.
    """
    rng = Random(SEED)
    cases = dropped = kept = positive = 0
    successes = [0] * len(CUTOFFS)
    for d, count, expected in SAMPLE:
        before = cases
        for _ in range(count):
            r = tuple(rng.randrange(6) for _ in range(d))
            size = rng.randrange(1, 5)
            family = tuple(sorted({tuple(rng.randrange(5) for _ in range(d)) for _ in range(size)}))
            if ordinary(r, family):
                continue
            cases += 1
            parts = list(traces(r, family))
            require(parts, ("empty trace list", r, family))
            kept += len(parts)
            dropped += int(all(len(t) < d for t, _ in parts))
            for i, p in enumerate(CUTOFFS):
                full = tau_ge(r, family, p)
                projected = [tau_ge(t, projected_family, p) for t, projected_family in parts]
                require(full == all(projected), ("trace", r, family, p, full, parts, projected))
                successes[i] += int(full)
            continuous = tau_gt(r, family, Fraction(0))
            require(continuous == convex(r, family), ("convex", r, family, continuous))
            positive += int(continuous)
        require(cases - before == expected, ("retained by dimension", d, cases - before))
        print(f"d={d} sampled {count}, retained {cases - before} nondivisible cases")
    total = cases * len(CUTOFFS)
    require((cases, dropped, positive, total) == (2021, 1465, 20, 14147),
            ("sample totals", cases, dropped, positive, total))
    print(f"Trace comparisons {total}, retained traces {kept}, full trace omitted in {dropped} cases")
    for p, yes in zip(CUTOFFS, successes):
        print(f"  p={p}  tau >= p in {yes} cases, tau < p in {cases - yes}")
    print(f"Compact tau > 0 and convex test agree in {cases} cases, {positive} positive")
    require(kept == 5669 and successes == [20, 20, 11, 6, 1, 1, 0],
            ("trace count or cutoff outcomes", kept, successes))


def boundary_tests():
    """Construct contacts at 1 and 0 by inserting common monomial factors."""
    rng = Random(SEED)
    ones = zeros = missed = 0
    for d, count in ((2, 80), (3, 300), (4, 160)):
        for _ in range(count):
            r = tuple(rng.randrange(2, 5) for _ in range(d))
            i, j = rng.sample(range(d), 2)
            # After cancelling the common factor this is x^2 y^2 / (x^3,y^3).
            family = tuple(tuple(x + (1 if k == a else -2 if k == b else 0)
                                 for k, x in enumerate(r)) for a, b in ((i, j), (j, i)))
            require(convex(r, family) and tau_ge(r, family, Fraction(1))
                    and not tau_gt(r, family, Fraction(1))
                    and not tau_ge(r, family, Fraction(10001, 10000)), ("unit contact", r, family))
            ones += 1
            if d == 2:
                continue
            # This time the reduced problem is xyz / (x^2,y^2).
            z = next(k for k in range(d) if k not in (i, j))
            family = tuple(tuple(x + (1 if k == a else -1 if k in (b, z) else 0)
                                 for k, x in enumerate(r)) for a, b in ((i, j), (j, i)))
            require(not convex(r, family) and tau_ge(r, family, Fraction(0))
                    and not tau_gt(r, family, Fraction(0))
                    and not tau_ge(r, family, Fraction(1, 100000)), ("zero contact", r, family))
            zeros += 1
            missed += int(tau_gt(r, family, Fraction(0), cuts=False))
    require((ones, zeros, missed) == (540, 460, 460), ("contact counts", ones, zeros, missed))
    print(f"Exact boundary tests at tau=1 and tau=0 passed in {ones} and {zeros} cases")
    print(f"Negative control without scale cuts missed {missed} of {zeros} zero contacts")


def fixed_trace_tests():
    """Check positive and negative cases at every cutoff, including equality.

    For each n = 0,...,4 use x^(n+1)y^(n+1)z divided by x^(n+2)z and
    y^(n+2)z. The mixed trace has threshold n by equal weights and the
    later admissible scale of the generator on the larger coordinate.
    Every singleton trace has an ordinary divisor. Two more cases come
    from Sections 5 and 1, with an extra common factor and variable.
    """
    examples = []
    for n in range(5):
        r = (n + 1, n + 1, 1)
        family = ((n + 2, 0, 1), (0, n + 2, 1))
        examples.append((r, family, Fraction(n)))
    examples.append(((2, 2, 1), ((3, 0, 1), (0, 4, 1)), Fraction(1, 2)))
    examples.append(((1, 1, 1, 1), ((0, 2, 1, 1), (2, 0, 0, 1), (1, 0, 2, 1)), None))
    total = 0
    for p in CUTOFFS:
        for test in (tau_ge, tau_gt):
            outcomes = set()
            for r, family, known in examples:
                parts = list(traces(r, family))
                require(parts and all(len(t) < len(r) for t, _ in parts), ("proper traces", r))
                if known is None:
                    # Rational p cannot equal 2-sqrt(3).
                    expected = (p < 2 and (2 - p)**2 > 3)
                else:
                    expected = known >= p if test is tau_ge else known > p
                full = test(r, family, p)
                projected = [test(t, s, p) for t, s in parts]
                require(full == all(projected) == expected,
                        ("fixed traces", test.__name__, r, family, p, full, projected, expected))
                outcomes.add(full)
                total += 1
            require(outcomes == {True, False}, ("missing outcome", p, test.__name__))
    require(total == 98, ("fixed comparisons", total))
    print(f"Fixed proper-trace comparisons {total}, both outcomes at every p for >= and >")


def mixed_trace_control():
    """Single-coordinate traces would lose the obstruction for x^3 y^3 z."""
    r, family = (3, 3, 1), ((4, 0, 0), (0, 4, 0))
    parts = list(traces(r, family))
    singles = [(t, s) for t, s in parts if len(t) == 1]
    require(len(parts) == 3 and len(singles) == 2, ("mixed trace shape", parts))
    require(tau_ge(r, family, Fraction(2)) and not tau_gt(r, family, Fraction(2)),
            "expected threshold two")
    require(not all(tau_ge(t, s, Fraction(3)) for t, s in parts)
            and all(tau_ge(t, s, Fraction(3)) for t, s in singles),
            "dropping the mixed trace should hide failure at p=3")
    print("Negative control using only singleton traces missed the mixed obstruction at p=3")


def symbol_tests():
    """Section 8, last example. Test exclusion when the first entry is nonzero."""
    symbols = ((1, 1, 1, 2), (0, 2, 1, 2), (2, 0, 0, 4), (1, 0, 2, 2),
               (4, 0, 0, 0), (0, 4, 0, 0), (0, 0, 4, 0))
    weights = (2, 2, 2, 1)
    require(all(sum(a * w for a, w in zip(mu, weights)) == 8 for mu in symbols),
            "weighted homogeneity")
    lo, hi = Fraction(26794919, 10**8), Fraction(26794920, 10**8)
    require(0 < lo < hi < 1 and (2 - hi)**2 < 3 < (2 - lo)**2, "irrational bracket")
    for p, expected in ((lo, []), (hi, [(3,)]), (Fraction(1), [(3,)])):
        bad = []
        count = 0
        for support in subsets(range(4)):
            count += 1
            zero = tuple(j for j in range(4) if j not in support)
            r = project(symbols[0], zero)
            parities = {sum(mu) % 2 for mu in symbols if project(mu, zero) == r}
            if len(parities) == 2:
                continue
            family = tuple(sorted({project(mu, zero) for mu in symbols} - {r}))
            if not family or not tau_ge(r, family, p):
                bad.append(support)
        require(count == 15 and bad == expected, ("symbol supports", p, count, bad))
        print(f"Seven symbols at p={p}, supports checked {count}, failing {('u-axis' if bad else 'none')}")


def main():
    print("Sharp regularity in monomial division | exact trace and support tests")
    trace_tests()
    boundary_tests()
    fixed_trace_tests()
    mixed_trace_control()
    symbol_tests()
    print("PASS finite tests only. General regularity and kernel claims require proof.")


if __name__ == "__main__":
    main()
