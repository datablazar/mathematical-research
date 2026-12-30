"""Finite rational checks for endpoint tests, descriptions and jump counts."""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import ceil, floor
import json


def check(condition, what):
    if not condition:
        raise AssertionError(what)


def bounds(out):
    # Each reservation has up to two payments, with delayed top-ups.
    low = Q(1)
    issues, immediate, topups = [], [], []
    for p, e in ((3, 0), (1, 1), (4, 2), (2, 0), (5, 3), (4, 1)):
        L = low/2
        low = L/(p+1)
        issues.append(low)
        b = (e+1)*low
        immediate.append(b)
        if L > b:
            topups.append(L-b)
    for data in (issues, immediate + topups[::-1]):
        for size in range(1, len(data)+1):
            for selection in combinations(data, size):
                check(sum(selection) <= 4*max(selection), "subset sum")
                out["subset_bounds"] += 1
    for k in (2, 3, 5):
        # The comparison fails without the size restriction on reservations.
        check(Q(17)**k > (4**k)*17, "equal-size negative control")
        out["equal_size_failures"] += 1
        for seq in (issues, issues[::-1], issues[::2]+issues[1::2]):
            x = list(accumulate((a**k for a in seq), initial=Q(0)))
            for i in range(len(seq)):
                check(sum(seq[i:])**k <= (4**k)*(x[-1]-x[i]), "tail bound")
                out["tail_bounds"] += 1
            knots = sorted({x[-1]} | {u+t*(v-u) for u, v in zip(x, x[1:])
                                       for t in (Q(0), Q(1, 9), Q(1, 2), Q(7, 8))})
            for u, v in combinations(knots, 2):
                mass = sum(max(Q(0), min(b, v)-max(a, u)) / h**(k-1)
                           for h, a, b in zip(seq, x, x[1:]))
                check(mass**k <= (6**k)*(v-u), "density comparison")
                out["interval_bounds"] += 1


def charging(out):
    # Signed changes, including crossings of zero and repeated values.
    for changes in product((-8, 0, 1, 6), repeat=5):
        samples = list(accumulate((Q(d, 16) for d in changes), initial=Q(-3, 16)))
        for n in range(1, len(samples)+1):
            width = Q(1, 1 << n)
            last = n-1
            for i in range(n, len(samples)):
                if abs(samples[i]-samples[last]) >= width:
                    pieces = [min(1, abs(samples[t+1]-samples[t])/width)
                              for t in range(last, i)]
                    weights = [1+(t*7 % 5) for t in range(last, i)]
                    check(sum(pieces) >= 1, "record charge")
                    check(sum(a*b for a, b in zip(weights, pieces)) >= min(weights),
                          "weighted record charge")
                    out["record_charges"] += 1
                    last = i
            check(abs(floor(samples[-1]/width)-floor(samples[last]/width)) <= 1,
                  "final prefix missed")
            out["three_cell_checks"] += 1

    for changes in product((1, 2, 3, 9), repeat=5):
        seen = set()
        y = Q(0)
        for i, d in enumerate(changes, start=1):
            dy = Q(d, 64)
            n = 1
            while dy < Q(1, 1 << n):
                n += 1
            cell = floor(y*(1 << n))
            check(cell < floor((y+dy)*(1 << n)), "scale jump stayed in cell")
            if n <= i:
                check((n, cell) not in seen, "program charged twice")
                seen.add((n, cell))
                out["injective_charges"] += 1
            else:
                check(dy < Q(1, 1 << i), "small scale tail")
                out["small_scale_skips"] += 1
            y += dy


def prefixes(out):
    # A finite prefix-free halting set. Only the first row finishes all jumps.
    programs = ("0", "10", "110", "111")
    omega = sum(Q(1, 1 << len(p)) for p in programs)
    for s in (Q(3, 2), Q(2), Q(7, 3), Q(3)):
        for e in (0, 1):
            total_charge = Q(0)
            a = Q(0)
            prior_end = -1
            for j, p in enumerate(programs):
                r = j+1
                m = 1 << r
                w = Q(1, 1 << (e+1+len(p)))
                d = Q(1, 1 << ceil(s*(r+e+1+len(p))))
                check(d**s.denominator <= (w/m)**s.numerator, "jump upper bound")
                check((2*d)**s.denominator >= (w/m)**s.numerator, "jump lower bound")
                for count in range(m if e == 0 else m//2):
                    i = prior_end+1
                    start = a + d/8
                    a += d
                    signed_samples = [start, a-2*d, a+d/8]
                    end = i+2
                    displacement = signed_samples[2]-signed_samples[0]
                    check(i > prior_end and displacement > d/2, "overlapping charges")
                    check(signed_samples[1] < start, "signed reversal missing")
                    check((d/2)**s.denominator >= (w/(4*m))**s.numerator,
                          "insufficient completed charge")
                    prior_end = end
                    total_charge += w/(4*m)
                    out["completed_jump_bounds"] += 1
                if e:
                    # The next jump has started but only a stale report follows.
                    start = a
                    a += d
                    reports = [start, start-d/2, start+d/4]
                    check(all(value <= start+d/2 for value in reports[1:]),
                          "stalled jump credited too soon")
                    out["incomplete_rows"] += 1
                    break
            expected = omega / (1 << (e+3))
            check(total_charge == expected if e == 0 else total_charge < expected,
                  "completed row accounting")
            out["row_charges"] += 1

    # Small cutoffs exercising a carry into the last retained binary place.
    for s in (2, 3):
        r, n = 3, 12
        later = ceil(Q(n+1, s-1))
        d0 = Q(1, 1 << (s*(r+2)))
        d1 = Q(1, 1 << (s*(later+3)))
        for count, tail in product(range((1 << r)+1), (0, 1, (1 << later))):
            check(count.bit_length() <= r+1, "short counter")
            known = count*d0
            remainder = tail*d1
            check(remainder < Q(1, 1 << n), "tail greater than a cell")
            for base in (Q(0), Q(1, 8) - d1/2):
                cell = floor((base+known) * (1 << n))
                actual = floor((base+known+remainder) * (1 << n))
                check(actual-cell in (0, 1), "carry needed two bits")
                out["prefix_carries"] += actual-cell
                out["prefix_checks"] += 1
    check(out["prefix_carries"], "carry case missing")


def uniformity(out):
    # Averaging sample locations preserves the two adjacent error budgets.
    hs = [Q(x, 64) for x in (1, 3, 8, 11, 2, 1, 7, 1, 4)]
    x = list(accumulate(hs, initial=Q(0)))
    for signs in product((0, 1), repeat=len(hs)):
        b = [h if present else h/8 for h, present in zip(hs, signs)]
        for k in (2, 3):
            r = list(accumulate((q**k for q in b), initial=Q(0)))
            for i in range(1, len(r)-3, 2):
                left, right = i, i+2
                m = max(b[left:right])
                check(r[-1]-r[left] <= (x[-1]-x[left-1])*max(b[left:])**(k-1),
                      "tail regrouping")
                gap = x[right]-x[left]
                other = Q(right-left, 256)
                check(r[right]-r[left] <= m**(k-1)*gap <=
                      2*m**(k-1)*((other+gap)/2), "gap averaging")
                z0 = (r[i-1]+r[i])/2
                z1 = (r[i+1]+r[i+2])/2
                z2 = (r[i+2]+r[i+3])/2
                check(z0 < r[i] < z1 < r[i+2] < z2 and m**k <= z2-z0,
                      "interleaving")
                out["mesh_checks"] += 1

    # Finite examples with exact rational roots at orders 1 through 4.
    levels = (1, 2, 3, 4)
    previous = Counter()
    for i in range(1, 41):
        for k in levels:
            root = Q(1, 1 << ((i % 3)*12//k))
            previous[k] += root
            for j in range(1, i+1):
                if k <= i and previous[k] <= j:
                    previous[k, j] += root
                    check(previous[k, j] <= j, "pair cap")
                    out["smooth_cap_checks"] += 1
    for e, j in product(range(12), range(12)):
        m = 1 << (e+j+3)
        d = Q(1, m**(e+2))
        check(m*d <= Q(1, m), "row bound")
        check(d/2 >= Q(1, 2*m)**(e+2), "required row variation")
        for k in range(1, e//2+1):
            check(d <= Q(1, m**(2*k)), "high-row variation")
            out["smooth_row_bounds"] += 1


def adding(out):
    # Raise the rational inequalities to the denominator of s to avoid
    # floating-point powers, including for signed numerator increments.
    controls = 0
    for u, v, change, (p, q) in product(
            (Q(1, 256), Q(1, 7), Q(1)), (Q(1, 256), Q(1, 7), Q(1)),
            (Q(-1, 17), Q(0), Q(5, 13)), ((1, 1), (3, 2), (2, 1), (7, 3))):
        first = change if u >= v else Q(0)
        second = change - first
        base = abs(change)**q / (u+v)**p
        check(abs(first)**q / u**p <= 2**p * base, "first denominator")
        check(abs(second)**q / v**p <= 2**p * base, "second denominator")
        check(first+second == change, "increment reconstruction")
        out["split_increments"] += 1
        if abs(change)**q / min(u, v)**p > 2**p * base:
            controls += 1
    check(controls > 0, "the smaller coordinate must fail some cases")
    out["smaller_coordinate_failures"] = controls


if __name__ == "__main__":
    result = Counter()
    bounds(result)
    charging(result)
    prefixes(result)
    uniformity(result)
    adding(result)
    print(json.dumps(dict(result), indent=2, sort_keys=True))
