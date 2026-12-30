"""Exact finite tests for the two deficiency arguments.

At precision n, replay jumps restricted to indices through j. Check that
replacement records have the claimed counts and the final three cells
cover all possible tail carries. Check the bit margin in the lower bound
against all tested program lengths. This does not calculate complexity.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
import json


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def records():
    trials = carries = omitted = replacements = 0
    for prior, d, M in product((Q(1, 256), Q(7, 16)), (Q(1, 8),Q(1, 32)), (1,2,3)):
        for length in range(1,8):
            for flags in product(range(2), repeat=length):
                if sum(flags)>M:
                    continue
                for n in range(1,7):
                    step = Q(1, 1<<n)
                    r = a = Q(0)
                    count = 0
                    for bit in flags:
                        a += d if bit else prior
                        if a-r>=step:
                            count += 1
                            r = a
                    check(count <= length-sum(flags)+M*min(1,d/step), "record cost")
                    replacements += count
                    for tail in (0, step/2, step*Q(7,8)):
                        shift = floor((a+tail)/step)-floor(r/step)
                        check(0 <= shift <= 2, "final cell")
                        carries += (shift==2)
                        if sum(flags) in (0,M):
                            short = M*d if sum(flags) else 0
                            short += (length-sum(flags))*prior
                            check(short==a and floor((a+tail)/step)-floor(short/step) in (0,1),
                                  "full or empty")
                            omitted += 1
                        trials += 1
    check(carries>0, "second neighbour")
    return dict(traces=trials, replacements=replacements,
                second_neighbour_needed=carries, full_or_empty=omitted)


def lengths():
    comparisons = off_by_one = 0
    for s,e in product((Q(5,4),Q(3,2),Q(2),Q(11,3)), range(1,13)):
        for n in range(ceil(2*s*e)+1,129):
            bound = floor((n-1)/s)-e
            for k in range(bound+1):
                check(ceil(s*(e+k)) <= n-1, "missed term too small")
                comparisons+=1
            if ceil(s*floor(n/s)) > n-1:
                off_by_one += 1
    check(off_by_one>0, "weak length fails to guarantee the margin")
    return dict(program_lengths=comparisons, weak_margin_failures=off_by_one)


if __name__ == "__main__":
    print(json.dumps(dict(records=records(), lower_bounds=lengths()), indent=2))
