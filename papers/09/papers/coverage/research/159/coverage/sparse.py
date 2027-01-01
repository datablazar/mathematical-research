"""Recheck the exact finite LPs without opening the separate archive snapshot."""

import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "papers/review"))
from check_coverage import solve, witness

if not __debug__:
    raise SystemExit("Use an interpreter with assertions enabled")
for word, expected in zip(
    ("", "1", "12", "121", "3211", "13211", "213211"),
    ("5/6", "7/9", "7/9", "16/21", "3/4", "3/4", "29/39"),
):
    for pairs, expand in product(range(4), range(2)):
        table = witness(word, pairs, expand)
        score, cycles, cuts = solve(table)
        assert score == F(expected), (pairs, expand, word, score)
    print("r", 3 + len(word), "sparse enlarged witness", score, cycles, cuts)
assert sum(map(len, table)) == 24 and cycles == 66 and cuts == 1312
print("56 finite LPs checked by exact primal and dual inequalities.")
