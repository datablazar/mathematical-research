"""Cross-check Harary (2026), p. 9, in the common-box solver.

The exact data below are from doi-free preprint 2612.05262v1,
https://hexagonmath.org/pdf/2612.05262v1#page=9 .
This is a regression test against an earlier result.
"""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "research/146"))
from rectangle import bounds, root

if not __debug__:
    raise SystemExit("Use an interpreter with assertions enabled")
data = [(-1, -1), (-1, 0), (F(-1, 2), 0), (0, 1), (F(-1, 2), 1)]
_, top = bounds(data, 2, (-1, 1), (-1, 1))
rad = root(F(21))
p = (-1, (3 - rad) / 2)
q = ((rad - 5) / 4, 1)
assert top.signed_square == (37 + 8 * rad) / 100
assert (1, *p) in top.witness and (1, *q) in top.witness
print("Reproduced Harary p. 9 at both locations, signed square (37+8 sqrt(21))/100.")
