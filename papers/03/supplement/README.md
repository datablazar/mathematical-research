# Strong comparisons and derivative continuity

From the directory above this folder run python3 -B verify.py. The script compares the computed results with the supplied records.

| Check | What it verifies |
| --- | --- |
| [payments.py](payments.py) | Replays a finite schedule with 416 issued reservations and 191 cancellations of held ones. Dropped top-ups, removal of restraint and reused codes are rejected separately. |
| [selections.py](selections.py) | Tests the weighted interval metric on 1,134 pairs, including 216 repeated arguments, and checks 2,673 cubic evaluations. Tests the small Lipschitz bounds at 1,170 points. All 18 input families violate the proposed Lipschitz constraint if thinning is omitted. |
| [reports.py](reports.py) | Tests 612 interval reports with a slow reference sequence and inaccurate predictions. The required delays keep all the tested inequalities valid. Omitting them creates 84 violations. |
| [common.py](common.py) | Exercises all three kinds of requirements at one denominator using synthetic reports. Checks 11,734 bounds following an issue, including 9,530 ratio tests for pairs and 1,150 tests for large multipliers. |
| [higher.py](higher.py) | Checks 21,870 neighbouring choices of interpolation knots, 960 endpoint values and derivatives, and 1,784 bounds obtained by grouping increments. Replacing nearest-gap choices with one-sided choices violates the diameter bound in 5,047 cases. |
| [orders.py](orders.py) | Checks 2,110 subset bounds and 2,700 interval bounds on separated scales. Tests 7,216 charges for signed record changes, 1,280 distinct program charges, finite payment rows and 108 binary prefix cases, including 22 carries. Checks 3,072 regroupings and 360 bounds on the rows used to separate finite orders from smoothness. Tests 108 assignments of increments between two denominators. Choosing the smaller coordinate breaks 48 bounds. |
| [deficit.py](deficit.py) | Checks 20,664 record examples, including 383 that need the second neighbouring cell, and the length margin on 181,873 program lengths. These tests do not calculate Kolmogorov complexity. |
| [Lean development](lean/payments/PAYMENTS.md) | Formalises the reservation budgets, tail estimate and exclusion argument under the stated hypotheses on reports. The file gives the separate Lean and Mathlib replay. |

A schedule can test the arithmetic of injuries. It cannot decide whether arbitrary candidate programs eventually report. Program enumeration, series transfer, the regularity of the interpolants and the assertions about Turing degrees require the manuscript arguments. The Lean development does not include those steps.
