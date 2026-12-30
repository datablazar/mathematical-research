# Semicomputable directions

From the directory above this folder run python3 -B verify.py. The script compares the computed results with the supplied records.

| Check | Coverage |
| --- | --- |
| [Priority schedule](priority.py) | Solves 156 rational nearest-point problems in two dimensions, including false witnesses with fixed slack. Tracks 188 actions with 112 cancellations and checks every held tail. Exercises the finite wedges around slope one and the supporting form on the parabola. |
| [Unavoidable limits](unavoidable.py) | Tests 24 successive matches across a growing list of oscillating replacement pairs, with 600 exact coordinate comparisons and 120 checks of the positive-part estimate. In 41 controls, small absolute differences alone lose the target ratio or the sign of the denominator. |
| [Least sets of limits](clusters.py) | Checks 300 tails, 90 protected observations and 14,258 bounds for the two numerator shifts. Removing a coding rank gives an incorrect limiting direction in a finite control. Tests 72 grouped tails for reordered computable denominators. |
| [Mixed domains](mixed.py) | Checks 1,331 directions and a history with 25 actions and 13 erased marks. Reusing a previously listed coordinate after an injury is caught by a separate negative control. |
| [Clocks](clock.py) | Checks 71 priority actions, 266 source inequalities, 71 bounds on future losses, 196 covering tests and 28 isolating intervals. |
| [Compact targets](clock_compact.py) | Tests 11,550 corrected estimates, 1,824 source inequalities, 289 chord identities and 28 blocks of support inequalities. Without the correction, five estimates overshoot. |
| [Lean proof and instructions](lean/priority/PRIORITY.md) | Checks the scheduling and convergence argument for an array of approximants, including relative errors and projected tail bounds. Also gives a consistent real-line example. Requires a separate installation of Lean and Mathlib. |

The matching checks use artificial rational limits. They test finite estimates only. Noncomputability, compactness and asymptotic conclusions in the matching and speed arguments are proved in the paper.

The cluster checks use finite halting patterns and simulated rational outputs. They verify finite inequalities, with no claim about the truth of arbitrary halting queries. The Lean argument concerns the earlier construction of directions.

The scheduling tests supply finite observations and candidate outputs directly. They exercise the subsequent choices without assuming that convergence or totality could be decided by a finite procedure. The earlier-row tail argument in the paper is nonuniform. The formal proof covers the analytic estimate, leaving the computability consequence to the paper.
