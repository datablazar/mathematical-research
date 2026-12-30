# 04 · Davis inequalities and sharp moment growth on commuting grids

**Evidence level** — finite checks, with exact rational and numerical parts. No formal verification of the preprint is claimed.

## Reproduce

From this directory run `sh verify.sh` with Python 3.10 or later, a POSIX shell and `diff`. The [program](check.py) needs only the Python standard library. It uses seed 4730326. The wrapper requires every assertion to pass and compares the full output with [the reference counts](checks.txt). No data download is required.

## What the counts mean

- Exact atom masses test the commutation identities on small grids. A deliberately noncommuting grid must fail.
- The event scan counts 7,879,620 nonempty event tests across inputs and slices. It revisits subsets. The resulting constants are grid-specific. These tests do not establish a dimension-only bound.
- Numerical comparisons include 268 weighted pairings and reciprocal estimates, 188 restricted dual pairings, 564 interpolation cases and 6,912 three-coordinate reciprocal comparisons. The program uses floating-point means and fractional powers with relative and absolute tolerance 2 × 10⁻⁹.
- Rational tests include 464 evaluations of discontinuous costs, 22 fair product lower tests and six reverse walk lower tests. Negative controls test the role of the input dilation, the previous conditional mean and the half-density threshold.

## Formalisation boundary

A separate Lean development for an earlier argument concerns a local Fréchet derivative estimate for a cutoff function of a vector and two real variables. The current proof under “Testing against current conditional means” instead uses the scalar convexity estimate for a power of the conditional mean. The earlier formalisation therefore does not certify this step or the global martingale inequalities and is excluded from this supplement.
