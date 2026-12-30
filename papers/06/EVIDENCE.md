# 06 · Largest roots of polynomials with matching moments

Run `sh verify.sh` here with Python 3.10 or later. The script runs each program offline with assertions enabled and compares its output with the saved text or JSON file. All inputs come from the programs. Only the Python standard library is needed.

## Two moments

[check.py](check.py) examines 4,495,501 integer choices across degrees 3 through 3,000 for Corollary 5.2. At each degree n it tries every integer c from 2 through n − 1 in the reduced formula. Integer square roots enclose the radical terms with an error below n + 2 units after scaling. The gap between the best and second-best rounded values exceeds twice this error whenever there is a competitor. The script checks the location of the winner and whether the enclosure contains zero. It records two positive examples in [expected.txt](expected.txt). The search assumes the reduction to integer compositions.

## Additional checks

| Program | Computation | Reference output |
|---|---|---|
| [equality.py](equality.py) | Rational moment identities for 999 linear cases, 999 square cases and 1,200 cubic parameters, including the degree-28 example | [equality.json](equality.json) |
| [heights.py](heights.py) | Rational moment, derivative and interpolation tests on 180 grids, including 6,930 Hessian entries | [heights.json](heights.json) |
| [powers.py](powers.py) | Rational checks of curvature on 40 grids and an example where the sign changes on returning to the original scale | [powers.json](powers.json) |
| [loss.py](loss.py) | Floating-point diagnostics of the angular estimate at 21,060 sample points and the loss bound for 30 pairs | [loss.json](loss.json) |

The angular diagnostics use numerical tolerances and depend on the platform's mathematics library. The finite calculations cannot establish the general reduction, the asymptotic limit points or the uniform estimates. There is no Lean formalisation in this folder.
