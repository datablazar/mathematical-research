# 07 · Random spanning forests and skipped totals in integer optimisation

Run `sh verify.sh` here with Python 3.10 or later. The script runs the three programs offline with assertions enabled and compares their output with the saved text and JSON files. The inputs are generated in the code. Only the Python standard library is needed.

## Exact finite checks

* [forests.py](forests.py) compares clipped volumes with a separate enumeration of rooted forests. The five graphs give 178 ordered partitions of positive volume. The computation checks the starting offset and two boundary directions per graph. In [forests.json](forests.json) a 1 marks an attainable total and a 0 marks a skip.
* [recovery.py](recovery.py) checks 280 jump and offset events geometrically at dimensions two and three. It recovers 18 normalised inverses in dimensions two through ten from 420 exact probabilities. In dimensions above three the probabilities come from the formula itself. Nine pairs near degeneracy also illustrate the effect of rounding. See [recovery.json](recovery.json).
* [check.py](check.py) eliminates the price in a two-site example. When the price weights match the shifts, each rotation of 100 has probability 1/5 and each rotation of 110 has probability 2/15. With equal price weights and unequal shifts, the success probability is 5/7. Further rational checks cover sample members of the lower-bound family in dimensions 2, 3 and 5 and the 256-part upper sum for the integral in Appendix A.

## Simulation

The final line of [expected.txt](expected.txt) comes from the floating-point portion of [check.py](check.py). Wilson's algorithm with Python seed 7007 gave a median longest run of six over 6,000 simulated forests at 200 sites. The exact checks precede this simulation. A change in numerical platform may affect the random walks.

Finite examples cannot establish the general minimax lower bound, the successive-jump construction for arbitrary weights, the spectral limit or the Poisson limit. There is no Lean formalisation in this folder.
