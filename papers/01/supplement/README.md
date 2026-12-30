# The range of Solovay derivatives

From the directory above this folder run python3 -B verify.py. The script compares the computed results with the supplied records.

| Check | What it verifies |
| --- | --- |
| [chords.py](chords.py) | Checks 1,200 tail decompositions, 2,700 charges for stale terms, 6,561 challenge paths and 3,125 histories of the changing priority order. |
| [cutoff.py](cutoff.py) | Compares greedy hits with every certified subsequence on a depth-ten tree, checks the signed Taylor estimate in mean, and exercises 128 restarts. Omitting the uncertainty in the unseen part of the cell creates 239 false hits. |
| [jumps.py](jumps.py) | Checks an energy identity over 128 paths, four dyadic merge examples, 500 rounding steps, 5,103 digit tests, 1,024 sign histories and 6,144 consecutive pairs. It detects a change to the timing of the bets. |
| [tables.py](tables.py) | Checks 1,023 conditional means and rejects 20 defective tables whose faults are invisible along one path. |
| [witnesses.py](witnesses.py) | Checks 511 sibling slopes, 19,683 arrays of perturbations in two interpretations, and 1,344 online witness histories. Using the wrong sibling changes 463 results. Doubling the marking threshold fails in 144 histories. |
| [verify_field.py](verify_field.py) | Checks 32,896 prefix pairs, 84 variation and rounding paths and 580 two-dimensional crossings. It includes an example with large negative ordinary secants outside the random setting. |

The examples explain why the argument uses selected crossings together with a separate limit theorem. They cannot certify that a real is random, classify all approximation procedures or prove the infinite estimates.
