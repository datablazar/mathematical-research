# Recovering principal angles from the larger of two squared projections

Sohail Ahmed · Revised 1 January 2027

[Proof map](research/159/calendar/lean/README.md)

Run from this directory, `papers/calendar/`, in the extracted software supplement.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B research/160/replay.py calendar
python3 -B research/160/replay.py calendar --full
```

The core run uses only the Python standard library. Use Python 3.11 or newer with assertions enabled. The extended run includes the core and was checked on Python 3.13.18. Additional local Wolfram Language checks use `python3 -B research/160/replay.py calendar --only wolfram`. These require an activated local kernel and `wolframscript`. Saved outputs accompany the scripts. [Wolfram transcript](research/160/calendar/wolfram.txt). Each calculation checks only the claims it addresses.

## Reproduce the mathematics

The core uses synthetic calendars only. It checks the nine- and 31-visit pairs, the eight-visit moment example, counting of odd moments, stability and both dimension-independent confidence bounds. The extended checks use NumPy 2.6.0, SciPy 1.18.1, python-flint 0.9.0 and SymPy 1.14.0. They include two independent approaches to tail integration and a separate simulation. Last digits of numerical checks can depend on the libraries.

[Transcript](research/160/calendar/replay.txt) · [Alternative inverse proof](research/159/calendar/alternative.md) · [Finite odd-moment bound](research/159/calendar/odd.md) · [Eight visits](research/159/calendar/eight.py)

The [complex Gram check](research/160/calendar/phase.wls) starts from the two nine-date lists. It also verifies the worst-case confidence cutoffs. The [independent calculation](papers/review/round11/calendar/check.py) bounds the logarithms by rational series, computes the change in the centred complex product, and compares different quadrature orders at both thresholds. The [integer enclosures](papers/review/round10/calendar/tail_integer.py) at power 0.42 are separate from this numerical comparison. For the [uniform confidence construction](papers/review/round10/independent/precision.py), the first nontrivial guarantee at 95% coverage occurs at 2,124 independent repetitions. More measurements within one calendar still yield only one maximum.

## Detecting equal angles

Run `python3 -B equal_angles.py` for the [exact polynomial and coefficient checks](equal_angles.py). The population inequality and its sharpness have written proofs. These checks are separate from the Lean proof of identification. Appendix A uses simultaneous confidence bounds for separation. The population formula alone gives no sampling guarantee.

## Exploratory grid comparison

The exploratory comparison, retained here for transparency, used the same synthetic calendars A and B. It changes both the number of frequencies and the threshold rule. No observations or figures from a survey are required. The [replay](research/160/calendar/transfer.py) checks a digest of all original paired hit decisions. The fitted threshold is an experimental convention. The comparison supplies no validation of that convention.

* On each calendar use the same 262,144 vectors of 31 independent standard normal entries, NumPy PCG64 seed 154003. Compute centred least-squares powers at frequencies (j + 1/2)/630 for j from 0 to 387. On integer dates the frequencies f and 1−f give the same plane, so some entries are duplicates. Keep all entries.
* Sort powers from smallest to largest. Select entries 195–368 inclusive, numbering from one. Let L be the smallest selected power. Split the selected range into ten bins of equal width h, each left closed and right open except that the last includes the right endpoint. Regress natural log counts of nonempty bins on their centre indices 0.5, 1.5, …, 9.5 by ordinary least squares with an intercept.
* With fitted slope b < 0, count a hit if the largest of all 388 powers exceeds L − h log(388000)/b. Count no hit otherwise. There were no zero slopes. This choice for the nondecreasing fits is part of the definition.
* There were 30 hits on A and 25 on B with two shared. Under equal marginal hit probabilities and independent pairs, conditioning on 51 discordances gives a fair binomial. Doubling the probability of at most 23 gives [0.57584935](research/160/calendar/transfer.txt). This inconclusive result does not establish equality.

## Formal proofs

Use the pinned Lean 4.37.1 toolchain with Lake and `leanchecker` on the path. [The manifest](formal/lake-manifest.json) specifies the public mathlib dependencies. If the packages and compiled files are absent, `(cd formal && lake exe cache get)` fetches them. The checks themselves need no private code or data beyond this copy.

The [formal statement](research/159/calendar/lean/NineVisits.lean) checks both fixed frequencies, equality of the squared windows at every real frequency and the strict false-alarm inequality at 37/50. It uses the actual least-squares statistic with nine independent Gaussian observations. A separate proof starts from a uniform direction and the actual orthogonal projections and covers the full arbitrary-rank inverse theorem. The general comparison interval, finite summaries, confidence and stability bounds, 31-visit estimates and exploratory grid comparison have written or computational checks only.

```sh
sh research/159/calendar/lean/check.sh
sh research/160/calendar/lean/check.sh
```

The second command builds the [inverse theorem](research/160/calendar/lean/Joint.lean) from eighteen modules and audits every declaration. The [definitions and spherical reduction](research/160/calendar/lean/ProjectionInverse.lean) use [actual projections between subspaces](research/160/calendar/lean/PrincipalBases.lean). The proof passes from the [uniform measure](research/160/calendar/lean/PolarLaw.lean) to the [Gaussian principal coordinates](research/160/calendar/lean/Frames.lean), proves the [shared Cauchy transform](research/160/calendar/lean/Inverse.lean) and recovers [all multiplicities](research/160/calendar/lean/Spectrum.lean). The [tests](research/160/calendar/lean/Controls.lean) include two planes in dimension three with a common direction. [Full audit transcript](research/160/calendar/lean/replay.txt). Identification uses the population law at a common known dimension and rank. It does not give a sample-size guarantee.

The article discloses the AI assistance used in the research and drafting. The verification records describe the scope of specific arguments. They do not imply independent human review or establish priority.

## Additional manuscript check

Sharp two-sided separation bounds and interval propagation. The direct projection check needs NumPy. These extensions have written proofs outside Lean. Run `python3 -B research/162/separation.py` and compare the [saved output](research/162/separation.txt). The optional symbolic check uses `wolframscript -local -file research/162/separation.wls`. Compare its [transcript](research/162/separation-wolfram.txt).

Incompatible moment intervals and the ideal-centre repetition cutoffs. Run `python3 -B research/163/calendar.py` and compare the [transcript](research/163/calendar.txt).
