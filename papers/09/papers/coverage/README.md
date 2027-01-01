# Sharp marginal coverage of interval tables under column deletion

Sohail Ahmed · Revised 1 January 2027

[Proof map](research/159/coverage/lean/README.md)

Run from this directory, `papers/coverage/`, in the extracted software supplement.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B research/160/replay.py coverage
python3 -B research/160/replay.py coverage --full
```

The core run uses only the Python standard library. Use Python 3.11 or newer with assertions enabled. The extended run includes the core and was checked on Python 3.13.18. Additional local Wolfram Language checks use `python3 -B research/160/replay.py coverage --only wolfram`. These require an activated local kernel and `wolframscript`. Saved outputs accompany the scripts. [Wolfram transcript](research/160/coverage/wolfram.txt). Each calculation checks only the claims it addresses.

## Reproduce the mathematics

The standard-library checks include direct negative-cycle tests, exact assignment mixtures, row patterns, equal interval lengths, odd remainders and the transformed catalogue illustration. The extended run adds NumPy 2.6.0 and SciPy 1.18.1. It includes the 24-cell witness and larger enumerations. The finite optimisation check reconstructs rational primal and dual certificates after using the solver. Successful finite examples cannot prove a sharp universal bound.

[Full transcript](research/160/coverage/replay.txt) · [Original variables](papers/review/round10/coverage/direct.py) · [Independent cycle enumeration](research/159/coverage/independent.py) · [Equal-length cases](papers/review/round10/coverage/equal.py)

The [five-column check](papers/review/round11/coverage/five.py) constructs rational weights and checks capacity inequalities for all 111,112 lists up to rotation and reflection, including lengths zero through six. It also verifies the 59 moves for the positive-length witness. The [order check](papers/review/round11/coverage/orders.py) uses a different argument, allowing all local orders consistent with reversed parallel edges, for odd dimensions 5 to 13. The [symbolic check](research/160/coverage/extra.wls) includes an explicit counterexample to an overstrong intermediate estimate. The paper uses the corrected value 1/88. The general result rests on a proof.

## Motivating example

This work uses the [NASA Exoplanet Archive](https://exoplanetarchive.ipac.caltech.edu/), operated by Caltech under contract with NASA through its Exoplanet Exploration Program. The source is the [Planetary Systems table](https://doi.org/10.26133/NEA12), retrieved on 28 December 2026. The example supplies no instance of a joint obstruction among the locally compatible tables.

The included [reduced tables](research/159/coverage/groups.json.gz) retain the exact positive endpoint ratios needed for the test. The outer array contains 466 tables. Within each, a row maps each observed index to two rational strings. Indices 0, 1 and 2 respectively represent bounds for powers 6, 4 and −3 of semimajor axis, period and flux. Each column was divided by its first available lower endpoint before taking logarithms. This only translates the unrestricted column offset. There are no logarithmic approximations in the test. The reduction preserves the selected constraints but discards names, original scales and rejected rows.

[Source receipt, query and hash](research/013/data/extended.json) · [Reduction and checks](research/159/coverage/derived.py) · [Source replay](research/159/coverage/catalogue.txt)

The full 20,802-row snapshot is separate. A current query can return changed data. To repeat selection and check every derived endpoint, place the original compressed extract in `research/013/data/extended.csv.gz` and run the following command. It checks the uncompressed SHA-256 against the receipt before using the original records.

```sh
python3 -B research/160/replay.py coverage --only catalogue
```

## Formal proofs

Use the pinned Lean 4.37.1 toolchain with Lake and `leanchecker` on the path. [The manifest](formal/lake-manifest.json) specifies the public mathlib dependencies. If the packages and compiled files are absent, `(cd formal && lake exe cache get)` fetches them. The checks themselves need no private code or data beyond this copy.

The article library has 74 [indexed statements](formal/claims.tsv) and their full set of 69 local dependency modules. Build the reduced library first. The audit rejects unsafe declarations and axiom dependencies outside the allowed three. The next two commands check the separate theorem on equal lengths, the point case, the smaller linear programme for a common target, and two deliberately altered proofs.

```sh
(cd formal && lake build BlueSkies && lake env lean Audit.lean && lake env leanchecker --fresh BlueSkies)
sh research/159/coverage/lean/check.sh
python3 -B research/159/coverage/lean/control.py
sh research/160/coverage/lean/check.sh
```

The last command checks the [sharp correction](research/160/coverage/lean/ExtraResult.lean) at the table level, including positive lengths and the exact five-column value. The intermediate modules check the directed price, degree reduction, adjacency of the two exceptional positions, consistency of path order, both end orders and the resulting recurrence. [Kernel and axiom audit](research/160/coverage/lean/replay.txt). These ten modules supplement the 69-module library and the separate equal-length theorem. The new theorem concerns odd d ≥ 5, at most 2d+1 rows and at most three cells per row. Other odd corrections remain open.

Read the mathematical map in Section 8 of the article against the corresponding formal statements. The catalogue screen and historical comparisons are separate from this audit.

The article discloses the AI assistance used in the research and drafting. The verification records describe the scope of specific arguments. They do not imply independent human review or establish priority.

## Additional manuscript check

Six-row discontinuity. All subsets of the original cells are tested at four parameter values. These extensions have written proofs outside Lean. Run `python3 -B research/162/width.py` and compare the [saved output](research/162/width.txt). The optional symbolic check uses `wolframscript -local -file research/162/width.wls`. Compare its [transcript](research/162/width-wolfram.txt).

A common allocation and strict cycle certificates through t = 1/6. Run `python3 -B research/163/coverage.py` and compare the [transcript](research/163/coverage.txt).
