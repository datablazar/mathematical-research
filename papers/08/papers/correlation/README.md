# Sharp algebraic degrees for Pearson correlation with interval data

Sohail Ahmed · Revised 1 January 2027

[Proof map](research/159/correlation/lean/README.md)

Run from this directory, `papers/correlation/`, in the extracted software supplement.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B research/160/replay.py correlation
python3 -B research/160/replay.py correlation --full
```

The core run uses only the Python standard library. Use Python 3.11 or newer with assertions enabled. The extended run includes the core and was checked on Python 3.13.18. Additional local Wolfram Language checks use `python3 -B research/160/replay.py correlation --only wolfram`. These require an activated local kernel and `wolframscript`. Saved outputs accompany the scripts. [Wolfram transcript](research/160/correlation/wolfram.txt). Each calculation checks only the claims it addresses.

## Reproduce the mathematics

The standard-library checks cover sharpness at seven records, the earlier two-location example, a comparison-only scan against 894,876 count pairs, and a separate face enumeration for 1,976 endpoints in small common rectangles. The face enumeration checks the endpoints and witnesses with independent field comparisons. The extended run adds SymPy 1.14.0 and includes a further 1,024-box search. A successful search or interval bound is evidence on the tested inputs.

[Common rectangle solver](research/146/rectangle.py) · [Exact field arithmetic](research/146/quadratic.py) · [Example](research/159/correlation/precedent.py) · [Extended transcript](research/160/correlation/replay.txt)

From the root, try `python3 -B research/146/rectangle.py`. To call `bounds(points, k, xlim, ylim)`, add `research/146` to the Python import path. Supply integers, fractions or exact decimal strings. Pass two nonconstant columns of pairs, a positive integer count and one closed interval per coordinate. The two outputs are the minimum and maximum in increasing order. If the returned signed square is $u$, the endpoint is $\operatorname{sign}(u)\sqrt{|u|}$. Each witness lists the multiplicities and coordinates of the added points. The implementation uses integer division and square-root simplification. The operation count in the paper is for its comparison scan, with $k$ counted by value. The script accepts a common rectangle only.

The examples and stress inputs are synthetic or algebraic. The published comparison in [Harary, pp. 8–9](https://hexagonmath.org/pdf/2612.05262v1#page=8) supplies the regression case in `precedent.py`. The article confines its two algorithmic counterexamples to the cited report versions.

The [separate corner check](papers/review/round11/correlation/corners.py) evaluates the 64 ordered corner triples without calling the solver. It checks the five-, six- and eight-record examples. In a control with the second retained value changed from 6 to 5, two added locations suffice. The full real domain, including interior values, is covered by the additional Lean statement below.

## Formal proofs

Use the pinned Lean 4.37.1 toolchain with Lake and `leanchecker` on the path. [The manifest](formal/lake-manifest.json) specifies the public mathlib dependencies. If the packages and compiled files are absent, `(cd formal && lake exe cache get)` fetches them. The checks themselves need no private code or data beyond this copy.

The [main theorem](research/159/correlation/lean/FaceDegree.lean) includes the field-valued witness for each endpoint. The [seven-record example](research/159/correlation/lean/DegreeSix.lean) includes the four disjoint squares of positive area. The [common-rectangle theorem](research/159/correlation/lean/CommonDegree.lean) and its [five-record sharp example](research/159/correlation/lean/DegreeFour.lean) are separate proofs. The formal argument for degree does not verify the search implementation or its cost.

```sh
python3 -B research/159/correlation/lean/check.py
sh research/160/correlation/lean/check.sh
```

[ThreeCorners](research/160/correlation/lean/ThreeCorners.lean) imports the same Pearson definition and proves both the exact maximum and the classification of every maximising completion up to permutation. The second command replays the location and three-corner proofs, audits their declarations and tests a deliberately weakened inequality. The [endpoint proof](research/160/correlation/lean/Locations.lean) handles both signs and the lower count of five. The [mean test](research/160/correlation/lean/SupportMean.lean) uses finite replacements and Cauchy’s inequality. The separate [nonpositive](research/160/correlation/lean/SupportCorners.lean), [positive nonunit](research/160/correlation/lean/SupportPositive.lean) and [unit](research/160/correlation/lean/SupportUnit.lean) proofs include degenerate rectangles. The [controls](research/160/correlation/lean/SupportTests.lean) distinguish the boundary from the corners and verify that the example lies outside the mean condition. The scan, its cost, the implementation and Appendix A remain outside these formal proofs. [Additional proof transcript](research/160/correlation/lean/replay.txt).

The article discloses the AI assistance used in the research and drafting. The verification records describe the scope of specific arguments. They do not imply independent human review or establish priority.

## Additional manuscript check

Repeated rectangles. The checks cover grouped negative cases and compressed matrix entries. They do not implement the full positive search. These extensions have written proofs outside Lean. Run `python3 -B research/162/groups.py` and compare the [saved output](research/162/groups.txt). The optional symbolic check uses `wolframscript -local -file research/162/groups.wls`. Compare its [transcript](research/162/groups-wolfram.txt).

Positive grouped versus labelled faces in three examples. Requires NumPy. The check stops on unresolved top eigenvalue ties. Run `python3 -B research/163/correlation.py` and compare the [transcript](research/163/correlation.txt).
