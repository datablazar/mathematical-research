# NM-013 · Directional maximal inequalities away from the wave cone

[Preprint v1](https://doi.org/10.5281/zenodo.25895346) · [Software v1.1](https://doi.org/10.5281/zenodo.25895348) · [PDF](13-Ahmed-Wave-v1.pdf)

Lean verifies selected arguments on maximal products, frequency lines, changes of centre, planar windows, crossings and simultaneous divergence. Python and Wolfram Language test finite examples. Theorems 1.1–1.5, including the classification of singular directions, remain written proofs.

Run `sh verify.sh` here for the six Python studies. For the full replay, follow the [dependency and replay instructions](supplement/README.md#reproduce-the-checks) and run `python3 -I -B replay.py` inside `supplement/`. The runner also compares the outputs of ten Wolfram Language scripts and rebuilds and checks 43 Lean modules.

| Evidence | What to inspect |
|---|---|
| [Lean declarations and axiom reports](supplement/expected/lean.txt) | The hypotheses of the 150 inspected statements and the definitions they use |
| [Wolfram Language output](supplement/expected/wolfram.txt) | Exact identities, finite examples and a labelled high-precision test |
| [Python output](supplement/expected/python.txt) | Frequency constraints and controls before and after correction |

Appendix C connects the checks to the arguments. In one study, 16,640 of 19,088 nonzero frequency instances fail the constraint before correction and all pass afterwards. This verifies the finite construction. It cannot distinguish the asymptotic rates on page 1.

The [supplement files](supplement/) reproduce the contents of the software archive. The code uses MIT and the paper, original documentation and reference outputs use CC BY 4.0. This is a preprint without peer review.
