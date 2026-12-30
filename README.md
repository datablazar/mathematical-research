# Mathematical preprints

**Sohail Ahmed** · The Open University, United Kingdom · [ORCID](https://orcid.org/0009-0001-1404-9484)

These seven preprints have not been peer reviewed. Select a title to open the PDF or follow its DOI to Zenodo.

| Preprint (PDF) and DOI | Principal contributions |
|---|---|
| 01 · [The range of Solovay derivatives at random reals](papers/01/01-Ahmed-Solovay-v1.pdf)<br>[10.5281/zenodo.25794252](https://doi.org/10.5281/zenodo.25794252) | **Answered Question 2 of Hoyrup, Nava Saucedo and Stull in the negative.** We proved that some Δ⁰₃ real numbers cannot occur as Solovay derivatives, even when the random reference number can vary with the target. We also proved that the attainable values form a real closed field independent of the choice of random reference number approximable from below. |
| 02 · [Semicomputable directions and unattained Solovay derivatives](papers/02/02-Ahmed-Directions-v1.pdf)<br>[10.5281/zenodo.25794264](https://doi.org/10.5281/zenodo.25794264) | **Resolved two open questions in computability theory.** We solved Hoyrup and Stull’s classification problem by determining exactly which sets of directions allow a point’s projections to be approximated from below. We also answered Question 1 of Hoyrup, Nava Saucedo and Stull by constructing an example where the upper and lower Solovay derivatives agree, yet no computable pair of approximations attains their common value. |
| 03 · [Strong Solovay reducibility and continuity of the derivative](papers/03/03-Ahmed-Continuity-v1.pdf)<br>[10.5281/zenodo.25794267](https://doi.org/10.5281/zenodo.25794267) | **Answered a question of Kumabe, Miyabe and Suzuki by constructing a counterexample.** Even for two positive real numbers approximable from below, strong Solovay reducibility can hold without any continuously differentiable function witnessing it. We proved that the derivative can nevertheless be made uniformly as small as desired. |
| 04 · [Davis inequalities and sharp moment growth on commuting grids](papers/04/04-Ahmed-Davis-v1.pdf)<br>[10.5281/zenodo.25794271](https://doi.org/10.5281/zenodo.25794271) | **Proved the discrete two-parameter Davis inequality recorded by Imkeller in 1989.** We extended the result to grids of any finite dimension with commuting filtrations. The expected maximum of a martingale and its expected square function bound each other up to dimension-dependent constants, without additional regularity assumptions. |
| 05 · [The sharp degree bound for the mixed second derivative](papers/05/05-Ahmed-Derivatives-v1.pdf)<br>[10.5281/zenodo.25794273](https://doi.org/10.5281/zenodo.25794273) | **Closed the gap between the known upper and lower bounds for the mixed second derivative.** For trigonometric polynomials of degree at most <i>N</i>, we proved that the optimal L¹ comparison with the pure second derivatives grows like log <i>N</i> / log log <i>N</i>. This sharpens the exponent conjectured by Kazaniecki and Wojciechowski. The growth exceeds every smaller power of log <i>N</i> yet falls short of log <i>N</i> itself. |
| 06 · [Largest roots of polynomials with matching moments](papers/06/06-Ahmed-Largest-roots-v1.pdf)<br>[10.5281/zenodo.25794275](https://doi.org/10.5281/zenodo.25794275) | **Gave an unconditional proof of a bound that previously depended on Erdős’s girth conjecture and determined its leading constant.** For degree-<i>n</i> polynomials with nonnegative real roots whose first <i>k</i> power sums agree, we proved that the largest possible ratio of their largest roots grows as <i>n</i><sup>1/k</sup> for each fixed <i>k</i> ≥ 2. |
| 07 · [Random spanning forests and skipped totals in integer optimisation](papers/07/07-Ahmed-Forests-v1.pdf)<br>[10.5281/zenodo.25794292](https://doi.org/10.5281/zenodo.25794292) | **Derived an exact law for which totals a price can enforce in integer optimisation.** For a class of quadratic network costs, we proved that a random spanning forest determines the entire pattern of gaps. Each tree contributes one attainable total followed by one skipped total per additional vertex. We also determined the minimum number of success probabilities needed to recover the cost up to scale. |

[Evidence by paper](#evidence-by-paper) · [Reproduce the results](#reproduce-the-results) · [Software archive](https://doi.org/10.5281/zenodo.25794543) · [PDF checksums](papers.json)

## Reproduce the results

Use Python 3.13, a POSIX shell and diff. The finite checks run offline with the standard library. From this directory run all seven suites or select one.

```sh
sh verify.sh
sh verify.sh 07
```

The runner checks the release manifest, then compares results with saved outputs. A mismatch stops the run. Inspect the first differing result before changing any expected output. Floating-point results may depend on the platform.

## Evidence by paper

| Paper | Guide | Scope | Manuscript DOI |
|---|---|---|---|
| [01 PDF](papers/01/01-Ahmed-Solovay-v1.pdf) | [Solovay derivatives](papers/01/EVIDENCE.md) | Finite constructions and controls | [10.5281/zenodo.25794252](https://doi.org/10.5281/zenodo.25794252) |
| [02 PDF](papers/02/02-Ahmed-Directions-v1.pdf) | [Semicomputable directions](papers/02/EVIDENCE.md) | Finite schedules and 21 conditional Lean declarations | [10.5281/zenodo.25794264](https://doi.org/10.5281/zenodo.25794264) |
| [03 PDF](papers/03/03-Ahmed-Continuity-v1.pdf) | [Strong Solovay reducibility](papers/03/EVIDENCE.md) | Finite reports and 25 Lean declarations for a supplied report table | [10.5281/zenodo.25794267](https://doi.org/10.5281/zenodo.25794267) |
| [04 PDF](papers/04/04-Ahmed-Davis-v1.pdf) | [Davis inequalities](papers/04/EVIDENCE.md) | Finite inequalities and numerical controls | [10.5281/zenodo.25794271](https://doi.org/10.5281/zenodo.25794271) |
| [05 PDF](papers/05/05-Ahmed-Derivatives-v1.pdf) | [Mixed second derivative](papers/05/EVIDENCE.md) | Exact finite checks | [10.5281/zenodo.25794273](https://doi.org/10.5281/zenodo.25794273) |
| [06 PDF](papers/06/06-Ahmed-Largest-roots-v1.pdf) | [Largest roots](papers/06/EVIDENCE.md) | Integer checks and numerical diagnostics | [10.5281/zenodo.25794275](https://doi.org/10.5281/zenodo.25794275) |
| [07 PDF](papers/07/07-Ahmed-Forests-v1.pdf) | [Random forests](papers/07/EVIDENCE.md) | Exact checks and a seeded simulation | [10.5281/zenodo.25794292](https://doi.org/10.5281/zenodo.25794292) |

## Check the formal results

Use Lean 4.37.1 with leanchecker on PATH and built Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Supply its absolute path. This separate command requires a writable working copy.

```sh
sh verify.sh lean /absolute/path/to/mathlib4
```

The scripts compile the modules, replay them with leanchecker and compare the reported axiom dependencies against saved transcripts. These results require the assumptions described in the guides for 02 and 03. No complete preprint is formally verified. The GitHub workflow runs only the finite checks.

## Citation and use

See [CITATION.cff](CITATION.cff) for the software citation. Cite the relevant paper for the mathematics. Code and Lean files use MIT. Original documentation and reference data use CC BY 4.0. See the [licence guide](LICENSE.md).

OpenAI Codex assisted with research, proofs, checks and writing. Claude Science reviewed earlier drafts.
