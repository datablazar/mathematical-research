# Mathematical preprints

**Sohail Ahmed** · The Open University, United Kingdom · [ORCID](https://orcid.org/0009-0001-1404-9484)

These seven preprints have not been peer reviewed. Select a title to open the PDF or follow its DOI to Zenodo.

| Preprint (PDF) and DOI | Main result and significance |
|---|---|
| 01 · [The range of Solovay derivatives at random reals](papers/01/01-Ahmed-Solovay-v1.pdf)<br>[10.5281/zenodo.25794252](https://doi.org/10.5281/zenodo.25794252) | A Solovay derivative measures the limiting ratio of the errors in two computable approximations. When the reference number is algorithmically random and approximable from below, we show that the possible ratios for approximations of finite total variation form a real closed field. Changing the reference number within this class leaves the field unchanged. |
| 02 · [Semicomputable directions and unattained Solovay derivatives](papers/02/02-Ahmed-Directions-v1.pdf)<br>[10.5281/zenodo.25794264](https://doi.org/10.5281/zenodo.25794264) | We classify the sets of computable directions along which a point’s projection can be approximated from below, resolving a problem of Hoyrup and Stull. We also show that the upper and lower Solovay derivatives can agree even when no computable pair of approximations achieves that common value as its limiting error ratio. |
| 03 · [Strong Solovay reducibility and continuity of the derivative](papers/03/03-Ahmed-Continuity-v1.pdf)<br>[10.5281/zenodo.25794267](https://doi.org/10.5281/zenodo.25794267) | Strong Solovay reducibility relates two numerical approximations through a differentiable function whose derivative vanishes at the reference point. We construct two positive reals approximable from below for which no such function has a continuous derivative. The obstruction persists even though the derivative can be made uniformly as small as desired. |
| 04 · [Davis inequalities and sharp moment growth on commuting grids](papers/04/04-Ahmed-Davis-v1.pdf)<br>[10.5281/zenodo.25794271](https://doi.org/10.5281/zenodo.25794271) | For martingales on grids with commuting filtrations, we show that the expected maximum and the expected square function, which measures accumulated variation through squared increments, bound each other up to constants depending only on dimension. This resolves the discrete two-parameter question recorded by Imkeller in 1989 without imposing additional regularity assumptions. |
| 05 · [The sharp degree bound for the mixed second derivative](papers/05/05-Ahmed-Derivatives-v1.pdf)<br>[10.5281/zenodo.25794273](https://doi.org/10.5281/zenodo.25794273) | For trigonometric polynomials of degree at most <i>N</i> in two variables, we show that the best constant bounding the L¹ norm of the mixed second derivative by the sum of the corresponding pure derivative norms grows like log <i>N</i> / log log <i>N</i>. This quantifies precisely how the bound deteriorates as higher frequencies enter. |
| 06 · [Largest roots of polynomials with matching moments](papers/06/06-Ahmed-Largest-roots-v1.pdf)<br>[10.5281/zenodo.25794275](https://doi.org/10.5281/zenodo.25794275) | How much can two polynomials with nonnegative real roots differ in their largest roots if their first <i>k</i> power sums agree? For fixed <i>k</i> ≥ 2 and degree <i>n</i>, we show that the maximum ratio grows like <i>n</i><sup>1/<i>k</i></sup> and determine the leading constant. This removes the dependence of an earlier lower bound on Erdős’s girth conjecture. |
| 07 · [Random spanning forests and skipped totals in integer optimisation](papers/07/07-Ahmed-Forests-v1.pdf)<br>[10.5281/zenodo.25794292](https://doi.org/10.5281/zenodo.25794292) | In integer optimisation, some totals are never optimal at any price per unit. For a class of quadratic costs defined on networks, we derive the distribution of the entire pattern of attainable and skipped totals from a random spanning forest. Each tree contributes one attainable total followed by one skip for every additional vertex. |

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
