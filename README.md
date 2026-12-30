# Mathematical preprints

**Sohail Ahmed** · The Open University, United Kingdom · [ORCID](https://orcid.org/0009-0001-1404-9484)

These seven preprints have not been peer reviewed. Select a title to open the PDF or follow its DOI to Zenodo.

| Preprint (PDF) and DOI | What we found and why it matters |
|---|---|
| 01 · [The range of Solovay derivatives at random reals](papers/01/01-Ahmed-Solovay-v1.pdf)<br>[10.5281/zenodo.25794252](https://doi.org/10.5281/zenodo.25794252) | As two estimates improve, the ratio of their remaining errors can settle on a number. With a random number as the benchmark, we found an exact threshold for how often estimates of a candidate number can fluctuate before we lose the guarantee that it can arise as such a ratio. |
| 02 · [Semicomputable directions and unattained Solovay derivatives](papers/02/02-Ahmed-Directions-v1.pdf)<br>[10.5281/zenodo.25794264](https://doi.org/10.5281/zenodo.25794264) | We classified which directions can give measurements of a point that a computer can approximate from below. We also found cases where upper and lower bounds agree on a single error ratio, yet no pair of algorithms achieves it. |
| 03 · [Strong Solovay reducibility and continuity of the derivative](papers/03/03-Ahmed-Continuity-v1.pdf)<br>[10.5281/zenodo.25794267](https://doi.org/10.5281/zenodo.25794267) | A curve that converts one approximation into another can be flat at the target while its slope keeps fluctuating nearby. We showed that sometimes no alternative conversion can remove those fluctuations, even though we can make every slope as small as we like. |
| 04 · [Davis inequalities and sharp moment growth on commuting grids](papers/04/04-Ahmed-Davis-v1.pdf)<br>[10.5281/zenodo.25794271](https://doi.org/10.5281/zenodo.25794271) | For a fair betting process on a grid, we showed that two averages can each be used to estimate the other within fixed factors. One measures the largest swing from zero, the other the combined size of individual changes. This answers a question recorded in 1989 for two-dimensional grids. |
| 05 · [The sharp degree bound for the mixed second derivative](papers/05/05-Ahmed-Derivatives-v1.pdf)<br>[10.5281/zenodo.25794273](https://doi.org/10.5281/zenodo.25794273) | On a wavy surface, how much can the eastward slope change as you move north? We found how quickly the best bound based on bending along each axis grows as finer waves are allowed. No fixed multiplier works at every scale. |
| 06 · [Largest roots of polynomials with matching moments](papers/06/06-Ahmed-Largest-roots-v1.pdf)<br>[10.5281/zenodo.25794275](https://doi.org/10.5281/zenodo.25794275) | Two lists of nonnegative numbers can have the same sum and the same sum of squares, yet very different largest values. We showed that the largest possible ratio grows roughly like the square root of the list length. Even matching both summaries leaves more room for hidden extremes in longer lists. |
| 07 · [Random spanning forests and skipped totals in integer optimisation](papers/07/07-Ahmed-Forests-v1.pdf)<br>[10.5281/zenodo.25794292](https://doi.org/10.5281/zenodo.25794292) | Changing the price per unit can make the cheapest choice jump straight from zero units to two. For a class of network costs, we showed how to use randomly chosen trees in the network to predict which totals get skipped together and how long the gaps can be. |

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
