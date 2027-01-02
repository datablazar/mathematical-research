# Mathematical preprints

**Sohail Ahmed** · The Open University, United Kingdom · [ORCID](https://orcid.org/0009-0001-1404-9484)

GPT-6.3 Astra was used for development, computation, proof-writing and drafting. Claude Opus 5.6 provided successive reviews.

## Why these papers matter

| Explore | The question behind the results |
| --- | --- |
| [Analysis and probability](#new-mathematics--analysis-and-probability) | **Which estimates survive a change of scale?** A bound for random fluctuations survives arbitrarily fine grids. A classical estimate for derivatives deteriorates at a precisely determined rate. |
| [Computability](#new-mathematics--computability) | **Can an algorithm reach a theoretical limit?** A unique rate of approximation can exist even when every computable attempt to realise it fails. Requiring a smooth conversion between approximations imposes another limit. |
| [Polynomials and optimisation](#new-mathematics--polynomials-and-optimisation) | **How much can we infer from a short list of numbers?** One result limits how accurately we can estimate a polynomial’s largest root. Another shows how many experiments are needed to infer relative costs from exact success probabilities. |
| [Inference from incomplete data](#blue-skies--inference-from-incomplete-data) | **Which conclusions survive incomplete observations?** The papers put limits on how much a correlation can change and show why even detailed summaries of observing times can miss a difference in false-alarm risk. |

Select a title to read the PDF. Use *Paper DOI* to cite the mathematics and *Software DOI* for the accompanying code and verification files.

[Theorem guide](#theorem-guide) · [Reproduce the results](#reproduce-the-results) · [Identifiers and checksums](papers.json)

<a name="evidence-by-paper"></a>

## New Mathematics · Analysis and probability

### NM-013 · [Directional maximal inequalities away from the wave cone](papers/NM-013/13-Ahmed-Wave-v1.pdf)

**Filtering averages by sign can slow the growth of a bound without stopping it.** For the constraint $(X^4,Y^2)$, the weight depends on the product of two direction components. Using the positive part of this product instead of its absolute value reduces growth from log *N* / log log *N* to log log *N*. The paper identifies when further weighting gives a uniform bound.

[Paper DOI](https://doi.org/10.5281/zenodo.25895346) · [Software DOI](https://doi.org/10.5281/zenodo.25895348) · [Theorems](#nm-013-results)

### NM-009 · [Anisotropic Ornstein inequalities without a parity assumption](papers/NM-009/09-Ahmed-Qualitative-v1.pdf)

**A finite calculation decides whether an inequality holds for every test function.** For scalar constant-coefficient differential operators of the same weighted order, the L¹ estimate holds exactly when the target is a linear combination of the others. This proves Conjecture 1 of Kazaniecki, Stolyarov and Wojciechowski while disproving their proposed route through Conjecture 15.

[Paper DOI](https://doi.org/10.5281/zenodo.25866252) · [Software DOI](https://doi.org/10.5281/zenodo.25866254) · [Theorems](#nm-009-results)

### NM-005 · [The sharp degree bound for the mixed second derivative](papers/05/05-Ahmed-Derivatives-v2.pdf)

**When a uniform bound fails, how much is lost at a given resolution?** In a classical case of the problem in NM-009, the pure horizontal and vertical second derivatives cannot uniformly control the mixed derivative in L¹. At degree *N*, the best constant grows like log *N* / log log *N*, closing the gap between the previous bounds.

[Paper DOI](https://doi.org/10.5281/zenodo.25860178) · [Software DOI](https://doi.org/10.5281/zenodo.25860180) · [Theorems](#nm-005-results)

### NM-011 · [Sharp regularity in monomial division](papers/NM-011/11-Ahmed-Division-v1.pdf)

**Can the smoothest solution of a polynomial equation always be described by polynomial equalities and inequalities?** In a three-variable example, the best possible Hölder exponent is 2 − √3. General solutions attain it. Solutions with such a description, called semialgebraic solutions, attain every smaller positive exponent but miss the optimum.

[Paper DOI](https://doi.org/10.5281/zenodo.25866248) · [Software DOI](https://doi.org/10.5281/zenodo.25866250) · [Theorems](#nm-011-results)

### NM-004 · [Davis inequalities and sharp moment growth on commuting grids](papers/04/04-Ahmed-Davis-v2.pdf)

**How much do accumulated fluctuations tell us about the largest excursion of a random process?** For martingales on commuting grids, the expected maximum and the expected square root of the sum of squared changes bound each other. The constants depend only on dimension, answering a question Imkeller recorded in 1989.

[Paper DOI](https://doi.org/10.5281/zenodo.25860175) · [Software DOI](https://doi.org/10.5281/zenodo.25860177) · [Theorems](#nm-004-results)

## New Mathematics · Computability

### NM-001 · [The range of Solovay derivatives at random reals](papers/01/01-Ahmed-Solovay-v2.pdf)

**The choice of random benchmark makes no difference to the set of possible rates.** A Solovay derivative compares how fast two approximations converge. The paper finds a single Δ⁰₃ real that cannot occur as a derivative for any eligible benchmark, answering a question of Hoyrup, Nava Saucedo and Stull.

[Paper DOI](https://doi.org/10.5281/zenodo.25860166) · [Software DOI](https://doi.org/10.5281/zenodo.25860168) · [Theorems](#nm-001-results)

### NM-002 · [Semicomputable directions and unattained Solovay derivatives](papers/02/02-Ahmed-Directions-v2.pdf)

**A uniquely determined rate can elude every algorithm.** The upper and lower Solovay derivatives can agree even though no computable pair of approximations achieves their common value. The paper also classifies the sets of computable directions in which a point’s projection can be approximated from below by an algorithm.

[Paper DOI](https://doi.org/10.5281/zenodo.25860169) · [Software DOI](https://doi.org/10.5281/zenodo.25860171) · [Theorems](#nm-002-results)

### NM-003 · [Strong Solovay reducibility and continuity of the derivative](papers/03/03-Ahmed-Continuity-v2.pdf)

**Even a very small slope does not guarantee a smooth conversion between approximations.** The paper constructs two numbers for which a differentiable conversion exists with slope as small as desired, yet no conversion has a continuous derivative. This obstruction persists even without a computability requirement, answering a question of Kumabe, Miyabe and Suzuki.

[Paper DOI](https://doi.org/10.5281/zenodo.25860172) · [Software DOI](https://doi.org/10.5281/zenodo.25860174) · [Theorems](#nm-003-results)

## New Mathematics · Polynomials and optimisation

### NM-006 · [Largest roots of polynomials with matching moments](papers/06/06-Ahmed-Largest-roots-v2.pdf)

**Two polynomials can agree on their first few coefficients and have very different largest roots.** For monic polynomials of degree *n* with nonnegative real roots, matching the first two coefficients after the leading term allows a worst-case ratio of roughly √*n* / 2. The paper gives sharp asymptotics for any fixed number of matches from two upwards, without assuming Erdős’s girth conjecture.

[Paper DOI](https://doi.org/10.5281/zenodo.25860181) · [Software DOI](https://doi.org/10.5281/zenodo.25860185) · [Theorems](#nm-006-results)

### NM-007 · [Random spanning forests and skipped totals in integer optimisation](papers/07/07-Ahmed-Forests-v2.pdf)

**Some targets are impossible to reach by adjusting a price.** In a network with integer decisions, the optimum can jump over whole runs of totals. For a quadratic cost model, a random spanning forest gives the probability law of the entire pattern of gaps, including which totals get skipped together.

[Paper DOI](https://doi.org/10.5281/zenodo.25860186) · [Software DOI](https://doi.org/10.5281/zenodo.25860190) · [Theorems](#nm-007-results)

## Blue Skies · Inference from incomplete data

### BS-001 · [Sharp algebraic degrees for Pearson correlation with interval data](papers/08/08-Ahmed-Correlation-v1.pdf)

**How hard is it to find the extremes of a correlation when some observations are known only within ranges?** For rational inputs, both extremes satisfy polynomial equations over the rationals of degree at most six, regardless of the number of uncertain pairs. With shared bounds, the sharp degree drops to four and the arithmetic cost grows only linearly.

[Paper DOI](https://doi.org/10.5281/zenodo.25860286) · [Software DOI](https://doi.org/10.5281/zenodo.25860290) · [Theorems](#bs-001-results)

### BS-002 · [Sharp marginal coverage of interval tables under column deletion](papers/09/09-Ahmed-Intervals-v1.pdf)

**A table can pass every test that leaves out one column and still have no perfect fit.** The paper finds the best coverage probability one randomised fit can guarantee for each cell. In one example, arbitrarily small changes to initially equal interval widths within rows cut that probability from 5/6 to 16/21.

[Paper DOI](https://doi.org/10.5281/zenodo.25860292) · [Software DOI](https://doi.org/10.5281/zenodo.25860294) · [Theorems](#bs-002-results)

### BS-003 · [Recovering principal angles from the larger of two squared projections](papers/10/10-Ahmed-Angles-v1.pdf)

**Two observing schedules can look identical by standard tests yet differ in how often noise looks like a signal.** With the dimension and common rank fixed, the distribution of the larger of two squared projections reveals all the angles between the subspaces. This explains how two nine-date schedules with the same gaps in a different order and identical squared spectral windows can give different false-alarm probabilities for two fixed frequencies.

[Paper DOI](https://doi.org/10.5281/zenodo.25860296) · [Software DOI](https://doi.org/10.5281/zenodo.25860298) · [Theorems](#bs-003-results)

## Theorem guide

The numbers below refer to the linked editions. Each verification guide explains what the accompanying checks cover.

### NM-013 results

**Directional maximal inequalities away from the wave cone** · [Four growth rates](new-mathematics/NM-013-Wave/) · [Verification guide](papers/NM-013/EVIDENCE.md)

**Theorem 1.1.** Weighting by a power of the normalised symbol minimum gives a strong L¹ bound without a rank assumption. Powers above *d* + 1 suffice in dimension *d* ≥ 2. For equal dilation weights in the plane, powers above two suffice. The optimal general threshold remains open.

**Theorem 1.2.** On the two-torus the paper determines which directions can occur in the singular part of a constrained measure. Whether exceptional lines contain integer frequencies matters. A nonzero purely singular measure with constant direction exists exactly when that direction lies in the kernel along a whole integer line.

**Theorem 1.3 and Corollary 10.4.** For rows of two even powers with matching weighted degrees, put $t=\max(v_1v_2,0)$. With $a$ bounded, nonnegative and nondecreasing, the test $t\,a(t)$ is uniformly bounded precisely when $\int_0^{1/2} a(t)\,dt/t$ converges. When the integral diverges, a residual set of constrained L¹ fields has a maximum with infinite integral on every nonempty open set.

**Theorems 1.4–1.5.** A summable oscillation condition extends the results to other averages, including dyadic balls and boxes. Over all lengths, separate sums measure the costs of angular and kernel regularity. One kernel for each prescribed modulus attains their combined bound for the quadratic row.

<a name="nm-009--anisotropic-ornstein-inequalities-without-a-parity-assumption"></a>

### NM-009 results

**Anisotropic Ornstein inequalities without a parity assumption** · [Verification guide](papers/NM-009/EVIDENCE.md)

**Theorem 1.1.** For scalar operators of the same positive weighted degree, an L¹ comparison with constant *C* holds exactly when the target is a linear combination of the comparisons with each coefficient bounded in modulus by *C*. The result holds over both the real and complex fields.

**Example 4.2.** A Lipschitz, absolutely homogeneous function can be subharmonic in each complex coordinate and negative on the diagonal. This rules out the proposed positivity argument in Conjecture 15.

<a name="05-quantitative-ornstein-non-inequalities"></a>

### NM-005 results

**Quantitative Ornstein non-inequalities** · [Verification guide](papers/05/EVIDENCE.md)

**Theorem 1.1 — the sharp degree bound.** [Ornstein’s non-inequality](https://doi.org/10.1007/BF00253928) rules out a uniform L¹ bound for the mixed second derivative in terms of the pure second derivatives. For trigonometric polynomials of degree at most *N*, [Kazaniecki and Wojciechowski](https://doi.org/10.4171/RMI/1441) obtained a lower bound of order √(log *N*) and noted an upper bound of order log *N*. Theorem 1.1 gives matching bounds of order **log *N* / log log *N***. Thus one is the supremum of the possible logarithmic lower-bound exponents, but the exponent one itself fails.

**Theorem 1.1 and Corollary 3.4 — two extensions.** For 1 < *p* ≤ 2, the optimal Lᵖ constant has the order of the smaller of log *N* / log log *N* and 1/(*p* − 1). In higher dimensions the same L¹ growth holds for pure derivatives of a common even order compared with a mixed derivative of that order having at least one odd exponent.

<a name="nm-011--sharp-regularity-in-monomial-division"></a>

### NM-011 results

**Sharp regularity in monomial division** · [Verification guide](papers/NM-011/EVIDENCE.md)

**Theorems 1.1 and 2.2.** For xyz = y²zA + x²B + xz²C near the origin, the largest common Hölder exponent is 2 − √3. For a general monomial list, semialgebraic coefficients attain a finite positive Hölder threshold exactly when it is rational.

**Theorem 5.1.** In dimension *d* ≥ 2 the sharp upper bound on the algebraic degree of the threshold is *d* − 1.

<a name="04-davis-inequalities-for-multiparameter-martingales"></a>

### NM-004 results

**Davis inequalities for multiparameter martingales** · [Verification guide](papers/04/EVIDENCE.md)

**Theorem 1.1 — the discrete Davis inequality.** In [*On inequalities for two-parameter martingales*](https://doi.org/10.1007/BF01442879) (1989, pp. 329–330), Imkeller recorded the question of comparing the full maximum *M* with the rectangular square function *S*. The theorem proves that each expectation bounds the other up to a constant depending only on the dimension. It covers Hilbert-valued martingales on finite grids of commuting filtrations. The constants are independent of grid lengths, transition probabilities and the Hilbert space.

**Theorem 1.2 — sharp moment growth.** In dimension *d*, the Lᵖ norm of *S* is at most a dimension-dependent constant times *p*<sup>d/2</sup> times the Lᵖ norm of *M* for every *p* ≥ 1. The exponent is optimal even on product grids of fair coin tosses. The theorem also controls positive powers of the ratio *S/M*, with the permitted range depending on how many filtrations lack regularity.

<a name="01-solovay-derivatives-and-algorithmic-randomness"></a>

### NM-001 results

**Solovay derivatives and algorithmic randomness** · [Verification guide](papers/01/EVIDENCE.md)

**Theorem 1.1 — a number outside every range.** Question 2 of Hoyrup, Nava Saucedo and Stull’s [*Semicomputable geometry*](https://doi.org/10.4230/LIPIcs.ICALP.2018.129) asks whether every Δ⁰₃ real occurs as a Solovay derivative. The theorem constructs a single Δ⁰₃ real in [1/4, 3/4] that no choice of numerator or denominator in the stated classes can realise. The numerator may be a difference of two left-computably enumerable (left-c.e.) reals. The denominator may be any Martin-Löf random left-c.e. real.

**Corollary 2.3 — algebraic structure.** All these denominators give the same real closed field. In particular, the field contains the positive square root of each of its positive elements and a root of every odd-degree polynomial over it. Every omitted real is transcendental over this field.

**Theorem 5.1 — a sharp fluctuation criterion.** Suppose a rational approximation computed with access to the halting problem makes at most *b(k)* fluctuations of size 2<sup>−k</sup> at each scale. For nondecreasing bounds computable with the same access, every such limit belongs to the field exactly when the series ∑ 2<sup>−k</sup>*b(k)* converges. Divergence allows exceptions.

<a name="02-semicomputable-directions-and-unattained-derivatives"></a>

### NM-002 results

**Semicomputable directions and unattained derivatives** · [Verification guide](papers/02/EVIDENCE.md)

**Theorem 1.1 — semicomputability ranges.** Problem 1 of Hoyrup and Stull’s [*Semicomputable points in Euclidean spaces*](https://doi.org/10.4230/LIPIcs.MFCS.2019.48) asks which sets of computable directions can arise from a single point. A direction qualifies when the scalar product with that direction can be approximated from below. The theorem gives two necessary and sufficient conditions. The directions must form a convex cone over the computable reals, and the set of program indices describing them must belong to the arithmetical class Σ⁰₃.

**Theorem 3.1 — equality without attainment.** For finite lower and upper derivatives ℓ ≤ *u*, the theorem characterises the possible pairs by the complexity of two sets of rationals, those below ℓ and those above *u*. Both sets must be Σ⁰₃, and this suffices. Taking equal endpoints yields the counterexample to Question 1 of *Semicomputable geometry*. The bounds coincide even though every computable pair of approximations has an error ratio that fails to converge to that value.

<a name="03-strong-solovay-reducibility-and-continuous-differentiability"></a>

### NM-003 results

**Strong Solovay reducibility and continuous differentiability** · [Verification guide](papers/03/EVIDENCE.md)

**Theorems 3.1 and 4.1 — separating differentiability from continuous differentiability.** Kumabe, Miyabe and Suzuki asked whether the function witnessing strong Solovay reducibility can always have a continuous derivative. See Remark 5.4 in the preprint numbering of [*Real closed fields via strong Solovay reducibility*](https://doi.org/10.1177/22113568251406825). Theorem 3.1 separates four comparison conditions at a single denominator. Theorem 4.1 identifies the second with strong Solovay reducibility and the third with existence of a continuously differentiable witness for positive left-c.e. reals. The separation holds even if the witness need not be computable.

**Theorem 2.1 — a test for a continuously differentiable witness.** The criterion compares pairs of samples from computable rational approximations to the two numbers. After allowing for the prescribed approximation errors, the slopes between all sufficiently late pairs must tend uniformly to zero. The theorem proves that such approximations suffice to construct a witness.

<a name="06-largest-roots-and-matching-moments"></a>

### NM-006 results

**Largest roots and matching moments** · [Verification guide](papers/06/EVIDENCE.md)

**Theorem 1.1 — sharp asymptotics for the largest-root ratio.** Problem 1.1 of Anari, Oveis Gharan, Saberi and Srivastava’s [*Approximating the largest root and applications to interlacing families*](https://doi.org/10.1137/1.9781611975031.66) concerns how much the leading coefficients reveal about the largest root. For two monic degree-*n* polynomials with nonnegative real roots, matching the first *k* coefficients after the leading term is equivalent by Newton’s identities to matching the first *k* power sums of the roots.

For fixed *k* ≥ 2, the earlier work obtained the order *n*<sup>1/k</sup> for its lower bound assuming Erdős’s girth conjecture. Theorem 1.1 uses Chebyshev polynomials to establish the following unconditional expansion for the maximum ratio as *n* grows.

> *R*<sub>max</sub> = 4<sup>1/k − 1</sup> *n*<sup>1/k</sup> + 1/2 + O<sub>k</sub>(*n*<sup>−1/k</sup>).

**Theorem 1.2 — classification of local maxima.** Up to permutation, the normalised problem has exactly C(*n* − 2, *k* − 1) local maxima. Here C denotes the binomial coefficient. All maxima are strict. Each corresponds to an ordered decomposition of *n* − 1 into *k* positive integers.

<a name="07-random-spanning-forests-and-integer-optimisation"></a>

### NM-007 results

**Random spanning forests and integer optimisation** · [Verification guide](papers/07/EVIDENCE.md)

**Theorem 2.1 — the joint law of skipped totals.** For a quadratic cost matrix given by a graph Laplacian plus a constant positive diagonal shift, the paper studies which integer totals minimise cost at some linear price. Under the uniform sampling model of the theorem, a random rooted spanning forest generates the pattern over a full period. Order the trees uniformly, replace each tree of size *s* by one attainable total and *s* − 1 skipped totals, then rotate the sequence uniformly. The ordered weights agree with those in Gabrielov’s [*Abelian avalanches and Tutte polynomials*](https://doi.org/10.1016/0378-4371(93)90267-8).

**Theorem 4.3 — optimal experimental design.** In dimension *k* ≥ 2, exactly *k*(*k* + 1)/2 − 1 success probabilities are needed in the worst case to identify the cost matrix up to scale. The experiments can be fixed in advance using only weights one and two. Even an adaptive strategy cannot lower the worst-case count.

**Theorem 5.1 — recovery from binary observations.** When the probabilities must themselves be estimated from *n* trials, the worst-case error for the normalised inverse matrix has order *n*<sup>−1/4</sup>. Away from degeneracy the rate improves to *n*<sup>−1/2</sup>.

<a name="08-pearson-correlation-with-interval-data"></a>

### BS-001 results

**Pearson correlation with interval data** · [Verification guide](papers/08/EVIDENCE.md)

**Theorems 1.1 and 1.2.** Start from two nonconstant observed columns and add pairs in bounded closed rectangles. For either endpoint the field generated by its square suffices to construct an attaining completion. The square has degree at most three, falling to two for a common rectangle.

The common-rectangle algorithm uses a linear number of rational arithmetic operations and comparisons. Appendix A exhibits a limitation of assigning a common value to repeated boxes in the approach of Day and colleagues. It leaves open the cost of alternative methods.

<a name="09-interval-tables-under-column-deletion"></a>

### BS-002 results

**Interval tables under column deletion** · [Verification guide](papers/09/EVIDENCE.md)

**Theorem 1.2.** A single random choice of row and column parameters has to cover every observed cell with high marginal probability. With d ≥ 3 columns the sharp lower bound is 1 − 2(d−1)/[d(3d−4)]. Each finite table exceeds it.

**Theorem 3.2 and Proposition 3.5.** Equal lengths within each row give an attainable bound of 1 − 2/(3d). In a six-row example the optimum falls from 5/6 to 16/21 for arbitrarily small positive perturbations. The catalogue illustration uses derived constraints and makes no claim of an astronomical discovery.

<a name="10-principal-angles-and-observing-calendars"></a>

### BS-003 results

**Principal angles and observing calendars** · [Verification guide](papers/10/EVIDENCE.md)

**Theorems 3.1 and 3.2.** For a uniform random direction and two subspaces of known common rank in fixed dimension, the law of the larger squared projection identifies every principal angle with multiplicity. For planes, the first and third moments suffice even when the first two moments fail.

**Theorem 2.1 and the calendar application.** The comparison uses two fixed floating-mean frequencies under independent Gaussian errors of equal variance. It does not calibrate an adaptive frequency search.

## Reproduce the results

Run the finite checks with Python 3.13 and a POSIX shell. The first command checks the full collection. The second selects two papers by permanent ID.

```sh
sh verify.sh
sh verify.sh NM-009 BS-002
```

The runner verifies the repository manifest and compares results with saved outputs. The GitHub workflow runs the finite checks. For formal proofs and Mathematica calculations, follow the individual verification guides above.

### Check the formal results

For NM-002 and NM-003, use Lean 4.37.1 with leanchecker on PATH and a built Mathlib checkout at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From a writable working copy run

```sh
sh verify.sh lean /absolute/path/to/mathlib4
```

The scripts compile the modules, replay them with leanchecker and compare axiom dependencies against saved transcripts. The scope of formal verification varies by paper. No complete manuscript has been formalised.

## Citation and use

Each software archive includes a CITATION.cff file. The PDFs and original documentation use CC BY 4.0. Code uses MIT. See the [licence guide](LICENSE.md) and the [original seven-paper software collection](https://doi.org/10.5281/zenodo.25794543).
