# Software supplement to Anisotropic Ornstein inequalities without a parity assumption

Sohail Ahmed · Software supplement 1.0 · Preprint v1

## What to inspect

The two conjectures discussed in the paper have different evidence.

### Two complex coordinates

The statement `Separate.counterexample` in `Submean.lean` gives a real function of two complex variables with Lipschitz bound 9/8 in the sum norm, absolute homogeneity under real dilation, the submean property in each variable and a negative value at (1,1). The definition `Separate.Submean` requires continuity and comparison with the circle average at every centre and every positive radius. This is the plane subharmonicity criterion used in Example 4.2. In four real coordinates the planes are (1,3) and (2,4). The function is the distance between the two complex entries minus one eighth of the Euclidean length of the pair.

`FourPoint.lean` proves the four-increment inequality including the diagonal and zero. `Submean.lean` integrates over rotations and checks the other properties. This second example is independent of the classification and of the first example in the paper. It disproves the geometric conjecture without deciding the operator comparison.

### The operator comparison

Read `Ornstein.real` and `Ornstein.complex` in `Ornstein.lean` first. They prove both directions of Theorem 1.1 for every positive finite dimension, arbitrary positive real weights, a common positive weighted degree and a nonnegative constant C. The test functions are smooth and compactly supported on all of Euclidean space. The integrals use Lebesgue measure. The complex case quantifies over complex-valued test functions. No box, wave or jet approximation hypothesis occurs in the two conclusions or their premises.

**Correspondence with the paper.** Take the union of the monomials occurring in any operator. Store each distinct multi-index as a list of coordinate directions in the fixed order used to compute that derivative. The multiplicities give its multi-index. The entries of `Ornstein.realArray` and `Reduction.Jets.complexArray` are actual iterated derivatives computed using real Fréchet derivatives in these directions. The maps b and A apply the target and comparison coefficient rows to this array. Rows may have zero coefficients, and the enumeration of monomials need not contain every derivative of the given degree. Distinctness is required of multi-indices, not of operator rows. Equality of linear functionals on this coordinate space gives equality of the coefficient lists. The formal statement uses the same indexing on both sides. No interchange of mixed derivatives is required when all rows use that indexing.

**Proof route.**

1. `Weights.lean` replaces the weights by positive integers preserving equalities of weighted degree. The proof uses a rational-linear functional on the span of the weights and clears denominators. New coincidences are harmless. This integer grid is distinct from the separating weights in `Orders.lean`.
2. `Jets.lean` defines the fields of derivatives and the compact support conditions. `Tiling.lean` partitions the cube by half-open boxes and proves the integral decomposition by affine change of variables. `Copies.lean` computes the derivatives of each rescaled test, proves the support and cancellation statements, and derives the uniform frozen-box approximation. The half-open and open cube measures agree.
3. `DerivativeWave.lean` bounds the error in each differentiated cutoff cosine by B/n for the integer weights. B may depend on the fixed cutoff and frequency vector. `Periodic.lean` bounds the averaging error by π M / |L| for either sign of the frequency. `Law.lean` splits off a coordinate, integrates the phases, chooses smooth cutoffs and bounds the omitted mass. `Actual.lean` supplies the approximation hypotheses of `Comparison.JetTests` for the actual derivative family, including zero amplitude and frequency.
4. `Envelope.lean` proves the gluing inequality for the Bellman infimum. `Means.lean` obtains the symmetric tests. `Orders.lean` orders distinct multi-indices, `Cosine.lean` proves convexity along one direction and `Tests.lean` performs the reduction. `Projection.lean`, `Waves.lean` and `Coordinates.lean` pass to the translating limit and enlarge the additive subspace.
5. `Factor.lean` extends the functional over the original field by Hahn–Banach. `Comparison.lean` combines the steps on the cube. `Whole.lean` proves the whole-space equivalence, integrability and support claims. `ComplexRows.lean` recombines the two real components and proves that the real and imaginary projections commute with the derivatives.
6. `Heat.lean` exercises the theorem with derivative lists [0,0] and [1] and weights (1,2). For every C ≥ 0 there exists a smooth compactly supported counterexample to control of the second spatial derivative by C times the norm of the heat operator. Using both the heat operator and the time derivative gives sharp constant one.

The proof uses the symmetric-average route. The other proof using second-order tests, the extension to all continuous integrands, the singular-measure argument and the general classification of second-order tests are outside this formal equivalence.

### Additional exact checks

* `Details.wls` tests degree six for weights (1,2). It computes the signed covariance, all four projected limits, the four selected cosine limits, the quadratic comparison and the periodic remainder bound, the cutoff product rule and the vector obstruction in Section 3. Removing the phase signs changes four entries. Tying all scores in one row leaves all four terms in the limit. The least squared radius of the three coefficient vectors is 4/3 although the pointwise constant is one.
* `planes.wls` checks both Laplacians of the first example away from zero. `Planes.lean` checks a quadratic inequality and the strict margin given the norm comparison. The extension through zero for this example is analytic.
* `check.py` compares all removal orders with an independent description of the quotient for all 32,768 coordinate projection families in dimension four. It checks both compressed spectra and a control plane where the inequality fails. The enumeration concerns coordinate projections only.

All inputs are generated by the code. No check addresses priority or independent peer review.

## Comparison with earlier results

OriginalExample.lean applies the real theorem to equation (3) of Kazaniecki, Stolyarov and Wojciechowski. FiveMonomials.lean verifies the whole-space non-inequality on page 2. Comparisons.wls checks all 24 orderings and four binary functionals for the two criteria in Kazaniecki and Wojciechowski, including positive controls. It also checks the smooth slice Laplacian off the diagonal.

EarlierImplication.lean proves the change of variables and envelope properties conditional on the scalar transform bound, the signed submean inequalities and the elementary assumptions on the family of terminal pairs. The underlying results of Bourgain and Davis and Piasecki are cited inputs. The explicit example in Submean.lean does not rely on them.

For equation (12) of the 2017 paper, the indices (2,1), (4,0) and (0,2) have degree four for weights (1,2). The target symbol lies outside the span of the comparisons. At frequency (1,1) the two comparison derivatives of the same cosine wave are opposite. The script differentiates the wave and integrates the covariance over one full period. Removing the signs makes the comparison sum fail the cancellation check. The Euclidean conclusion uses Theorem 1.1.

## An independent circle proof for Example 4.2

Here is the argument formalised in `FourPoint.lean` and `Submean.lean`. For complex z, w, h, put U = |z − w|, r = |h|, S = √(|z|² + |w|²) and L = √(S² + r²). Sum over k = h, −h, ih, −ih with multiplicity. By the quadratic mean inequality the sum of S(z + k, w) is at most 4L.

Let G = ∑ₖ |z − w + k| − 4U. We claim r² ≤ (U + r)G. This holds directly for U = 0. Otherwise let bₖ be the real inner product of k with (z − w)/U and put sₖ = |z − w + k|. Since sₖ ≥ U + bₖ, we have

> r² − bₖ² = (sₖ − U − bₖ)(sₖ + U + bₖ) ≤ 2(U + r)(sₖ − U − bₖ).

Sum using ∑ₖ bₖ = 0 and ∑ₖ bₖ² = 2r². Now U ≤ 2S and r ≤ L give (L − S)(U + r) ≤ 2r². Thus L − S ≤ 2G for r > 0, and equality holds at r = 0. For F(z,w) = U − S/8 this proves

> ∑ₖ F(z + k, w) − 4F(z,w) ≥ G − (L − S)/2 ≥ 0.

Averaging over rotations of h gives the circle inequality at every centre, including the diagonal. Symmetry gives the second variable.


## Reproduce the checks

Inspect the sources first. Use an empty directory for the extracted ZIP. Replays use local tools and do not download dependencies. Run `python3 -I -B replay.py` to check everything, or add `--only integrity`, `--only python`, `--only wolfram` or `--only lean`. The integrity check runs first and rejects changed, missing and additional files. Keep notes and generated files outside the extraction.

* **Python** uses only the standard library. The reference run used Python 3.13.
* **Mathematica** uses Wolfram Language 15.0.1 with a locally licensed kernel and `wolframscript` on the path. Exact printed forms can change between versions. Compare the mathematics before changing any reference output.
* **Lean** uses Lean 4.37.1, the bundled leanchecker, Git and a built mathlib checkout at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `MATHLIB` to that checkout. Set `LEAN_BIN` to the directory containing the corresponding lean and leanchecker binaries if needed. The replay expects the dependency checkouts and compiled libraries in the standard Lake layout described by mathlib-manifest.json. It checks Git revisions, compiles in a fresh directory with warnings fatal, replays each module and compares the printed definitions, statements and axiom lists with expected/lean.txt. Only propext, Classical.choice and Quot.sound are allowed.

The expected directory contains complete comparison outputs. A successful replay establishes agreement in the specified environment. It cannot establish the fit of every formalisation to the manuscript, originality or peer review.

## Attribution and licences

Sohail Ahmed, The Open University, United Kingdom. The source files (.py, .wls and .lean) are covered by [MIT](LICENSES/MIT.txt). The original documentation, metadata and reference outputs are covered by [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Licence texts and third-party material retain their own terms. The dependency manifest identifies external software. Python, Lean, mathlib and Wolfram software are not distributed here.
