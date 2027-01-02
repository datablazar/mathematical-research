# Software supplement to Directional maximal inequalities away from the wave cone

Sohail Ahmed · Software supplement 1.1 · Preprint v1

This supplement accompanies the preprint dated 2 January 2027, with the four figures on the proof structure, returning differences, attainable singular directions and the construction for continuous dilations. The proofs stand independently of the calculations. The files contain selected formal arguments and finite checks. They do not certify the full theorems, their originality, or their fit to prior literature.

* [How to replay](#reproduce-the-checks)
* [Checked definitions, statements and axiom reports](expected/lean.txt)
* [Wolfram Language results](expected/wolfram.txt) and [Python results](expected/python.txt)
* [List of modules, statements and studies](spec.json)

## What to inspect

### A maximum of finite products

Start at `Products.maximum` in `Maximum.lean`. For every sequence of positive integer frequencies with each at least three times the preceding one, and any real phases, the integral of the largest of the first n nonempty partial products of 1 + cosine is at least 2π n/47. Lean uses ordinary integration on [0,2π]. Divide both sides by 2π for the probability measure used in the paper. `Products.peak_spec` identifies the maximum by its upper bounds. Including zero changes nothing for n positive and gives value zero for n = 0.

`Frequency.lean` proves the separation and moment identities for products and a quadratic majorant. `Maximum.lean` turns the moment bounds into an integral estimate using an equivalent pointwise square inequality. The estimate is one-dimensional. In the paper the other coordinates are fixed to give phases, then integrated out. See the paper's discussion of the quadratic estimate and the earlier vector-valued theorem of Bonami, Latała, Nayar and Tkocz.

### Transferring the estimate to vectors

For any positive power b and a nonnegative weight with Lipschitz bound L on unit vectors, put c = (w(v)/2)^b and D₀ = 1 + 4L / w(v), where v is a unit vector with w(v) positive. For a finite nonempty family of nonnegative G and vectors Z, `Transfer.maximum` in `Transfer.lean` gives a tested maximum integral at least c n/94 from a scalar maximum integral at least n/47 and an integrated maximum of the errors ‖Z − Gv‖ at most n/(94 D₀). It assumes the three maxima are integrable. The proof includes the zero vector and does not require the error to be small at every point. The field and its frequency estimates have to supply these inputs. The function w is extended to the whole space in Lean, with only its values on unit vectors affecting the test.

### A frequency line

* `Fejer.lean` proves the sum of squares representation, positivity, integral 2π for every positive order M, and the bound M/2 on the whole central arc of radius 1/M.
* `Line.lean` bounds the density of a sum using a distinguished scaled variable and a measure of mass at least α on [−r,r]. The distinguished density is continuous, bounded and nonnegative, with lower bound c on [−3,3]. The code integrates the central arc inside the full convolution and then integrates the lower estimate in the translation variable. `Arc.lean` isolates two elementary steps.
* `Scales.lean` proves `Concentration.anisotropic_log` for any nonzero integer vector on a nonempty finite index set, positive integer weights bounded by Λ, and M ≥ 4. It selects the dyadic scale at each point. The input `AtScales` requires a probability law for the remaining displacement at each scale with the stated mass, integrability of the convolution and domination by the function f being tested. Assuming also that f is interval integrable, the conclusion is an integral of f over [1/M,1/4] at least α c log(M/4) / 2^Λ. The right side is zero for M = 4. The proof does not assume a pointwise reciprocal bound on f.

A second proof, ending at `Concentration.line_obstruction` in `Obstruction.lean`, works directly with a product of independent displacements. It needs no auxiliary function f or presumed convolution envelope. It gives a positive constant C, independent of N, and for every N ≥ (8‖k‖∞)² a constrained cosine polynomial of degree at most N with integrated norm one and tested maximum of integral at least C log N.

1. In `Convolution.lean`, a measure with a continuous strictly positive density convolved with any probability law assigns every interval [a,b] in [−3,3] mass at least c(b−a) for some c > 0. Choose a bounded interval of positive probability for the second factor and minimise the first density on the resulting compact interval.
2. In `Series.lean`, the common law q₀ of the independent real variables has finite first absolute moment. The series with coefficients 2⁻ⁿ converges absolutely almost surely. The first term is independent of the whole tail. In `DyadicLaw.lean`, q₀ is itself a convolution γ ∗ η. Only γ needs a continuous, strictly positive density. In the paper use the normalised densities proportional to (1+x²)⁻ᵃ and |χ̌|². Their normalisability, the positive continuous factor and finite first moment are checked in the text.
3. In `Resample.lean` and `Profile.lean`, replace the coordinate with largest scale by an independent copy. The other coordinates land in the box of radius 1/d with probability α = P([−1/d,1/d])^(d−1), including α = 1 in dimension one. `LocalMass.lean` supplies the estimate in that coordinate, for either sign. This gives a maximum at least α c / (2^Λ t) for 1/M ≤ t ≤ 1/4.
4. `Haar.lean` uses a product of uniform probability measures on [−π,π] and bounded periodic observables. The phase k·x is uniform modulo 2π for any nonzero integer vector. `Torus.lean` integrates the bound. `VectorLine.lean` defines the actual dilated averages and angular tests, including zero, on the field v F_M(k·x). It gives the factor w(v)^b / (2π). For a law already given by a density, `weighted_log` accepts an almost-everywhere lower bound on [−3,3].
5. `Modes.lean` places that field in the real span of admissible cosines. Each generator has frequency r with every |rᵢ| ≤ N. Both A(r) and A(−r) annihilate its coefficient for r nonzero. Constants are unrestricted. The symbol acts by real-linear maps and the target may be a complex space considered over the reals. This subspace suffices for a lower bound. The order M = ⌊N / ‖k‖∞⌋ ensures log(M/4) ≥ (log N)/2 above the given cut.

The formal line example only uses positivity of the weight at the chosen unit vector. The upper bound, the analytic verification for the chosen smoothing kernel and extensions to other kernels are proved in the paper.

### Changes of scale and recovery

* `Running.lean` proves the integral bound for a running maximum of a nonnegative adapted integrable process over a finite horizon. It uses the conditional drifts and the squared differences of successive square roots. The companion `integral_bridge` estimate controls the squared difference between the two endpoint square roots independently of the number of steps. Both include zero values.
* `Powers.lean` verifies the two scalar tangent inequalities used for powers near one, including the convention for the zeroth power. It proves an angular inequality with coefficients q and 4 and the corresponding restrictions on improving these coefficients. This is a statement about a scalar inequality. It says nothing about the best power of the normalised symbol minimum.
* `Geometry.lean` treats angular estimates, recovery on a complex kernel and the row identity at opposite frequencies. `Moving.lean` proves the finite summation by parts with term (Dₖ − Dₖ₊₁)Lₖ₊₁ and the final remainder.

### The averaged centre in Section 3

* `Annuli.lean` proves the bound on the integral of the absolute kernel from the two shell estimates. For A ≥ 1, normalised shell radius R, volume at most V R^d and squared mass at most C A²/R for R ≤ A or C A^(2m+1)/R^(2m) above A, with 2m > d, `Annuli.kernel_bound` proves integrability and a squared integral bound of 64 V C A^(d+1). The unit box can be grouped with the first shell. Derivation of the two inputs from the Fourier symbol, the improvement for ordinary planar dilations and the example showing the general kernel cost are written proofs.
* `Centres.lean` gives the change of base point on an additive probability group, with displacements in a second measure space. The kernel may depend on the centre. `Centres.integrated` proves the integrated comparison for nonnegative costs from the mass, offset density and support comparison. The small-box case in the paper uses these hypotheses. The polynomial tail bound outside the box is a separate argument.
* `Defect.lean` sets B equal to the expected length of the field, even when the mean vector vanishes. `Defect.average` bounds the integrated radial and angular error by the loss of the qth moment, on a probability space with integrable field and finite qth moment. `Defect.pointwise` verifies the square-root estimate with coefficient 1 + 2L for angular Lipschitz constant L. These results allow q = 1 and zero lengths.

### Planar windows

* `Separation.lean` treats complex root moduli, the ratio comparison, a relative inverse estimate, logarithmic separation and rounding to integer bins. The mean-value bounds on thickened curves and the colouring are proved in the article.
* `Gram.lean` proves the synthesis and dual estimates in a complex inner product space. For n vectors of squared length m with off-diagonal inner products bounded in modulus by m/n, and a test vector of squared length m, the sum of the squared pairings is at most 2m². The application uses characters and the constant one in L² of the positive local measure.
* `CellEnergy.lean` sums the Gram estimate over colours and positions in a cell, including the small terms outside the coloured set. Its inputs include the required pairwise separation bounds for the inner products. Obtaining them from the symbol remains part of the paper.
* `Endpoint.lean` combines weak estimates at levels 2ᵏ and gives an integral bound of n + 3 on probability space when the tail probabilities are at most 2⁻ᵏ and 2ⁿ⁻²ᵏ for k ≥ 0. It also treats the inverse logarithm near a frozen direction and domination of any fixed positive power.

### A sign-sensitive test

* `FilterSteps.lean` verifies that the selected factors kill the necessary one-sided Taylor coefficients, given even matching and the specified odd zeros. It proves the backward estimate for paired sequences from the forcing and boundary bounds. The regularity and spatial estimates supplying those hypotheses come from the paper.
* `OverlapPower.lean` bounds the terminal integral of the first process on the event that it was ever below or equal to the second. The input consists of two submartingales, with the second nonnegative on the complementary event at the end. The price is the initial integral of the minimum plus the two total increases of integrals. This is an auxiliary comparison from an earlier approach. The present proof of the sign estimate uses an interval covering.
* `ChoosePeaks.lean` proves disjointness and the surviving integrated height after excluding competing peaks and excessive past terms. The paper uses the same comparison of heights. The product estimates for fixed phases in the sign construction, the phase averages for a nonlinear cone and the final spatial approximation errors are written arguments.

* `Mixing.lean` gives a convex combination with ratio in a prescribed interval while keeping the lower bounds on both components. Use it on the adjacent rectangles with the second component scaled by the same factor at both endpoints. The measurable choice is given explicitly in the paper.
* `Crossing.lean` sums the cost of disjoint stopping events over later levels. On ratio band n the multiplier is at most 2⁻ⁿ and the assumed band integral is at most C(n+1). The conclusion is 4C per starting level. Analytic estimates for the band integrals are separate.
* `AbelSum.lean` proves the weighted prefix inequality for a signed sequence whose first k terms sum to at most Ck and nonnegative nonincreasing weights. Apply this to differences of successive prefix norms, with the first norm taken from zero and the shift of one index absorbed in C.

### Linear and nonlinear wave cones

* `SupportingBall.lean` gives a quantitative lower bound for the decrease in the distance to the centre of a supporting ball along a unit vector with positive inner product. Existence of the two cone directions is proved in the paper.
* `FirstPassage.lean` takes a nonnegative martingale starting at one, rising by a factor at most 3/2 per step. For a fixed horizon n and T > 1 it assumes the expectation of the square root at time n is at most 1/(4√T). It proves the probability of reaching T by n is between 1/(2T) and 1/T. The independent phase model, its decay of the half moment and the passage to constrained Fourier polynomials are proved in the text.

### Divergence on single inputs

* `Baire.lean` treats a countable family of extended nonnegative functionals on a complete real normed space. Assume their strict superlevel sets at nonnegative integers are open, each functional is unbounded on the unit ball, and positive integer dilations increase it at most linearly. At every point p of a common dense set assume F(v) ≤ F(p+v) + C for all v, with a finite integer C that can depend on p and the functional. Then the set where all functionals are infinite is a dense countable intersection of open sets. The family in the paper is indexed by an open base and integer bounds on classes of kernels. The proof on paper supplies the hypotheses, including uniform unboundedness after taking the infimum over kernels.

### Compact averages

* `PositiveTests.lean` proves a conditional series expansion for nonnegative adapted increments, including the case of a terminal weight with no deterministic summable increment bounds. An additional result, `delayed_test`, uses a cap on the weight at any chosen starting level and geometric caps thereafter. It estimates the length, directional gap and squared transverse component by a delayed sum of gaps. Only the conditional decomposition is needed for the boundary argument in Appendix A. Construction of the path, measurability of the infima and identification of the conditional laws are external.
* `Branching.lean` proves the finite and infinite iteration with steps 1 and h ≥ 1 when each successor norm is bounded by the corresponding factor in the paper times its parent norm. The terminal remainder at depth n is bounded by the original uniform constant times the initial size times 4⁻ⁿ. The forcing series has weights 4⁻ᵏ. The local Fourier construction proving the successor inequalities remains a written proof.

* `DiniSum.lean` compares the finite weighted sum over indices 1, 2, 4, … with twice the ordinary sum from zero through the preceding index of the final power of two, for a nonincreasing sequence with nonnegative initial term. The application uses integrated oscillations with a fixed rescaling.
* `DiniGap.lean` sandwiches the triangle defect between the directional loss of one vector at a supporting direction of the sum and the total loss of both vectors at any common direction.
* `Diagonal.lean` proves that two continuous real functions on [−h,h] within h/4 of 1 and 1+u respectively agree somewhere at a value at least 3/4 when 0 < h ≤ 1. Apply it after dividing by the common amplitude in the construction for all lengths. The kernel geometry, Fourier truncation and uniform error estimates are outside the formalisation.

The full multiplier estimates, the classification and realisation of polar directions, and the maximal theorems are outside this formalisation. Some letters and exponents have local names in Lean. Inspect the actual statements in `expected/lean.txt` before drawing conclusions from the names.

## Reproducible experiments

The scripts generate their own inputs. All comparisons use exact arithmetic except the single labelled high-precision stress test. The deliberately incorrect alternatives are controls for individual steps.

| Files | What is tested |
| --- | --- |
| `arc.wls` and `Kernels.wls` | The two frequency signs, the central arc, Fejér coefficients through order 32, Fourier derivatives for a = 2 through 10 and finite dyadic products at a = 8. The projection example separates a cone direction from a direction on a line. |
| `Products.wls` | The majorant, five factors at ratios 3, 4 and 5 for selected phases and the final quadratic comparison. Ratio 2 breaks this recurrence. |
| `Stress.wls` and `tubes.py` | Coincident and complex roots, returning differences, nearly equal coefficients, translated tails and two weak bounds. The Python example gives 960 returns among 1,000 selected pairs with equal cell residues. All 960 lie in the forbidden bins. A separate perturbation uses 180-digit arithmetic. |
| `Critical.wls` and `Powers.wls` | The two path inequalities, finite differences, a model half-line jet, the lift, angular examples, power gaps, the averaged cutoff and the delayed mass sum. |
| `Local.wls` and `local.py` | Frequency signs with mixed row degrees, matrix and quadrature versions of the moment identities, the two Fourier tail exponents and the common envelope and the cost of the longer successor. The finite moment models test scaling and cancellation only. |
| `Annuli.wls` | Shell exponents, absorption, repeated and close complex poles, both Fourier signs of a half-line exponential, weighted homogeneity and the pairing limit for the parabolic example. |
| `centres.py` | 72 changes of centre and 28,542 comparisons on finite grids. If the kernel is chosen at the moving base point, the cost increases by the grid size on seven examples. Also 4,464 comparisons on either side of the dyadic split. |
| `check.py` | 624 nonzero frequencies and 944 central-arc endpoints. Six product factors at each of three spacings give 2,184 nonzero frequencies and 13,104 scale comparisons. |
| `Quotient.wls` | One-sided Taylor cancellations for 144 choices. Deleting the final odd root breaks all 144 tests. The geometric cost in the crossing argument sums to four. |
| `Spatial.wls` | The affine constrained field, the placement of the squares, the diagonal crossing after an error, a Fejér moment and scalar bounds used by the two peak constructions. |
| `two_blocks.py` | Twelve exact constructions with two leading indices and four choices of powers and dilations. All 19,088 nonzero mode instances meet the constraint after correction. Without it 16,640 fail. Also 26,384 threshold tests for monotone jumps, including the isolated top value. |
| `critical.py` | 192 pairs of orders, 3,264 deleted-factor controls and six finite lifts of the earlier product construction with 15,372 nonzero frequencies. The uncorrected fields violate 14,360 of the equations. The corrected fields satisfy all of them. Also 60 scale budgets, 252 power checks, 168 trees and the sign in summation by parts. |

## Reproduce the checks

Inspect the sources first. Extract the ZIP to an empty directory. The checks run offline with local tools. Keep notes, virtual environments and generated files outside the extraction. The integrity check rejects added, missing and changed files.

Run `python3 -I -B replay.py` to perform all checks. Each of the following partial replays starts with the same integrity check.

```sh
python3 -I -B replay.py --only integrity
python3 -I -B replay.py --only python
python3 -I -B replay.py --only wolfram
python3 -I -B replay.py --only lean
```

* **Python** needs only the standard library. Reference output was generated using Python 3.15.
* **Wolfram Language** uses a licensed local installation of version 15.0.1. The Python runner uses `wolframscript -file` in separate processes. In a local Mathematica kernel one can instead evaluate `Get["/absolute/path/to/RunWolfram.wl"]` after the integrity check, replacing the path with the extracted file. It runs the ten scripts in separate symbol contexts, compares their printed output with `expected/wolfram.txt` and returns `True` on success. Printed representations may change between versions.
* **Lean** uses Lean 4.37.1, the bundled leanchecker, Git and a built mathlib checkout at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `MATHLIB` to that checkout. If necessary set `LEAN_BIN` to the directory containing lean and leanchecker. The runner expects the dependency checkouts and compiled libraries in the standard Lake layout described by `mathlib-manifest.json`. It checks Git revisions, builds in a new temporary directory with warnings fatal, replays the modules and compares the printed definitions, statements and axiom lists with `expected/lean.txt`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The 43 modules have 150 inspected statements and 49 printed definitions.

## Attribution and licences

GPT-6.3 Astra, Claude Opus 5.6 and Codex (GPT-6) were used in the mathematical development, review and drafting. Codex prepared this edition of the checks. AI review is distinct from independent peer review.

Sohail Ahmed, The Open University, United Kingdom. The code (.py, .wl, .wls and .lean) is covered by [MIT](LICENSES/MIT.txt). The original documentation, metadata and reference outputs are covered by [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Licence texts and third-party material retain their own terms. The dependency manifest identifies external software. Python, Lean, mathlib and Wolfram software are not distributed here.
