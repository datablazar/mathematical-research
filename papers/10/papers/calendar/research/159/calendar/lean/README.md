# Nine visits and one strict false-alarm comparison

[The main theorem](NineVisits.lean) proves that two explicitly specified calendars have identical adjacent-gap multisets and identical squared spectral windows at every real frequency. For the larger of two floating-mean least-squares powers, **C has a strictly greater probability of exceeding 37/50 than D**.

The nine observations have independent Gaussian laws with any common real mean and any common positive variance. The two fixed frequencies are 1/4 and 1/3 cycles per time unit. The theorem uses a single data vector for both fits on each calendar.

| Calendar | Observation times |
|---|---|
| C | 0, 1, 3, 4, 5, 7, 9, 10, 12 |
| D | 0, 1, 3, 5, 6, 8, 9, 10, 12 |

## Replay

Use Lean 4.37.1 and the pinned mathlib dependency in `formal/lake-manifest.json`. When the dependency cache is already present, run this command from the distribution root.

```sh
sh research/159/calendar/lean/check.sh
```

On a fresh machine with the pinned Lean toolchain available through Lake, prepare the dependencies first. The following command uses network access to download the packages and their build cache.

```sh
(cd formal && lake exe cache get)
```

The [script](check.sh) works with just this supplement and the three files `formal/lean-toolchain`, `formal/lakefile.toml` and `formal/lake-manifest.json` plus the installed dependencies. It compiles the supplement with warnings treated as errors in a temporary directory, runs `leanchecker` on each of the nine supplementary modules, and checks that the replay and audit lists match. [Audit.lean](Audit.lean) rejects unsafe declarations and any dependency on axioms outside `propext`, `Classical.choice` and `Quot.sound`. The script prints the axiom sets for the main results. The kernel replay starts from each module's imports and relies on the installed Lean and mathlib environment.

## What the statements mean

All names below are in namespace `NineVisits`. The proof follows the fixed two-frequency experiment and the nine-visit construction in the paper. It uses a direct argument at the selected threshold.

| Source | Checked connection |
|---|---|
| [Window](NineVisits/Window.lean) | `increasing` and `gap_counts` check the ordered dates and four copies each of gaps one and two. The two gap sequences differ even after reversal. `same_signed` counts all 81 ordered differences. `same_distances` extracts 36 positive distances. `fourier_identity` expands the squared modulus and `same_window` proves equality of the normalised powers for every real frequency. |
| [Columns](NineVisits/Columns.lean) | `centering` identifies projection onto the complement of the constant vector with subtracting the sample mean. `fit` spans the two centred real trigonometric columns. `fit_quarter` and `fit_third` identify the planes with the centred integer cycles using exact sine and cosine identities. |
| [Gram](NineVisits/Gram.lean) | `column_inner` connects each inner product to integer sums. `gram_C` and `gram_D` compute the ten entries determining each symmetric matrix, with the factor nine made explicit. `ranks` proves all four planes have dimension two. |
| [Geometry](NineVisits/Geometry.lean) and [Separation](NineVisits/Separation.lean) | `power` divides the squared norm of mathlib's orthogonal projection by the total squared norm in the mean-zero space. `impossible_C` excludes two strict exceedances for every centred vector. `possible_D` supplies an explicit vector with positive denominator and both powers strictly above threshold. |
| [Gaussian](NineVisits/Gaussian.lean) | `positive_joint_D` uses the openness of the joint event and full Gaussian support. `same_marginal` extends a plane isometry to the whole space and applies rotational invariance. `strict_centered` applies inclusion and exclusion. |
| [Law](NineVisits/Law.lean) | `iid` is the product of nine ordinary Gaussian laws. `residual_law` proves the law after centring. `denominator_positive` discharges the denominator condition almost surely. `strict_iid` proves the comparison for the maximum of the actual projection powers. |
| [LeastSquares](NineVisits/LeastSquares.lean) | `best_constant` and `best_fit` prove both error minima are attained with unrestricted real coefficients. `leastSquares_eq` proves that one minus their ratio gives the projection power for positive denominator. `alarm_measurable` proves event measurability. `strict_leastSquares` gives the final comparison directly in terms of residual sums of squares. |

## How the separation works

Write \(a,b,c,d\) for the four centred integer-cycle columns in order. The raw cycles are \((1,0,-1,0)\), \((0,1,0,-1)\), \((2,-1,-1)\) and \((0,1,-1)\). On C put \(p=xa+yb\), \(q=zc+wd\). The five squares behind `bound_C` give

\[
\begin{aligned}
108\big[12(\|p\|^2+\|q\|^2)-50\langle p,q\rangle\big]
={}&(72w-72z+25x+50y)^2+4(72z-25x+25y)^2\\
&+962(x+y)^2+521x^2+374y^2.
\end{aligned}
\]

Take \(p,q\) to be the two projections of a centred observation vector \(u\). Expanding \(\|(37/25)u-(p+q)\|^2\ge 0\) then bounds the sum of the fitted energies by \((37/25)\|u\|^2\). Two powers strictly above \(37/50\) would violate that bound.

On D take \(p=2a-2b\), \(q=c-2d\) and \(u=p+q\). Multiplying the squared norms of \(p,q,u\) by nine gives \(320,324,956\) respectively, and \(9\langle p,q\rangle=156\). Testing \(3p/2\) and \(3q/2\) in the respective fits gives lower bounds \(708/956\) and \(711/956\) on the two powers. Both exceed \(37/50\). Continuity gives an open set of such observations. Each single-frequency event has the same probability on the two calendars, so the positive overlap on D makes its union probability strictly smaller.

## Controls and limits

Moving D's second visit from time 1 to time 2 preserves the adjacent-gap multiset and changes the number of positive distances of length three. `shift_control` checks that this perturbation fails the pairwise-distance requirement. `zero_variance_control` confirms that the denominator vanishes almost surely at zero variance. Lean gives division by zero a value, so the proof uses the pointwise least-squares identity only for a positive denominator and proves that exceptional inputs have probability zero in the stated model.

This is a retrospective verification of the fixed-threshold claim. The proposed calendars, Gram matrices and intended ordering were known before formalisation. The proof bypasses the principal-angle polynomials. Its scope excludes the full threshold interval, the general comparison and inverse theorems, the 31-visit example, numerical false-alarm values and the adaptive rule.
