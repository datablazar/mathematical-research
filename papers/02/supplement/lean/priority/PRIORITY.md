# Lean verification of the priority construction

[Priority.lean](Priority.lean) proves the scheduling and analytic part of the array version of the directions proposition. [checked.txt](checked.txt) contains the actual types and transitive axiom reports printed by a separate Lean process importing the compiled module. The final theorem is `lab_result`. The auxiliary statements separate the assumptions needed at each step.

## What is proved

For the paper take a real coordinate space with the maximum norm. The formal argument works in any complete real normed space satisfying the stated assumptions. A row is an array program. A target is a pair of a column number and a point to approximate. Its rank is `Nat.pair e j` for row `e` and target index `j`. This pairing is increasing in the target index as required. A different admissible pairing can give different finite traces.

| Checked statement | Meaning |
|---|---|
| `finite_injury`, `rank_bound` | Even with arbitrary evidence, every finite rank prefix eventually stops acting. Rank $p$ acts at most $2^p$ times. This counts actions without bounding the last stage. |
| `waiting_interval` | If rank $p$ starts unmarked and no rank at most $p$ acts in a time interval, both its row counter and its proposed scale are constant across that interval. Larger ranks may act. |
| `settled_prefix`, `survives` | Eventual evidence at each fixed positive tolerance implies permanent marks. For each target a particular action is identified and every later state retains its exact scale. Every finite target prefix settles. |
| `budget`, `converges`, `tail_hold` | A rank and its previous row count never recur together. The total charge is bounded by $1/4$, the stage points converge, and the distance from a permanent post-action point to the limit is at most $\epsilon_j b/4$. |
| `offers_of_reads`, `scaled_error` | Convergence in the selected column and accuracy of its finite test give eventual evidence. A permanent action has an actual observed index $i\ge j$ with normalised error at most $5\epsilon_j/4$. |
| `inner`, `on_dual` | One positive-radius ball about zero works for the intersection with the row's dual cone at every stage. Every column realises every direction in this same cone, along strictly increasing observed indices and with positive denominators tending to zero. |
| `from_below` | A continuous linear functional eventually bounded above by its limiting value on a column is nonnegative on every direction realised by that column. |
| `row_total`, `projection_total` | After $k$ actions in one row the sum of norms of its remaining displacements is at most $2^{-k}/8$. Once a true witness $h$ reaches level $m\ge1$, the remaining negative projected mass from rows $e\ge h$ is at most $2^{1-m}/4$. Both infinite tails are proved summable. |

The rank count follows by charging each erased mark to a smaller rank. Prior to any stage, the hits at $p$ are bounded by the sum of all hits below $p$ plus one if the mark is present. Induction bounds that sum by $2^p-1$.

## Interpretation and scope

- `Rule` supplies a column for each target, unit-bounded directions and evidence. The scheduler itself chooses the least eligible requesting rank, updates the position, erases larger marks and increments just the acting row's counter. A test index is recovered existentially from the evidence. It plays no role in later scheduling.
- For a valid row, `Reads` gives an output at each stage, column, index and precision, possibly absent. The same output function covers every column. Each returned value is accurate to $2^{-m}$. For each input a value is eventually always available. Evidence at the current stage point must agree with the finite strict test in the paper. Convergence of each column to the limit is a separate hypothesis. Convergence may have a different rate in every column, and none of these rates need be given.
- `Witnesses` assumes that true levels are nondecreasing and unbounded, with approximation error at most $2^{-\ell}$ on the unit ball at positive levels. For each false witness the level and approximate form eventually become fixed. `Dual P e y` tests nonnegativity on the true forms of indices at most $e$. That finite list is independent of the column and direction.
- `Geometry` assumes recurrent targets in each column, feasibility and nearest-point optimality. The local ball inclusion, the permanent actions, convergence of stage points and the normalised subsequences are deductions.
- `Example.simultaneous` gives an unconditional consistency check on the real line. All true forms are zero, targets recur in every column, and every column observes the stage sequence. Every real direction is realised. This example checks that the hypotheses can hold together.

The module uses exact reals and abstract output data. It leaves the computability arguments to the paper, including enumeration of programs and witnesses, rational linear programming, the d.c.e. and left-c.e. conclusions, separation and the computable-coefficient argument. It covers the original scale rule. The extra discount for the bounded-change variant and subsequent results are outside this check.

## Four local checks for the later proofs

[TailChecks.lean](TailChecks.lean) adds four independent implications. These statements do not construct a scheduler or verify computability.

| Statement | Hypotheses and conclusion |
| --- | --- |
| `leastRank` | Given a least action rank in a tail, the repeat rule, coding order and the response to a late bit, that rank acts once and its prefix is correct. The hypotheses model actions after idle stages are omitted. |
| `ratio` | Given the two error bounds in the proof of Theorem 3.4 and a normalised denominator at least one, the ratio error is at most the input error times one plus the coordinate bound. |
| `settled` | Theorem 8.2 uses a strict lower estimate and a bound on the refund after a first later action. Under these assumptions no such action exists. The construction of the budget and the success of the search remain analytic arguments in the paper. |
| `skipped` | Given monotonicity outside a gap and the comparison of its endpoints in Theorem 8.5, skipping the gap preserves monotonicity. This does not decide which blocks will be removed. |

## Replay

Use a native Lean 4.37.1 installation with `lean` and `leanchecker` on the path and an existing [Mathlib v4.37.1 checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) with its compiled dependencies. Inspect the three Lean files and the shell script before execution. From this directory run

```sh
sh replay-priority.sh /absolute/path/to/mathlib4
```

The script builds in a fresh local directory with warnings as errors, runs `leanchecker` on both modules, runs [Audit.lean](Audit.lean) in a separate process and compares its output with [checked.txt](checked.txt). It performs no downloads. The recorded check used Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All 21 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checks both modules against the installed imports.

The SHA-256 digest of the checked `Priority.lean` is `3368c53669954286764a885bc26bb61a678b44572e0bab0072db8c5a2249104d`.
