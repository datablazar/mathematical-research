# Lean verification of the two-payment construction

[Payments.lean](Payments.lean) checks the mathematical construction in the subsection *Vanishing ratios without divergent factors* of the accompanying preprint. The main theorem is `lab_result`. [payment-checked.txt](payment-checked.txt) contains the checked types and transitive axiom reports.

## Statement

Take any table of stage outputs containing a dummy candidate. Lean constructs the entire run, including cancellations, and proves that it issues infinitely many positive rational terms $a_i$ with sum $A$. Its paid total converges to $B$. Both limits are positive, and $B\le 1/8$. At every stage both partial sums are rational and strictly below their respective limits. Lean proves

$$
\frac{A-A_s}{B-B_s}\longrightarrow 0
$$

over **all stages**, including stages that initialise trials or pay outstanding balances. The subsequence just before successive issues gives two strictly increasing approximations with the same limit property.

For every candidate $e$ representing a total natural-valued sequence $f(i)\to\infty$ and a lower approximation converging to $Z$, if $\sum_i f(i)a_i$ has finite sum $W$, Lean proves

$$
c_e B\ne W+Z.
$$

The quantifier covers every candidate **represented in the table**. The paper supplies the enumeration argument connecting that statement to computability.

## What the scheduler verifies

| Declarations in the `Payment` namespace | Result |
|---|---|
| `finite_dependence`, `finite_injury` | The state after $n$ transitions or pauses depends only on specified finite input prefixes. Every bounded set of ranks eventually stops acting, even with malformed candidates. |
| `budget`, `funds_bounded` | Initialisation counts persist through cancellation. Each pair of rank and previous initialisation count is charged once at most. The paid total plus outstanding balances never exceeds the cumulative charge, itself at most $1/8$. |
| `waiting_debt`, `protected_total` | While a trial waits with first payment $b$, the outstanding balances of larger ranks are at most $b/8$. For a permanent issue at stage $s$, the final total satisfies $B\le B_s+b+b/8$. This includes payments on cancellation at stage $s$ itself. |
| `issues_unbounded`, `rational_terms`, `rational_approximants`, `A_sum` | The dummy forces infinitely many issues. Terms are positive and rational, their series converges and all stage approximants are rational. |
| `window_clears`, `tail_comparison`, `vanishing`, `exists_issues` | For every fixed natural $m$, eventually $m(A-A_s)\le B-B_s$. The denominator stays positive. The ratio tends to zero and sampling before issues preserves that limit. |
| `known_limit`, `trial_bound`, `secure` | The observed weighted sums converge to the represented sum. A cutoff for small multipliers bounds the trial number. Under the candidate equality, a trial must issue and remain permanently held. |
| `permanent_factor`, `new_mass`, `excess`, `excludes` | A permanent holder meets the multiplier threshold. Its new term was excluded from the pre-issue test. Adding that term forces $W+Z>c_eB$, contradicting equality. |

### Why the tail comparison works

The proof tracks unpaid balances in a finite interval of issue indices. Fix $m$ and begin after ranks below $m$ have stopped. A term issued by row $e\ge m$ already receives at least $m$ times its size. For rows $e<m$, count any unpaid balance on the selected terms until it is paid.

Each such row either stabilises at a trial, eventually leaving only a possible old holding, or advances beyond every fixed index in the interval. There are only finitely many rows below $m$. With a sufficiently late starting stage, the unpaid balance in each fixed finite interval eventually clears. The comparison then passes to the infinite tail. This proof does not need an algorithm for predicting which terms will be held forever.

## Translation and remaining scope

- `Rule` supplies a natural fee, optional multiplier outputs and a real baseline at each stage. The positive integer $c_e$ is the fee plus one. A missing output adds zero to the observed sum and cannot trigger failure. The dummy has $c_e=1$, reports zero everywhere and has constant baseline ten.
- The trial rank is `Nat.pair e j`. It is at least $e$ and increases with $j$. Term indices start at zero in Lean. The paper starts them at one. All tests use pre-transition values.
- `Reports` requires accuracy and eventual availability at each index, divergence of the multiplier sequence, and baseline values bounded above by $Z$ and tending to $Z$. A monotone lower approximation satisfies the baseline conditions. No effective rate is assumed.
- `Example.compatible` shows that a dummy, a valid unbounded multiplier and a finite weighted sum can coexist in the same run. `Example.slow_factors` constructs a summable unbounded weighting using the limiting sum. The example makes no claim of effectiveness.
- The module proves finite dependence and rationality using a mathematical model over the reals. It does not formalise a machine model, enumeration of all computable candidates, integer rounding of general real multipliers, transfer between presentations of a series or the other separations in the chain theorem.

## Replay

Inspect [Payments.lean](Payments.lean), [PaymentAudit.lean](PaymentAudit.lean) and [replay-payments.sh](replay-payments.sh). Use Lean 4.37.1 with native `lean` and `leanchecker` executables on the path and a built [Mathlib v4.37.1 checkout](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) including its dependencies. From this directory run

```sh
sh replay-payments.sh /absolute/path/to/mathlib4
```

The script compiles in a fresh local directory with warnings as errors, invokes `leanchecker -v Payments`, imports the resulting module in a separate process and compares its audit output with [payment-checked.txt](payment-checked.txt). It performs no downloads. The payment and priority modules are standalone submissions and each declares a root theorem named `lab_result`. Audit them separately.

The recorded check used Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All 25 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 digest of the checked `Payments.lean` is `dbf3465139c11d0e217ed66b9f8d9aa40337dd672250c6a05d6bc639f6b36796`.
