# 03 · Strong Solovay reducibility

See the [finite test inventory](supplement/README.md) for the examples and controls. The [Lean replay](supplement/lean/payments/PAYMENTS.md) covers 25 audited declarations in Payments. It proves the two-payment construction for a supplied report table. The enumeration of computable candidates, the transfer argument and the higher derivative results remain outside this formalisation.

## Finite replay

From this directory run the following with Python 3.13 and the standard library. No downloads are required.

```sh
sh verify.sh
```

The driver runs 8 scripts with assertions enabled and compares their output with the supplied results after normalising line endings. Each PASS line identifies a matching reference file. Computation can detect specific errors. These runs do not establish originality or correctness of the full mathematical arguments.

## What the finite tests cover

| Script in supplement | Check |
| --- | --- |
| selections.py | Interval selection, repeated arguments, thinning, projection and cubic interpolation. The 18 incompatible controls fail without thinning. |
| payments.py | Cancellation, underpayment and reservation codes in the original trial argument. |
| reports.py | Delayed interval reports in Theorem 6.3 and premature-report controls. |
| common.py | Three kinds of requirements at one denominator with synthetic reports. |
| higher.py | Knot selection, shifts, endpoint derivatives and grouping. One-sided knot selection violates the diameter estimate in 5,047 of 21,870 cases. |
| regroup.py | Lemma A on rational grids. The 28 two-cluster examples through order eight approach the ordered Bell constants. The 417 signed blocks include 114 with a skipped zero. There are also 42 simultaneous equalities and 168 controls omitting one test. |
| orders.py | Regrouping, splitting denominators, interval estimates, description charges and jump bounds. |
| deficit.py | Restricted records and carries in Corollary 10.3, including 383 traces requiring the second neighbouring cell among 20,664 cases. Also checks the precision margin in Proposition 10.4. |

The finite controls do not establish asymptotic sharpness, prefix complexity or the convergence of the Kraft sum. The new grouping result is a written proof outside the Lean development.
