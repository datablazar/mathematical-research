# Study 159 · Equal lengths in interval tables

The [supplement](EqualLengths.lean) proves the sharp minimum in the
equal-length problem. It also proves the all-point
case and the exact finite linear test in the
manuscript section on equal measurement
tolerances. It imports `BlueSkies.CoverageScalesMeasure` and leaves the
original Lean project unchanged.

Let \(d\ge3\) be the number of columns. Each row may have at most \(w\)
observed cells, where \(2\le w\le d\). Put \(a=w-1\) if \(w<d\), and
\(a=d\) otherwise. The minimum over locally
compatible tables whose lengths agree within each row is

\[
  1-\frac{2a}{d(2a+w)}.
\]

Zero lengths are allowed. The same minimum holds separately for every
prescribed positive common length across the table. When all the observed
intervals are points, every infeasible locally compatible table instead
has optimum \(1-1/(2d)\). Feasible tables, including the empty table,
have optimum one.

## Replay

Use the [pinned project](../../../../formal/README.md) with Lean 4.37.1,
Lake and `leanchecker` on the path. A full project check supplies the
import. In a fresh copy with dependencies installed, the smaller prerequisite
build is `(cd formal && lake build BlueSkies.CoverageScalesMeasure)`.
Run these commands at the root of the checkout or extracted companion.

```sh
sh research/159/coverage/lean/check.sh
python3 -B research/159/coverage/lean/control.py
```

The [script](check.sh) compiles with warnings treated as errors, prints
the axiom dependencies of the main statements and replays the new
module with Lean's own kernel checker. It uses two threads and removes
its temporary object under `tmp/159/widthproof/`. With `--quick` it only
runs the source check and axiom audit. Neither mode builds dependencies.
A full replay of the imported project is a separate check.

The [saved output](replay.txt) includes the two commands. The source
audits all declarations created in the file, including generated helpers.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The
declaration counts include generated lemmas. This standalone supplement
is separate from the main project's module and theorem counts.

The [negative control](control.py) feeds Lean an altered copy in memory.
It checks that the proof fails at each intended change and that the axiom
audit rejects the incomplete proofs. One change substitutes the all-point
answer \(5/6\) for \(7/9\) at \(d=w=3\). The other allows
\(h=(d-1)t\) in the price proof. At that endpoint the differences \(t\)
on all but one edge and \(-(d-1)t\) on the last give only one failed
anchor inequality and no failed window inequality. The strict upper
bound on \(h\) matters.

## What to inspect

All names below are in `BlueSkies.CoverageScales.EqualLengths`.
The original [table model](../../../../formal/BlueSkies/CoverageScalesTable.lean)
uses a finite row type, columns `Fin d` and real closed intervals on the
observed cells. `Table.Local` allows a fresh fit after each column
deletion. `WithinRows` compares lengths only on observed cells. `Common E h`
requires that every such length equal \(h\). The instance `NeZero d`
needed for cyclic arithmetic follows from \(d\ge3\).

| Statement | Checked meaning |
|---|---|
| `lower_bound` | A finite assignment law meets every cell's target. The same target is achievable by an unrestricted joint probability measure and bounds `Table.optimum` from below. |
| `sharp_table` and `sharp_minima` | For each \(h>0\) a finite infeasible table attains the bound. Both the rowwise class and the prescribed common-length class have this least optimum. |
| `example_optimum` and `one_full_row` | The construction works for \((d-2)t\le h<(d-1)t\) with \(t>0\). At \(w=d\), keeping just one complete row and the \(d\) anchors suffices. |
| `point_optimum`, `point_table` and `point_minimum` | The point case is an equality for every instance. A table of \(d\) two-cell anchors witnesses the minimum for every cap at least two. |
| `short_count` and `short_test` | In a specified infeasible table, one column order and cycle work for all real targets. The unrestricted target is achievable exactly when a law on the \(d+\binom d2\) candidate simplex points meets the Hall inequalities, with target at most one. |
| `short_lp` and `endpoint_count` | The Hall tests are equivalent to a common law and nonnegative allocation masses. Each conflicting row and draw has two available entries whose sum is the draw mass. Every other entry is zero. Each cell's total is at most the common miss budget. |
| `small_values` | The guarantees for ascending \(w\) are \(5/6,7/9\) at \(d=3\) and \(7/8,6/7,5/6\) at \(d=4\). |

The [measure bridge](../../../../formal/BlueSkies/CoverageScalesMeasure.lean)
identifies the optimum over all joint laws with the finite-law optimum.
The proof uses [cycle extraction](../../../../formal/BlueSkies/CoverageScalesOrder.lean)
and [the simplex equivalence](../../../../formal/BlueSkies/CoverageScalesProjection.lean).
For the uniform guarantee the law uses only consecutive midpoints.
Pairwise separation leaves at most one selected active edge with slack
below one half. The reverse and shortcut inequalities make its incident
cells disjoint from the other active edges, including in dimension three.
All remaining selected edges together satisfy the incident-cell budget.

For sharpness the anchor intervals are \([t,t+h]\) and \([-h,0]\).
Each window consists of \(w\) cyclically consecutive cells with intervals
\([0,h]\). The deletion proof constructs column differences directly.
The price proof also uses the original differences. They sum to zero,
so either two anchors fail or the one failing edge also forces a miss
in each of the \(a\) windows containing it.

The exact test for a specified table uses **all** two-coordinate
midpoints. The bound on support concerns the simplex draw before row
allocation. The proof treats one common target, leaves arbitrary
cell-specific targets open here and makes no claim of sharpness for
each externally prescribed vector of distinct row lengths. It verifies
a feasibility equivalence and supplies no numerical LP solver.

This was a retrospective formalisation after seeing the proposed answer
and the separate derivation behind the [direct checks](../../../../papers/review/round10/coverage/equal.py).
It checks the formal statements and their dependencies. The match to
the manuscript, priority and independent human review remain separate.
