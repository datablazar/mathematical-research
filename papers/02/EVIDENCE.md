# 02 · Semicomputable directions

See the [finite test inventory](supplement/README.md) for the examples and controls. The [Lean replay](supplement/lean/priority/PRIORITY.md) covers 21 audited declarations across Priority and TailChecks. It proves scheduling and estimates under hypotheses on reports, witnesses and geometry. Constructing those inputs and applying the conditional estimates to the manuscript still require mathematical arguments.

## Finite replay

From this directory run the following with Python 3.13 and the standard library. No downloads are required.

```sh
sh verify.sh
```

The driver runs 6 scripts with assertions enabled and compares their output with the supplied results after normalising line endings. Each PASS line identifies a matching reference file. Computation can detect specific errors. These runs do not establish originality or correctness of the full mathematical arguments.
