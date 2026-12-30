# 01 · Solovay derivatives

These checks use exact finite examples. This package makes no claim of Lean verification of the field or closure theorems.

## Finite replay

From this directory run the following with Python 3.13 and the standard library. No downloads are required.

```sh
sh verify.sh
```

The driver runs 6 scripts with assertions enabled and compares their output with the supplied results after normalising line endings. Each PASS line identifies a matching reference file. Computation can detect specific errors. These runs do not establish originality or correctness of the full mathematical arguments.

## Coverage of the six scripts

The [check inventory](supplement/README.md) gives the counts for each script. The original depth-ten tree in [cutoff.py](supplement/cutoff.py) has 11,264 boxes and 1,024 paths but reaches only two certified hits. The position test covers 1,428 precision checks. A separate bounded martingale forces 58 to 64 certified hits under two initial signs and four readiness delays. The script compares greedy hits with all attainable subsequence lengths at 512 prefixes. Freezing the sign breaks domination in all eight runs. Six invalid or missing threshold outputs are rejected.

The level test in [tables.py](supplement/tables.py) checks 1,023 conditional means. Using the next sign too early breaks 195. The other controls and counts are recorded beside their scripts. The two maxima in [cutoff.json](supplement/cutoff.json) refer to different experiments. The tree maximum is `max_certified` and the forced runs use `long_max_certified`.
