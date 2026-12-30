# 05 · The sharp degree bound for the mixed second derivative

Run `sh verify.sh` here with Python 3.10 or later. The script runs [check.py](check.py) offline with assertions enabled and compares the output with [expected.txt](expected.txt). All inputs are generated in the code. Only the Python standard library is needed.

## What the computation tests

* **Cosine transfer in Lemma 2.1.** For four frequencies of the form (5ʲ, (−5)ʲ), j from 0 to 3, expand each product in signed digits. Directly sum all coefficients with the same frequency. Five partial products times 81 digit vectors give 405 exact rational comparisons. All agree. Using base one instead repeats frequencies and deliberately breaks 200 comparisons. The control passes only if it detects failures.
* **Averaging two directional readings.** Take three fields on two points, with entries in {−1, 0, 1}. Test both bounds for each weight 0, ¼, ½, ¾ and 1 using the sum and maximum norms. All 7,290 paired comparisons use integer arithmetic. For a purely mixed field, averaging the two opposite diagonal readings before taking a norm gives zero at equal weights, whereas averaging the norms preserves the signal.

These finite identities leave the general transfer estimate, the analytic kernel bounds and the growth in the degree to the proofs in the paper. There is no Lean formalisation in this folder.
