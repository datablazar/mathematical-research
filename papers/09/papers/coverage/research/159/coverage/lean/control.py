"""Reject two changes to the supplement, in memory only."""
from pathlib import Path
import os
import subprocess

here = Path(__file__).resolve().parent
source = (here / "EqualLengths.lean").read_text(encoding="utf-8")


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"Control marker missing or ambiguous: {old}")
    return text.replace(old, new)


def line_of(text, marker):
    if text.count(marker) != 1:
        raise SystemExit(f"Expected one check at {marker!r}")
    return text.count("\n", 0, text.index(marker)) + 1


# Let the excluded boundary into the price lemma, and adjust its caller.
edited = replace_once(
    source,
    "(upper : h < ((d:ℝ)-1)*t)\n    (y : Fin d → ℝ)",
    "(upper : h ≤ ((d:ℝ)-1)*t)\n    (y : Fin d → ℝ)",
)
edited = replace_once(
    edited, "pointwise_price sz ht upper", "pointwise_price sz ht upper.le"
)
# Give the common positive length class the all-point answer.
edited = replace_once(edited, "guarantee 3 3 = 7/9", "guarantee 3 3 = 5/6")
run = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    input=edited, text=True, cwd=here.parents[3] / "formal",
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    env={**os.environ, "LEAN_NUM_THREADS": "2"},
)
expected = (
    (line_of(edited, "linarith only [single_failure"), "linarith failed"),
    (line_of(edited, "guarantee 4 4 = 5/6"), "unsolved goals"),
)
if (run.returncode == 0 or
        any(not any(f":{line}:" in msg and reason in msg
                    for msg in run.stdout.splitlines()) for line, reason in expected) or
        "Unexpected axiom sorryAx" not in run.stdout):
    raise SystemExit("Unexpected result for the two controls.\n" + run.stdout)
print("Rejected the included upper endpoint and the incorrect 5/6 triangle value.")
print("The axiom audit also rejected the incomplete proofs.")
