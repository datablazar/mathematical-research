"""Offline article checks for the revised manuscripts. Lean has separate drivers.

Keep the study 159 executor, libraries and exact transcript checks intact.
Select the experiments needed for the revised scope here. The historical
calendar survey can be recovered separately in the private companion.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
OLD = runpy.run_path(str(ROOT / "research/159/replay.py"))
CORE = dict(OLD["CORE"])
EXTENDED = dict(OLD["EXTENDED"])
CORE["calendar"] = [
    "round10/calendar/nine",
    "round10/calendar/disk_gram",
    "research/159/calendar/eight",
    "research/159/calendar/odd",
    "round10/independent/stability",
    "round10/independent/precision",
    "round10/inverse/check",
    "research/155/peaks",
]
EXTENDED["calendar"] = [
    "research/159/calendar/summaries",
    "research/159/calendar/jacobian",
    "round10/independent/dates",
    "research/155/magnitude",
    "research/155/tail",
    "research/155/cubature",
    "round10/calendar/tail_integer",
    "round11/calendar/check",
    "research/160/calendar/transfer",
]
CORE["correlation"] = [*CORE["correlation"], "round11/correlation/corners"]
EXTENDED["coverage"] = [*EXTENDED["coverage"], "round11/coverage/five", "round11/coverage/orders"]
EXACT = OLD["EXACT"] | {
    "research/160/calendar/transfer",
    "round11/correlation/corners",
    "round11/coverage/five",
    "round11/coverage/orders",
}
EXTRA_WL = {"calendar": ["phase"], "coverage": ["extra"], "correlation": []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=tuple(CORE))
    parser.add_argument("--full", action="store_true", help="include extended checks")
    parser.add_argument("--wolfram", action="store_true", help="include local Wolfram checks")
    parser.add_argument("--only", choices=("full", "wolfram", "catalogue"))
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Enable assertions and unset PYTHONOPTIMIZE")
    if args.only and (args.full or args.wolfram):
        parser.error("Choose one optional group alone or use the additive flags")
    name = args.paper
    jobs = [] if args.only else list(CORE[name])
    if args.full or args.only == "full":
        jobs.extend(EXTENDED[name])
    if args.only == "catalogue":
        if name != "coverage":
            parser.error("Only the interval article has a catalogue check")
        if not (ROOT / "research/013/data/extended.csv.gz").is_file():
            parser.error("Supply the original extended.csv.gz in research/013/data first")
        jobs.extend(["research/159/coverage/derived --source", "round10/coverage/screen", "check_coverage"])
    run = OLD["run"]
    for job in jobs:
        stem, *options = job.split()
        source = OLD["path"](stem)
        run([sys.executable, "-B", str(source.with_suffix(".py")), *options],
            expected=source.with_suffix(".txt") if stem in EXACT and not options else None)
    count = len(jobs)
    if args.wolfram or args.only == "wolfram":
        for file in [
            Path("papers/review/round6") / name,
            *(Path("research/159") / name / x for x in OLD["WOLFRAM"][name]),
            *(Path("research/160") / name / x for x in EXTRA_WL[name]),
        ]:
            expected = (file.with_name(file.name + "-wolfram.txt")
                        if file.parts[0] == "papers" else file.with_suffix(".txt"))
            run(["wolframscript", "-local", "-file", str(file.with_suffix(".wls"))],
                expected=expected, wolfram=True)
            count += 1
    if not count:
        parser.error("No checks selected")
    print(f"PASS {name} ({count} processes). These checks do not certify an entire article.")


if __name__ == "__main__":
    main()
