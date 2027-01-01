"""Replay a single paper's numerical and finite mathematical checks, offline.

The core uses the Python standard library. The extended and source checks need
the libraries listed in the accompanying guide. Lean proofs have separate drivers.
"""

from __future__ import annotations

import argparse
import difflib
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REVIEW = Path("papers/review")
STUDY = Path("research/159")
CORE = {
    "calendar": [
        "round10/calendar/nine",
        "round10/calendar/disk_gram",
        "research/159/calendar/eight",
        "research/159/calendar/odd",
        "round10/independent/stability",
        "round10/independent/precision",
        "round10/inverse/check",
        "round7/calendar",
        "round8/calendar",
        "round5/calendar",
        "research/155/peaks",
    ],
    "correlation": [
        "round10/correlation/degree_six",
        "round10/correlation/sweep_audit",
        "round10/correlation/face_audit",
        "research/159/correlation/precedent",
        "research/146/check",
        "round5/correlation-check",
    ],
    "coverage": [
        "round10/coverage/equal",
        "round10/coverage/direct",
        "round10/coverage/odd",
        "round10/coverage/patterns",
        "research/159/coverage/derived",
        "research/159/coverage/independent",
        "round6/coverage",
        "round7/coverage",
    ],
}
EXTENDED = {
    "calendar": [
        "research/159/calendar/summaries",
        "research/159/calendar/jacobian",
        "round10/independent/dates",
        "research/155/magnitude",
        "research/155/tail",
        "research/155/cubature",
        "round10/calendar/tail_integer",
        "round10/calendar/trials",
        "round5/calendar --simulate",
    ],
    "correlation": [
        "research/159/correlation/independent",
        "round6/correlation",
        "round7/correlation",
    ],
    "coverage": [
        "research/159/coverage/sparse",
        "round3/coverage_scales",
        "round4/coverage_patterns",
        "round10/coverage/growth",
    ],
}
WOLFRAM = {
    "calendar": ["nine", "transform", "moments", "precision"],
    "correlation": ["endpoint"],
    "coverage": ["slacks", "asymptotics"],
}
EXACT = {
    "research/159/calendar/eight",
    "research/159/calendar/odd",
    "research/159/coverage/independent",
    "research/159/correlation/precedent",
    "research/159/coverage/derived",
    "research/159/coverage/sparse",
    "round10/calendar/nine",
    "round10/calendar/disk_gram",
    "round10/independent/stability",
    "round10/independent/precision",
    "round10/calendar/tail_integer",
    "round10/calendar/trials",
    "round10/correlation/degree_six",
    "round10/correlation/sweep_audit",
    "round10/correlation/face_audit",
    "round10/coverage/direct",
    "round10/coverage/odd",
    "round10/coverage/screen",
    "round10/coverage/equal",
    "round10/coverage/growth",
    "round10/coverage/patterns",
}
THREADS = {
    name: "1"
    for name in (
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
        "MKL_NUM_THREADS",
    )
}


def path(stem: str) -> Path:
    return (Path() if stem.startswith("research/") else REVIEW) / stem


def run(
    command: list[str], *, expected: Path | None = None, wolfram: bool = False
) -> None:
    if "--table" in command or command[2].endswith("/ties.py"):
        print("Running", command[2], "with original archives", flush=True)
    else:
        print("Running", *command[1:], flush=True)
    proc = subprocess.run(
        command,
        cwd=ROOT,
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env={**os.environ, **THREADS},
    )
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    if not proc.stdout.strip():
        raise RuntimeError(f"No check output for {command[-1]}")
    if wolfram and any(
        bad in proc.stdout for bad in ("::", "FAIL", "Failed", "failure", "$Aborted")
    ):
        raise RuntimeError("Wolfram diagnostic or failed test")
    if expected:
        ref = (ROOT / expected).read_text(encoding="utf-8")
        if ref.splitlines() != proc.stdout.splitlines():
            print(
                "\n".join(
                    difflib.unified_diff(
                        ref.splitlines(),
                        proc.stdout.splitlines(),
                        fromfile=str(expected),
                        tofile="replay",
                        n=2,
                        lineterm="",
                    )
                ),
                file=sys.stderr,
            )
            raise RuntimeError("Exact transcript mismatch")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=tuple(CORE))
    parser.add_argument(
        "--full",
        action="store_true",
        help="also rerun numerical checks and larger exhaustive examples",
    )
    parser.add_argument(
        "--wolfram", action="store_true", help="add the local Wolfram calculations"
    )
    parser.add_argument(
        "--survey",
        nargs=2,
        type=Path,
        metavar=("TABLE_ZIP", "FIGURE_ZIP"),
        help="also rederive the calendar reconstruction from the original archives",
    )
    parser.add_argument(
        "--pdf-python",
        type=Path,
        help="optional Python executable with PyMuPDF for --survey",
    )
    parser.add_argument(
        "--only",
        choices=("full", "wolfram", "survey", "catalogue"),
        help="run one optional group alone, useful for separate environments",
    )
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error(
            "Use an interpreter with assertions enabled and unset PYTHONOPTIMIZE"
        )
    name = args.paper
    if (args.survey and name != "calendar") or (
        args.only == "survey" and not args.survey
    ):
        parser.error("The survey needs the calendar paper and both ZIP paths")
    if args.only == "catalogue" and name != "coverage":
        parser.error("The catalogue belongs to the coverage paper")
    if args.only and (
        args.full or args.wolfram or (args.survey and args.only != "survey")
    ):
        parser.error("--only selects one optional group. Omit --full and --wolfram")
    if args.pdf_python and not args.survey:
        parser.error("Pass --pdf-python only with --survey")
    jobs = [] if args.only else list(CORE[name])
    if args.only == "full" or (not args.only and args.full):
        jobs.extend(EXTENDED[name])
    if args.only == "catalogue":
        if not (ROOT / "research/013/data/extended.csv.gz").is_file():
            parser.error(
                "Supply the original extended.csv.gz in research/013/data first, see extended.json"
            )
        jobs.extend(
            [
                "research/159/coverage/derived --source",
                "round10/coverage/screen",
                "check_coverage",
            ]
        )
    n = 0
    for job in jobs:
        stem, *options = job.split()
        source = path(stem)
        run(
            [sys.executable, "-B", str(source.with_suffix(".py")), *options],
            expected=source.with_suffix(".txt")
            if stem in EXACT and not options
            else None,
        )
        n += 1
    if args.only == "wolfram" or (not args.only and args.wolfram):
        for file in [
            REVIEW / "round6" / name,
            *(STUDY / name / f for f in WOLFRAM[name]),
        ]:
            run(
                ["wolframscript", "-local", "-file", str(file.with_suffix(".wls"))],
                expected=file.with_suffix(".txt")
                if file.is_relative_to(STUDY)
                else file.with_name(file.name + "-wolfram.txt"),
                wolfram=True,
            )
            n += 1
    if args.survey and args.only in (None, "survey"):
        table, figures = (str(f.absolute()) for f in args.survey)
        more = (
            ["--pdf-python", str(args.pdf_python.absolute())] if args.pdf_python else []
        )
        run(
            [
                sys.executable,
                "-B",
                str(REVIEW / "round10/calendar/survey.py"),
                "--table",
                table,
                "--fig",
                figures,
                *more,
            ]
        )
        run([sys.executable, "-B", str(STUDY / "calendar/ties.py"), table])
        n += 2
    if not n:
        parser.error("No checks were selected")
    print(
        f"PASS {name} ({n} processes). These checks do not certify an entire article."
    )


if __name__ == "__main__":
    main()
