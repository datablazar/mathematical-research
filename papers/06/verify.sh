#!/bin/sh
set -eu
cd "$(dirname "$0")"
# An isolated launcher prevents PYTHONOPTIMIZE from disabling the tests.
python3 -IBS - <<'PYTHON'
from pathlib import Path
import subprocess
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or later is required")
for name in ['check', 'equality', 'heights', 'powers', 'loss']:
    # Include local imports (such as heights or forests), excluding site packages.
    result = subprocess.run(
        [sys.executable, "-EBS", name + ".py"],
        capture_output=True, text=True, check=False,
    )
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    if result.returncode:
        raise SystemExit(f"{name}.py exited with status {result.returncode}")
    reference = Path("expected.txt" if name == "check" else name + ".json")
    if result.stdout != reference.read_text(encoding="utf-8"):
        print(result.stdout)
        raise SystemExit(f"{name}.py output differs from {reference}")
    print(f"PASS {name}.py matched {reference}")
PYTHON
