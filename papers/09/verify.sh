#!/bin/sh
set -eu
cd "$(dirname "$0")/papers/coverage/"
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
python3 -B research/160/replay.py coverage
