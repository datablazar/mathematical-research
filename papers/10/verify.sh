#!/bin/sh
set -eu
cd "$(dirname "$0")/papers/calendar/"
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
python3 -B research/160/replay.py calendar
