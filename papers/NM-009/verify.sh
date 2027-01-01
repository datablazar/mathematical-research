#!/bin/sh
set -eu
cd "$(dirname "$0")/supplement"
python3 -I -B replay.py --only python
