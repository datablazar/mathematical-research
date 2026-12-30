#!/bin/sh
set -eu
cd "$(dirname "$0")"
result=$(python3 -B check.py)
printf '%s\n' "$result" | diff -u checks.txt -
printf '%s\n' "04 Davis: finite checks and negative controls reproduced."
