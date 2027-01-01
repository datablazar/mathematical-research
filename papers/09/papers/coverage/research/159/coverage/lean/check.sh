#!/bin/sh
# Check this supplement against the previously built, pinned project.
set -eu
unset CDPATH
cd "$(dirname "$0")/../../../../formal"
case "${1-}" in
    ''|--quick) ;;
    *) echo "Usage: sh check.sh [--quick]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=2
src=../research/159/coverage/lean
if [ ! -f .lake/build/lib/lean/BlueSkies/CoverageScalesMeasure.olean ]; then
    echo "Build BlueSkies.CoverageScalesMeasure first as described in the supplement README." >&2
    exit 1
fi
pinned=$(sed 's/^.*:v//' lean-toolchain)
actual=$(lake env lean --short-version)
if [ "$actual" != "$pinned" ]; then
    echo "Expected Lean $pinned, found $actual." >&2
    exit 1
fi
printf 'Lean %s. Checking EqualLengths.lean with warnings as errors.\n' "$actual"
if [ "${1-}" = --quick ]; then
    exec lake env lean -DwarningAsError=true "$src/EqualLengths.lean"
fi

mkdir -p ../tmp/159/widthproof
work=$(mktemp -d "$PWD/../tmp/159/widthproof/replay.XXXXXXXX")
trap 'rm -f "$work/EqualLengths.olean"; rmdir "$work"' EXIT
trap 'exit 1' HUP INT TERM
lake env lean -DwarningAsError=true -R "$src" -o "$work/EqualLengths.olean" "$src/EqualLengths.lean"
lake env sh -ec '
    export LEAN_PATH="$1:$LEAN_PATH"
    leanchecker --verbose EqualLengths
' sh "$work"
echo 'Kernel replay of EqualLengths passed.'
