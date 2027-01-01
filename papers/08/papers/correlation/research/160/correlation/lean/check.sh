#!/bin/sh
# Start at the extracted article root or in this checkout, with the
# pinned Lean toolchain on PATH and its mathlib cache available.
set -eu
unset CDPATH
cd "$(dirname "$0")/../../../.."
src="$PWD/research/160/correlation/lean"
old="$PWD/research/159/correlation/lean"
mkdir -p tmp/160
work=$(mktemp -d "$PWD/tmp/160/location.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd formal
export LEAN_PATH="$work" LEAN_NUM_THREADS=2
version=$(lake env lean --short-version)
test "$version" = 4.37.1 || { echo "Expected Lean 4.37.1, got $version" >&2; exit 1; }
echo "Lean $version. Compiling the support lemma, observed means and five records."
set -- FaceDegree CommonDegree ThreeCorners SupportBase SupportCorners SupportMean SupportPositive SupportUnit Locations SupportTests
printf '%s\n' "$@" | LC_ALL=C sort > "$work/expected"
for module in "$@"; do
    case "$module" in
        FaceDegree|CommonDegree) folder=$old ;;
        *) folder=$src ;;
    esac
    lake env lean -DwarningAsError=true -R "$folder" -o "$work/$module.olean" "$folder/$module.lean" > "$work/log" || {
        cat "$work/log" >&2
        exit 1
    }
done
lake env leanchecker --verbose "$@" > "$work/kernel"
sed -n 's/^replaying //p' "$work/kernel" | LC_ALL=C sort > "$work/replayed"
diff -u "$work/expected" "$work/replayed"
echo 'All ten compiled modules replayed.'
lake env lean -DwarningAsError=true "$src/Audit.lean" > "$work/audit" || {
    cat "$work/audit" >&2
    exit 1
}
cat "$work/audit"
sed -n 's/^audited //p' "$work/audit" | LC_ALL=C sort > "$work/checked"
grep -v -E '^(FaceDegree|CommonDegree)$' "$work/expected" > "$work/new"
diff -u "$work/new" "$work/checked"
for key in PearsonCorners.maximum PearsonCorners.maximizing_iff PearsonSupport.negative_corners PearsonSupport.nonpositive_support PearsonSupport.positive_support PearsonSupport.unit_support PearsonSupport.recorded_mean PearsonSupport.mean_endpoint PearsonSupport.minimum_five PearsonCorners.three_required PearsonCorners.mean_essential PearsonSupport.Tests.no_single_corner_fit; do
    grep -Fqx "'$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
done
echo 'Passed the support lemma, the mean corollary and the sharp example.'

# A non-strict cut would let in the six ordered two-corner ties.
sed 's/\^ 2 < 9\*P/^ 2 ≤ 9*P/' "$src/ThreeCorners.lean" > "$work/Control.lean"
if lake env lean "$work/Control.lean" > "$work/errors" 2>&1; then
    echo 'The deliberate non-strict cut unexpectedly passed.' >&2
    exit 1
fi
test "$(grep -c 'error: Application type mismatch' "$work/errors")" -eq 6 || {
    cat "$work/errors" >&2
    exit 1
}
echo 'Rejected the non-strict comparison at six repeated-corner ties.'
