#!/bin/sh
# Start at the extracted article root or in this checkout, with the
# interval library compiled and the pinned toolchain on PATH.
set -eu
unset CDPATH
cd "$(dirname "$0")/../../../.."
src="$PWD/research/160/coverage/lean"
mkdir -p tmp/160
work=$(mktemp -d "$PWD/tmp/160/extra.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd formal
export LEAN_PATH="$work" LEAN_NUM_THREADS=2
version=$(lake env lean --short-version)
test "$version" = 4.37.1 || { echo "Expected Lean 4.37.1, got $version" >&2; exit 1; }
echo "Lean $version. Compiling the one-extra-triple result."
set -- ExtraBase ExtraShape ExtraFork ExtraInterior ExtraMass ExtraReverse ExtraNear ExtraPrice ExtraPath ExtraResult
printf '%s\n' "$@" | LC_ALL=C sort > "$work/expected"
for module in "$@"; do
    lake env lean -DwarningAsError=true -R "$src" -o "$work/$module.olean" "$src/$module.lean"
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
diff -u "$work/expected" "$work/checked"
for key in guarantee sharp five correction; do
    grep -Fqx "'BlueSkies.CoverageScales.Triples.Extra.$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
done
echo 'Passed the lower bound, attaining witness, five-column case and exact correction.'
