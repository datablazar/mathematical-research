#!/bin/sh
# Build just these modules against the checkout's pinned Lean and mathlib.
set -eu
cd "$(dirname "$0")/../../../.."
source_dir=../research/159/calendar/lean
local_bin="$PWD/tmp/formal/lean-4.37.1-darwin_aarch64/bin"
if [ -x "$local_bin/lake" ]; then
    PATH="$local_bin:$PATH"
    export PATH
fi
mkdir -p tmp/159/calendarproof
scratch=$(mktemp -d "$PWD/tmp/159/calendarproof/run.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/NineVisits"
export LEAN_PATH="$scratch" LEAN_NUM_THREADS=2
cd formal
if [ ! -r .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Probability/Distributions/Gaussian/Multivariate.olean ]; then
    echo 'Prepare the pinned mathlib cache in formal/ first. See the supplement README.' >&2
    exit 1
fi
version=$(lake env lean --version)
printf '%s\n' "$version"
case "$version" in
    'Lean (version 4.37.1,'*) ;;
    *) echo 'Expected Lean 4.37.1' >&2; exit 1 ;;
esac
for file in NineVisits/Window NineVisits/Columns NineVisits/Gram NineVisits/Geometry \
            NineVisits/Separation NineVisits/Gaussian NineVisits/Law NineVisits/LeastSquares NineVisits
do
    echo "Checking $file"
    lake env lean -DwarningAsError=true -R "$source_dir" -o "$scratch/$file.olean" "$source_dir/$file.lean"
    printf '%s\n' "$file" | tr / . >> "$scratch/expected"
done
lake env leanchecker --verbose NineVisits > "$scratch/replay" || {
    cat "$scratch/replay" >&2
    exit 1
}
cat "$scratch/replay"
lake env lean -DwarningAsError=true "$source_dir/Audit.lean" > "$scratch/audit" || {
    cat "$scratch/audit" >&2
    exit 1
}
cat "$scratch/audit"
sort "$scratch/expected" > "$scratch/modules"
sed -n 's/^replaying //p' "$scratch/replay" | sort > "$scratch/replayed"
sed -n 's/^audited //p' "$scratch/audit" | sort > "$scratch/audited"
diff -u "$scratch/modules" "$scratch/replayed"
diff -u "$scratch/modules" "$scratch/audited"
grep -Fqx "'NineVisits.calendar_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/audit"
echo 'Passed compilation, kernel replay and axiom audit.'
