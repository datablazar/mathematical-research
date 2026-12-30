#!/bin/sh
# Run in an existing Lean 4.37.1 + Mathlib v4.37.1 installation.
# Supply the path to the Mathlib root as the only argument.
set -eu
if [ "$#" -ne 1 ]; then
  printf '%s\n' 'Usage: sh replay-payments.sh /path/to/mathlib4' >&2
  exit 2
fi
mathlib=$(cd "$1" && pwd -P)
cd "$(dirname "$0")"
here=$(pwd -P)
if [ ! -d "$mathlib/.lake/build/lib/lean/Mathlib" ]; then
  printf '%s\n' 'Expected a built Mathlib checkout or local cache.' >&2
  exit 2
fi
build=$(mktemp -d "$here/.payments.XXXXXXXX")
cleanup() {
  for name in Payments.lean PaymentAudit.lean Payments.olean audit.txt; do
    if [ -f "$build/$name" ]; then rm "$build/$name"; fi
  done
  rmdir "$build"
}
trap cleanup EXIT
cp Payments.lean PaymentAudit.lean "$build"
cd "$build"
export LEAN_NUM_THREADS=1
LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for lib in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
lean --version
lean -j1 -DwarningAsError=true -o Payments.olean Payments.lean
leanchecker -v Payments
lean -j1 -DwarningAsError=true PaymentAudit.lean > audit.txt || { cat audit.txt; exit 1; }
cat audit.txt
diff -u "$here/payment-checked.txt" audit.txt
