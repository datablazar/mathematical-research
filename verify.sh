#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
python3 -I -B integrity.py
case "${1-all}" in
  all) set -- 01 02 03 04 05 06 07 08 09 10 ;;
  lean)
    test "$#" = 2 || exit 2
    sh papers/02/supplement/lean/priority/replay-priority.sh "$2"
    sh papers/03/supplement/lean/payments/replay-payments.sh "$2"
    echo 'Both Lean audits passed.'
    exit ;;
esac
for p do
  case "$p" in 0[1-9]|10) ;; *) echo "Unknown paper $p" >&2; exit 2;; esac
  echo "Checking paper $p"
  (cd "papers/$p" && sh verify.sh)
done
echo 'Selected finite checks passed.'
