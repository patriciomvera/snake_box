#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
for k; do
  until [[ -s $k/done.log ]]; do
    if [[ -s $k/errors.log ]]; then break; fi
    test "$(df -B1 --output=avail . | tail -1)" -gt 1500000000 || exit 75
    sleep 10
  done
  if [[ -s $k/done.log ]]; then
    python3 -B lint-packed.py "$k" ../lintbase candidates.git > "$k/lint.log" 2>"$k/lint-error.log" || { tail -5 "$k/lint-error.log"; exit 1; }
  fi
done
