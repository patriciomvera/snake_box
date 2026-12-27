#!/usr/bin/env bash
# Exact C5 root312 shard 5 only; reuse C6's idle pinned native cache, never duplicate another shard.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-check
mapfile -t ready < <(find /tmp -maxdepth 2 -type f -name 'pair6_delivery2412.accepted' -printf '%h\n')
test "${#ready[@]}" = 1
native="${ready[0]}"
test -f "$native/pair6_delivery241111312.accepted"
export Q7_WARM_FC="$native/FC"
test "$(git -C "$Q7_WARM_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -d "$Q7_WARM_FC/.lake"
for candidate in "$native"/result.*/oma; do
  if [[ -d "$candidate/.git" ]] && [[ "$(git -C "$candidate" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519 ]] && [[ -z "$(git -C "$candidate" status --porcelain)" ]]; then
    export Q7_WARM_OMA="$candidate"
    break
  fi
done
file="$(mktemp "$native/root312-shard5.XXXXXXXX.sh")"
curl --proto '=https' --retry 3 --retry-all-errors -fsSL https://raw.githubusercontent.com/patriciomvera/snake_box/aedc900550c722d0c1b6dc3003afeaa8115124d5/checkpoints/q7-derived/c5-square-closure-audit/codespace-root312-warm-six-shards.sh -o "$file"
printf '%s  %s\n' bbb8e30cbffdae1af287c67ba92806528023774f592b85b81b404d3f98688fe5 "$file" | sha256sum -c -
out="$repo/checkpoints/q7-derived/c5-square-closure-audit/codespace-shard5-receipts"
test ! -e "$out" || { echo "Shard5 receipt directory already exists; stop for dedup"; exit 8; }
# Preserve each exact accepted checker receipt immediately and publish on existing independent evidence branch.
log="$(mktemp "$native/root312-shard5-log.XXXXXXXX")"
echo "Shard5 source and warm FC exact; log $log"
bash "$file" 5 | tee "$log" | while IFS= read -r line; do
  if [[ "$line" = 'HF WORK '* ]]; then
    w="${line#HF WORK }"
    [[ "$w" =~ ^/tmp/square5-hf\.[A-Za-z0-9]+$ ]]
    echo "$line"
  elif [[ "$line" = 'Q7_HF_ACCEPTED '* ]]; then
    key="${line#Q7_HF_ACCEPTED }"
    [[ "$key" =~ ^square5_delivery312[0-9]*$ ]]
    test -n "${w:-}"
    src="$w/run/receipts/$key"
    (cd "$src" && sha256sum -c checked.sha256)
    mkdir -p "$out/$key/tests"
    cp "$src/"{checked.sha256,verdict.json,check.log,lint.log} "$out/$key/"
    cp "$src/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$out/$key/tests/"
    (cd "$out/$key" && sha256sum -c checked.sha256)
    cd "$repo"
    git add -- "$out/$key"
    git commit -m "Record exact C5 root312 shard5 checker receipt $key [skip ci]"
    git push origin HEAD:q7-codespace-check
    echo "$line PUBLISHED"
  elif [[ "$line" = 'Q7_HF_RECEIPT '* || "$line" = 'Q7_HF_BATCH_RECEIPTS '* ]]; then
    : # Complete bytes retained in the exact per-case files and local log.
  else
    echo "$line"
  fi
done
