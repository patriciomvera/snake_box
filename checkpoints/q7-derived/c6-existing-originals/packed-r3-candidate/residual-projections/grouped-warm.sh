#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
num="${1:?group index}"
[[ "$num" =~ ^[0-3]$ ]] || exit 64
mapfile -t groups < <(python3 -I -c 'import json,sys;print(*json.load(open("groups.json"))[int(sys.argv[1])],sep="\n")' "$num")
test "${#groups[@]}" -ge 3
work="$WORK"
clean_generated() {
  local fc="$work/FC" save
  local statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$work/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do
    if [[ -d "$fc/$d" ]]; then mv "$fc/$d" "$save/$d"; fi
  done
  test -z "$(git -C "$fc" status --porcelain)"
}
failed=0
for GROUP in "${groups[@]}"; do
  test "${GROUP}" = "${GROUP,,}"
  export GROUP
  clean_generated
  if (( $(df -Pk "$work" | awk 'END{print $4}') < 1048576 )); then echo "STOP: <1GiB free"; exit 5; fi
  echo "Q7_BEGIN $GROUP"
  rc=0
  sudo -n --preserve-env=WORK,GROUP,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GH_TOKEN systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash cap3.sh 2>&1 | tee "$WORK/03-$GROUP.log" || rc=$?
  echo "Q7_END $GROUP $rc"
  if (( rc != 0 )); then failed=1; fi
done
exit "$failed"
