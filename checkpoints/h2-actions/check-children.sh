#!/usr/bin/env bash
# Local verifier only. Never calls submit, send, reserve, or a PR command.
set -euo pipefail
umask 077
if [[ $# != 2 || ( $1 != lint && $1 != probe && $1 != warm && $1 != check ) ]]; then
  echo 'Usage: bash check-children.sh lint|probe|warm|check DEDICATED_DIRECTORY' >&2
  exit 64
fi
mode=$1
pkg=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
out=$(mktemp -d "$work/result.XXXXXXXX")
echo "Evidence in $out"
oma="$out/oma"
export OMA_FC="$work/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
if [[ $mode != lint ]]; then
  if [[ ! -e $OMA_FC ]]; then
    [[ $mode == probe ]] || { echo 'Missing FC. Run probe first.';exit 3; }
    git init -q "$OMA_FC"
    git -C "$OMA_FC" remote add origin https://github.com/google-deepmind/formal-conjectures.git
    git -C "$OMA_FC" fetch --no-tags --depth=1 origin "$pin"
    git -C "$OMA_FC" checkout -q --detach "$pin"
  fi
  cd "$OMA_FC"
  test "$(git rev-parse HEAD)" = "$pin"
  test -z "$(git status --porcelain)" || { echo 'Provide a clean dedicated FC checkout. Preserve any existing edits.';exit 3; }
  sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
fi
lean --version |tee "$out/toolchain.log" |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
if [[ $mode != lint ]]; then
  if [[ $mode == probe ]]; then
    # Request the pinned small dependency set using the official cache client.
    lake exe cache get Mathlib.Data.Nat.Basic 2>&1 |tee "$out/probe.log"
    python3 -B "$pkg/pins.py" |tee "$out/packages.log"
    lake build --no-build +Mathlib.Data.Nat.Basic 2>&1 |tee "$out/basic.log"
    echo 'Pinned subset ready'
    exit 0
  fi
  if [[ $mode == warm ]]; then
    lake build --no-build +Mathlib.Data.Nat.Basic 2>&1 |tee "$out/basic.log"
    lake exe cache get 2>&1 |tee "$out/cache.log"
  fi
  python3 -B "$pkg/pins.py" |tee "$out/packages.log"
  lake build --no-build +Mathlib 2>&1 |tee "$out/mathlib.log" || {
    echo 'Missing Mathlib build. Neither timed check started.';exit 4
  }
  targets=(FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
  if [[ $mode == warm ]];then
    lake build "${targets[@]}" 2>&1 |tee "$out/warm.log"
  fi
  lake build --no-build +Mathlib "${targets[@]}" 2>&1 |tee "$out/ready.log" || exit 5
  if [[ $mode == warm ]];then
    echo 'Mathlib and formal-conjectures ready'
    exit 0
  fi
fi
# Sparse fetch retains the entire commit tree for the linter's Git checks.
if [[ -n ${OMA_LOCAL:-} ]];then
  git -C "$OMA_LOCAL" cat-file -e "$OMA_LINT_BASE^{commit}"
  git clone -q --no-checkout --local --no-hardlinks "$OMA_LOCAL" "$oma"
  cd "$oma"
  # Preserve partial clone behavior when the source omits unrelated blobs.
  if [[ "$(git -C "$OMA_LOCAL" config --get remote.origin.promisor || true)" = true ]]; then
    git remote set-url origin https://github.com/lefttosolve2/open-math-agents.git
    git config remote.origin.promisor true
    git config remote.origin.partialclonefilter blob:none
  fi
else
  git init -q "$oma"
  cd "$oma"
  git remote add origin https://github.com/lefttosolve2/open-math-agents.git
  for wait_time in 0 30 60 120; do
    sleep "$wait_time"
    if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
  done
  python3 -B "$pkg/fetch-inputs.py"
fi
cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
git checkout -q --detach "$OMA_LINT_BASE"
python3 -B "$pkg/validate.py" "$oma" "$out/tests" 2>&1 |tee "$out/lint.log"
if [[ $mode == lint ]];then exit 0;fi
result=0
for n in 1 2;do
  id=SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H$n.R1
  cmp "reductions/$id.lean" "$pkg/reductions/$id.lean"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  bash tools/oma.sh check "$id" 2>&1 |tee "$out/H$n-check.log" || rc=$?
  echo "Client exit $rc" |tee -a "$out/H$n-check.log"
  if [[ ! -f .oma/verdict.json ]];then result=1;continue;fi
  mv .oma/verdict.json "$out/H$n-verdict.json"
  if [[ $rc != 0 ]];then result=1;fi
  python3 -I - "$out/H$n-verdict.json" "$out/tests/H$n-lint.json" <<'PY' || result=1
import sys,json
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'))
if v.get('verdict')!='accepted' or any(v.get(k)!=t[k] for k in ['file','theorem','imports','target','hypotheses']):
    raise SystemExit(1)
PY
done
exit "$result"
