#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
pkg="$repo/checkpoints/q7-terminal"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD^)" = "3580c9ecfbd17ac55d4734e0942aa0e7839991b6"
test "$(git diff --name-only 3580c9ecfbd17ac55d4734e0942aa0e7839991b6 HEAD)" = "q7-42231.sh"
test -z "$(git status --porcelain)"
if pgrep -x lean > /dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
cache="$persist/FC-pinned.tar.zst"
test -s "$cache" && test -s "$cache.sha256" || { echo 'STOP warm cache absent'; exit 4; }
df -h /tmp "$persist"
free -h
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -gt 10485760 || { echo 'STOP insufficient memory'; exit 5; }
test "$(df -Pk /tmp | awk 'END{print $4}')" -gt 10485760 || { echo 'STOP insufficient disk'; exit 5; }
base="$(mktemp -d /tmp/q7-c4-42231.XXXXXXXX)"
work="$base/work"; mkdir -p "$work"
exec > >(tee -a "$persist/42231-remaining.log" "$base/runner.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
unset OMA_FC OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE LEAN_PATH LEAN_SRC_PATH
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# Compare each exact candidate and ordered input to current immutable source checkpoint.
git fetch --no-tags origin f36412c5a8a97957d014da20e80bc5e99809e87f
python3 - "$pkg" <<'PY'
import hashlib,json,sys,pathlib,subprocess
p=pathlib.Path(sys.argv[1])
pin="f36412c5a8a97957d014da20e80bc5e99809e87f"
show=lambda path:subprocess.check_output(["git","show",pin+":checkpoints/q7-terminal/"+path])
cases=json.loads((p/"cases.json").read_bytes()); exact=json.loads(show("cases.json"))
expect={"odd4_delivery422312":"948f597ccf55ce5435742d86f1c12502cdf85ec3bf09d5c5587dc32af730eaf1","odd4_delivery422313":"3ccb3a5fd332b2209eee0448245946518b1f82ea56b8cf9eda9529b0be46894b","odd4_delivery422314":"b49a18255ac10de67df3db6023b49a7fa8f8375a218a0664c6d513d76f7b99fe"}
for k,h in expect.items():
    x=cases[k]; assert x==exact[k],k
    assert x["sha256"]==h and x["subgoals"]==0,k
    for path in [x["file"],*x["inputs"]]:
        local=(p/path).read_bytes()
        assert local==show(path),(k,path)
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==h,k
    print("EXACT SOURCE AND ORDERED INPUTS",k,h,len(x["inputs"]))
# All checker helper files used by the wrapper are pinned as well.
for q in ["check-leaves.sh","pins.py"]:
    assert (p/q).read_bytes()==show(q),q
PY
(cd "$persist" && sha256sum -c FC-pinned.tar.zst.sha256)
tar --zstd -xf "$cache" -C "$work"
test "$(git -C "$work/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test -z "$(git -C "$work/FC" status --porcelain)"
(cd "$work/FC" && python3 -B "$pkg/pins.py" && timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo "C4 42231 warm cache ready"
clean_generated() {
  local fc="$1/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  if [[ -z "$statuses" ]]; then return 0; fi
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$1/generated.XXXXXXXX")"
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
evidence="$repo/checkpoints/q7-derived/codespace-c4-receipts"
mkdir -p "$evidence"
worker() {
  local work=$1 key receipt dest
  shift
  for key in "$@"; do
    if [[ -f "$evidence/$key/checked.sha256" ]]; then
      (cd "$evidence/$key" && sha256sum --quiet -c checked.sha256)
      python3 - "$pkg" "$evidence/$key" "$key" <<'PY'
import hashlib,json,sys,pathlib,re
p,e,k=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3]
c=json.loads((p/"cases.json").read_text())[k]
v=json.loads((e/"verdict.json").read_text())
lineage=json.loads((e/"tests/lineage.json").read_text())
assert v["ok"] and v["verdict"]=="accepted" and v["problem"]==c["target"] and v["file"]==c["file"]
assert lineage["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519" and lineage["sha256"]==c["sha256"]==hashlib.sha256((p/c["file"]).read_bytes()).hexdigest()
assert "OMA guard: ok" in v["log"]
m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"])
assert m and set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}
PY
      echo "SKIP exact accepted $key"
      continue
    fi
    clean_generated "$work" || return 3
    if (( $(df -Pk "$work" | awk 'END{print $4}') < 2097152 )); then echo "STOP: less than 2GiB free"; return 5; fi
    echo "BEGIN $key $(date -u)"
    GROUP="$key" bash "$pkg/check-leaves.sh" check "$work" &
    checker_pid=$!
    while kill -0 "$checker_pid" 2>/dev/null; do
      echo "ACTIVE $key $(date -u)"
      ps -C lean -o pid,etime,time,rss,stat || true
      sleep 15
    done
    if wait "$checker_pid"; then
      receipt=$(find "$work" -type f -path "*/$key/checked.sha256" -print -quit)
      test -n "$receipt"
      dest="$(dirname "$receipt")"
      (cd "$dest" && sha256sum -c checked.sha256)
      (
        flock -x 9
        mkdir -p "$evidence/$key/tests"
        cp "$dest/"{checked.sha256,check.log,lint.log,verdict.json} "$evidence/$key/"
        cp "$dest/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$evidence/$key/tests/"
        (cd "$evidence/$key" && sha256sum -c checked.sha256)
        git -C "$repo" add -- "$evidence/$key"
        git -C "$repo" commit -m "Record C4 Codespace check: $key [skip ci]"
        for delay in 0 15 30 60; do sleep "$delay"; if git -C "$repo" push origin "HEAD:$branch"; then break; fi; done
        test "$(git -C "$repo" rev-parse HEAD)" = "$(git -C "$repo" ls-remote origin "refs/heads/$branch" | cut -f1)"
      ) 9>"$base/git.lock"
      echo "ACCEPTED $key"
    else
      echo "UNVERIFIED $key; evidence retained, move to other distinct candidates"
      faildir="$(find "$work" -type f -path "*/$key/verdict.json" -print -quit)"
      if [[ -n "$faildir" ]]; then
        faildir="$(dirname "$faildir")"
        dest="$(mktemp -d "$persist/failed.$key.XXXXXXXX")"
        for f in check.log lint.log verdict.json; do [[ ! -f "$faildir/$f" ]] || cp "$faildir/$f" "$dest/"; done
      fi
    fi
  done
}
groups=(odd4_delivery422312 odd4_delivery422313 odd4_delivery422314)
worker "$work" "${groups[@]}"
echo "C4 42231 REMAINING BATCH FINISHED"
