#!/usr/bin/env bash
# Separate C4 Codespace, using pinned checker and bounded worker memory.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
pkg="$repo/checkpoints/q7-terminal"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test -z "$(git status --porcelain)"
# The prior session lost /tmp. Integrate only the exact checkpoint already reviewed.
git fetch --no-tags origin checkpoint/q7-local-c4-c6-380ce65
git merge --no-edit 27a7e6e2d9182b3b7b9a4ac4223626a5532060f7
git push origin HEAD:"$branch"
base="$(mktemp -d /tmp/q7-c4.XXXXXXXX)"
persist=/workspaces/q7-c4-persistent
mkdir -p "$persist"
cache="$persist/FC-pinned.tar.zst"
echo "C4 NATIVE WORK $base"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 GIT_TERMINAL_PROMPT=0
exec > >(tee -a "$persist/runner.log" "$base/runner.log") 2>&1
date -u
git rev-parse HEAD
df -h "$base"
free -h
if ! command -v elan >/dev/null; then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$base/elan.tar.gz"
  tar -xzf "$base/elan.tar.gz" -C "$base" elan-init
  "$base/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install leanprover/lean4:v4.33.1
elan default leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
python3 - "$pkg" <<'PY'
import hashlib,json,sys,pathlib
p=pathlib.Path(sys.argv[1]); cases=json.load(open(p/"cases.json"))
expect={"odd4_delivery421113443":"bc8ee4d4c6a6aef2342b51de27e42ce67d3d6beafb4000599550cbd359c448f8","odd4_delivery421113444":"70a2708df4b503cf443ecb0760e62d2ef5654f310bb57a889f527a630d55fa3c","odd4_delivery4211134414":"e91a22483f4e5797a13ecc761d7041034bcd019b60e92a3298ebfb6debf53098","odd4_delivery421113442":"193f4941261fbe4c85799e8590a08d5ac6458180961c4598a870ccd601ec5ec4","odd4_delivery42211":"9b842b0914f06f7cba7d3c9ba6a2d14cdfb809cddfbeb3ca4b3e2d1d8a49a90c","odd4_delivery422111":"6d5f2b5b87585c3e64ece95c146a6756ab5763a62b72643abba7f72b9f1465b6","odd4_delivery422112":"6c41f9aa2a0f7273b1458e29f54634a74c6afd4d799ab6844484dbf9500eb8d8","odd4_delivery42212":"4e1d770d46c90b260efefc9376b72a5f1dc40792b395b6effd206f636b3c29ad","odd4_delivery422121":"c3af366601cc30f44d8a0ae4c921053c9ed59659919e9198091a490532320f5f","odd4_delivery422122":"91e7af01b3d47ad497b601188431cee19e90b47714b85f68511cc9a7bdbbbdfc","odd4_delivery422123":"88ce9627875b79a3dca8aa6a9ce31472eda04254999528a7343a307cc6cc5ede","odd4_delivery42231":"d5b3f404305125b0cf2b3b269c45c45110a456f6ff9eafa3d74ef84a2156fc49","odd4_delivery422311":"aa82f62500d4444ed7aeebf5890db4c910e0dae85dc226432e063ad1254d608a","odd4_delivery422312":"948f597ccf55ce5435742d86f1c12502cdf85ec3bf09d5c5587dc32af730eaf1","odd4_delivery422313":"3ccb3a5fd332b2209eee0448245946518b1f82ea56b8cf9eda9529b0be46894b","odd4_delivery422314":"b49a18255ac10de67df3db6023b49a7fa8f8375a218a0664c6d513d76f7b99fe"}
for key,h in expect.items():
    x=cases[key]; assert x["sha256"]==h,key
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==h,key
print("Exact C4 candidate hashes verified:",len(expect))
PY
work="$base/a"
mkdir -p "$work"
if [[ -s "$cache" && -s "$cache.sha256" ]]; then
  (cd "$persist" && sha256sum -c FC-pinned.tar.zst.sha256)
  tar --zstd -xf "$cache" -C "$work"
  test "$(git -C "$work/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test -z "$(git -C "$work/FC" status --porcelain)"
  (cd "$work/FC" && python3 -B "$pkg/pins.py" && lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
else
  bash "$pkg/check-leaves.sh" probe "$work"
  bash "$pkg/check-leaves.sh" warm "$work"
  # Preserve a compressed copy across Stops; bounded to 6 GiB.
  if command -v zstd >/dev/null && (( $(df -Pk "$persist" | awk 'END{print $4}') > 8388608 )); then
    tmpcache="$(mktemp "$persist/FC-pinned.partial.XXXXXXXX")"
    if (ulimit -f 6291456; tar -I 'zstd -1 -T2' -cf "$tmpcache" -C "$work" FC); then
      mv "$tmpcache" "$cache"
      (cd "$persist" && sha256sum FC-pinned.tar.zst > FC-pinned.tar.zst.sha256)
      echo 'Durable pinned FC cache saved'
    else
      echo 'Cache archive did not fit; keeping original native cache'
      rm -f -- "$tmpcache"
    fi
  fi
fi
echo "C4 warm cache ready"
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
groups=(odd4_delivery421113443 odd4_delivery421113444 odd4_delivery4211134414 odd4_delivery421113442 odd4_delivery42211 odd4_delivery422111 odd4_delivery422112 odd4_delivery42212 odd4_delivery422121 odd4_delivery422122 odd4_delivery422123 odd4_delivery42231 odd4_delivery422311 odd4_delivery422312 odd4_delivery422313 odd4_delivery422314)
echo "C4 resume: four interrupted 421 candidates and twelve verified new 422 sources"
worker "$work" "${groups[@]}"
echo "C4 BATCH FINISHED"
