#!/usr/bin/env bash
# Separate C4 Codespace, using pinned checker and bounded worker memory.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
pkg="$repo/checkpoints/q7-terminal"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
base="$(mktemp -d /tmp/q7-c4.XXXXXXXX)"
echo "C4 NATIVE WORK $base"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 GIT_TERMINAL_PROMPT=0
exec > >(tee -a "$base/runner.log") 2>&1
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
expect={"odd4_delivery422":"45fd8a1fee36117adc4984cc5316cee7c33fbfa17b307da5847c8888263821e2","odd4_delivery4224":"bdb95dd0768be48bf61498bbf440d0493a689641d40f1321c514ae2ee189b67b","odd4_delivery42242":"44186fc247de7d955e68a0a1fb5db88ee3195e9b0153602542267a138c474361","odd4_delivery4221":"138e7d65c3471ae4a1eab1e96e2820ada55e002db0cf39d3d6604cc29777b292","odd4_delivery4222":"7611fc7af036d51a7d8a83689697960100355f9330404bdf3deecfbb62375f7c","odd4_delivery4223":"aecc3dacb8255d05a9643c4140e0ac307cd417681fb8fca2d29536fe4b5d814f","odd4_delivery42241":"e3e1b1546c273349463f0bf17c40d9529643cbf2f71c3bbb7d41e1d11e931e1b","odd4_delivery421113443":"bc8ee4d4c6a6aef2342b51de27e42ce67d3d6beafb4000599550cbd359c448f8","odd4_delivery421113444":"70a2708df4b503cf443ecb0760e62d2ef5654f310bb57a889f527a630d55fa3c","odd4_delivery4211134414":"e91a22483f4e5797a13ecc761d7041034bcd019b60e92a3298ebfb6debf53098","odd4_delivery421113442":"193f4941261fbe4c85799e8590a08d5ac6458180961c4598a870ccd601ec5ec4"}
for key,h in expect.items():
    x=cases[key]; assert x["sha256"]==h,key
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==h,key
print("Exact C4 candidate hashes verified:",len(expect))
PY
work="$base/a"
mkdir -p "$work"
bash "$pkg/check-leaves.sh" probe "$work"
bash "$pkg/check-leaves.sh" warm "$work"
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
      continue
    fi
    clean_generated "$work" || return 3
    if (( $(df -Pk "$work" | awk 'END{print $4}') < 2097152 )); then echo "STOP: less than 2GiB free"; return 5; fi
    echo "BEGIN $key $(date -u)"
    if GROUP="$key" bash "$pkg/check-leaves.sh" check "$work"; then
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
        git -C "$repo" push origin "HEAD:$branch"
      ) 9>"$base/git.lock"
      echo "ACCEPTED $key"
    else
      echo "UNVERIFIED $key; evidence retained, move to other distinct candidates"
    fi
  done
}
a=(odd4_delivery422 odd4_delivery4224 odd4_delivery42242 odd4_delivery4221 odd4_delivery4222 odd4_delivery4223 odd4_delivery42241)
b=(odd4_delivery421113443 odd4_delivery421113444 odd4_delivery4211134414 odd4_delivery421113442)
ram=$(awk '/MemTotal:/ {print $2}' /proc/meminfo)
if (( ram >= 28000000 && $(nproc) >= 4 )); then
  mkdir -p "$base/b"
  cp -a --reflink=auto "$work/FC" "$base/b/FC"
  (cd "$base/b/FC" && lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
  echo "TWO WORKERS"
  worker "$work" "${a[@]}" > >(tee "$base/a.log") 2>&1 & p1=$!
  worker "$base/b" "${b[@]}" > >(tee "$base/b.log") 2>&1 & p2=$!
  rc=0; wait "$p1" || rc=$?; wait "$p2" || rc=$?
  exit "$rc"
else
  echo "ONE WORKER: memory below 28GB"
  worker "$work" "${a[@]}" "${b[@]}"
fi
echo "C4 BATCH FINISHED"
