#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD^)" = "948bd5bba3075bb5be322e8700dcd9f016a1f024"
test "$(git diff --name-only 948bd5bba3075bb5be322e8700dcd9f016a1f024 HEAD)" = "q7-422321.sh"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/422321-remaining.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
# Reuse only the existing exact C4 warm workspace.
shopt -s nullglob
candidates=(/tmp/q7-c4-42231.*/work/FC /tmp/q7-c4-42242-warm.*/FC)
(( ${#candidates[@]} == 1 )) || { echo 'STOP no unique existing warm FC'; exit 3; }
work="$(dirname "${candidates[0]}")"
fc="$work/FC"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152 || { echo 'STOP disk reserve'; exit 5; }
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -gt 10485760 || { echo 'STOP RAM reserve'; exit 5; }
base="$(mktemp -d /tmp/q7-c4-422321.XXXXXXXX)"
pkg="$base/pkg"; mkdir "$pkg"
pin=7d923865ba31ab4b2c13bf9c09027958fac3e0a2
if ! git cat-file -e "$pin^{commit}"; then git fetch --no-tags origin "$pin"; fi
git cat-file -e "$pin^{commit}"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,hashlib,json,subprocess
p=pathlib.Path(sys.argv[1]);pin="7d923865ba31ab4b2c13bf9c09027958fac3e0a2"
show=lambda path:subprocess.check_output(["git","show",pin+":checkpoints/q7-odd-42232/"+path])
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=show("SHA256SUMS")
assert sha(manifest)=="1398c6e89caedeb2ea288d718cb381718d995527aaf9c9db5633fea2e9915460"
pins={f:h for h,f in (x.split() for x in manifest.decode().splitlines())}
cs=show("cases.json");assert sha(cs)==pins["cases.json"]
m=show("manifest.json");assert sha(m)==pins["manifest.json"]
cases=json.loads(cs);m=json.loads(m)
selected=[["422321",3,"18b10043516777512ce3ce060d0c9fb50aab14e986575bd28cda61325f67e8c0","0d5bcd7b6176026c3ed3d5e3ffd32fc24a79f51002fc3b45ed6c586919c86aaf"],["4223211",0,"60fc62c6a84562a32fcf33759bba9c1e093bfda97067d680a9e817416490bc11","f9ade7f41fd7d0cab11ac19e2aa8fe74e147fc18b3e0ac0e1034f12cb704f177"],["4223212",0,"a21c184b7748e45565edf2e083f08ece73f0e8f717ea1d71a739c0c0ce034866","eb9a6da583eb56f78b6f093e7e7db7947324e83b8f38ae647d912bbea70fffda"],["4223213",0,"a43381afe90e648b3d5c5c88f2dffaa946fe9e6100a00342dde7c294d12c924a","9e932e8ce34cbfbd79f22f6d163ae33d1fd447f630bc9adf7bd8abedab355411"]]
assert len(m)==1166 and len(cases)==1166
files={f for f in pins if "/" not in f}
for k,n,h,chain in selected:
 c=cases["odd4_delivery"+k]
 assert c["sha256"]==h==pins[c["file"]]==m[k]["sha256"] and c["subgoals"]==n
 ch=hashlib.sha256(bytes.fromhex(pins[c["inputs"][0]])+bytes.fromhex(pins[c["inputs"][1]])).digest()
 for f in [*c["inputs"][2:],c["file"]]:ch=hashlib.sha256(ch+bytes.fromhex(pins[f])).digest()
 assert ch.hex()==chain
 files.update([c["file"],*c["inputs"]])
 print("EXACT",k,h,chain)
for f in sorted(files):
 b=show(f); assert sha(b)==pins[f],f
 t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
(p/"SHA256SUMS").write_text("".join(pins[f]+"  "+f+"\n" for f in sorted(files)))
PY
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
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
clean_generated "$work"
(cd "$work/FC"; python3 -B "$pkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo '422321 WARM FC READY'
worker "$work" odd4_delivery422321 odd4_delivery4223211 odd4_delivery4223212 odd4_delivery4223213
echo '422321 CHECK FINISHED'
