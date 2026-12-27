#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD^)" = "d0fd1baa3b6b3074408692bb75400389070e1e93"
test "$(git diff --name-only d0fd1baa3b6b3074408692bb75400389070e1e93 HEAD)" = "q7-42242-recover.sh"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/42242-remaining.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
# Preserve only the three exact public failed-check files from preceding 422314.
shopt -s nullglob
failed=("$persist"/failed.odd4_delivery422314.*)
(( ${#failed[@]} == 1 )) || { echo 'STOP ambiguous 422314 failure path'; exit 3; }
fd="$repo/checkpoints/q7-derived/codespace-c4-failed/odd4_delivery422314"
if [[ -e "$fd" ]]; then test -d "$fd" && test -z "$(find "$fd" -mindepth 1 -maxdepth 1 -print -quit)"; fi
mkdir -p "$fd"
for f in check.log lint.log verdict.json; do test -s "${failed[0]}/$f"; done
python3 -I - "${failed[0]}" "$fd" <<'PY'
import pathlib,sys,json,re,shutil,subprocess
src,dst=map(pathlib.Path,sys.argv[1:])
v=json.loads((src/'verdict.json').read_bytes())
assert v.get('ok') is True and v.get('verdict')=='rejected' and v.get('reason')=='timeout: over 30 minutes'
case=json.loads(subprocess.check_output(['git','show','f36412c5a8a97957d014da20e80bc5e99809e87f:checkpoints/q7-terminal/cases.json']))['odd4_delivery422314']
assert v['problem']==case['target'] and v['file']==case['file'],v['problem']
for f in ('check.log','lint.log','verdict.json'):
 b=(src/f).read_bytes()
 assert not re.search(rb'(?:ghp_[A-Za-z0-9]{25,}|github_pat_[A-Za-z0-9_]{25,}|hf_[A-Za-z0-9]{25,}|sk-[A-Za-z0-9]{25,})',b),f
 shutil.copy2(src/f,dst/f)
print("422314 EXACT FAILURE",v.get('verdict'),v.get('reason'),v.get('log','')[-1200:])
PY
(cd "$fd"; sha256sum check.log lint.log verdict.json > failed.sha256; sha256sum -c failed.sha256)
git add -- "$fd"
git commit -m "Preserve exact C4 422314 failed checker evidence [skip ci]"
for delay in 0 15 30 60; do sleep "$delay"; if git push origin "HEAD:$branch"; then break; fi; done
test "$(git rev-parse HEAD)" = "$(git ls-remote origin "refs/heads/$branch" | cut -f1)"
echo '422314 FAILURE PUBLISHED'
# Reuse existing warmed workspace or restore prior checksummed FC archive; no cold build.
candidates=(/tmp/q7-c4-42231.*/work/FC)
if (( ${#candidates[@]} == 1 )); then
 work="$(dirname "${candidates[0]}")"
elif (( ${#candidates[@]} == 0 )); then
 cache="$persist/FC-pinned.tar.zst"
 test -s "$cache" && test -s "$cache.sha256" || { echo 'STOP persistent warm cache absent'; exit 4; }
 (cd "$persist"; sha256sum -c FC-pinned.tar.zst.sha256)
 test "$(df -Pk /tmp | awk 'END{print $4}')" -gt 10485760 || { echo 'STOP free disk below 10GiB'; exit 5; }
 work="$(mktemp -d /tmp/q7-c4-42242-warm.XXXXXXXX)"
 tar --zstd -xf "$cache" -C "$work"
 test -z "$(git -C "$work/FC" status --porcelain)"
 echo 'Restored verified persistent pinned FC archive'
else
 echo 'STOP ambiguous existing warm work'; exit 3
fi
fc="$work/FC"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152 || { echo 'STOP disk reserve'; exit 5; }
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -gt 10485760 || { echo 'STOP RAM reserve'; exit 5; }
base="$(mktemp -d /tmp/q7-c4-42242.XXXXXXXX)"
pkg="$base/pkg";mkdir "$pkg"
git cat-file -e f36412c5a8a97957d014da20e80bc5e99809e87f^{commit}
python3 -I - "$pkg" <<'PY'
import pathlib,sys,hashlib,json,subprocess
p=pathlib.Path(sys.argv[1]);pin="f36412c5a8a97957d014da20e80bc5e99809e87f"
show=lambda path:subprocess.check_output(["git","show",pin+":checkpoints/q7-terminal/"+path])
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=show("SHA256SUMS")
assert sha(manifest)=="cdb4531a6f1ffaa903a0aad8fac6ed7a5e2b7228411383f61c3818dcdcbb54ed"
pins={f:h for h,f in (x.split() for x in manifest.decode().splitlines())}
cases=show("cases.json")
assert sha(cases)=="eaaccb2654e6c3a9b3b023a12fca835b684b09f51ef678450715d3a88259d1d6"
c=json.loads(cases)["odd4_delivery42242"]
assert c["sha256"]=="28574607b36823de36319f14b5a5ec1d5a9ac932a793a479bc76cdd84202416a" and c["subgoals"]==0,c
chain=hashlib.sha256(bytes.fromhex(pins[c["inputs"][0]])+bytes.fromhex(pins[c["inputs"][1]])).digest()
for f in [*c["inputs"][2:],c["file"]]:chain=hashlib.sha256(chain+bytes.fromhex(pins[f])).digest()
assert chain.hex()=="3f78af6cf7a134be63a775cd0126223938239da1e7c3eb239c1b00b2fede0df0"
files={f for f in pins if "/" not in f}
files.update([c["file"],*c["inputs"]])
for f in sorted(files):
    b=show(f);assert sha(b)==pins[f],f
    t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
(p/"SHA256SUMS").write_text("".join(pins[f]+"  "+f+"\n" for f in sorted(files)))
print("EXACT 42242 SOURCE AND ANCESTORS",c["sha256"],len(c["inputs"]),chain.hex())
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
echo '42242 WARM FC READY'
worker "$work" odd4_delivery42242
echo '42242 CHECK FINISHED'
