#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD^)" = "ec0307dcfbefb2e91327a8031bef5adcca21a02c"
test "$(git diff --name-only ec0307dcfbefb2e91327a8031bef5adcca21a02c HEAD)" = "q7-42241211.sh"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/42241211-remaining.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
# Reuse only the existing exact C4 warm workspace.
shopt -s nullglob
candidates=(/tmp/q7-c4-42231.*/work/FC /tmp/q7-c4-42242-warm.*/FC)
if (( ${#candidates[@]} == 1 )); then
 work="$(dirname "${candidates[0]}")"
elif (( ${#candidates[@]} == 0 )); then
 cache="$persist/FC-pinned.tar.zst"
 test -s "$cache" && test -s "$cache.sha256" || { echo 'STOP persistent warm cache absent'; exit 4; }
 (cd "$persist"; sha256sum -c FC-pinned.tar.zst.sha256)
 test "$(df -Pk /tmp | awk 'END{print $4}')" -gt 10485760 || { echo 'STOP disk reserve for exact FC restore'; exit 5; }
 work="$(mktemp -d /tmp/q7-c4-42242-warm.XXXXXXXX)"
 tar --zstd -xf "$cache" -C "$work"
 test -z "$(git -C "$work/FC" status --porcelain)"
 echo 'Restored verified persistent pinned FC archive'
else
 echo 'STOP ambiguous warm FC'; exit 3
fi
fc="$work/FC"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152 || { echo 'STOP disk reserve'; exit 5; }
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -gt 10485760 || { echo 'STOP RAM reserve'; exit 5; }
base="$(mktemp -d /tmp/q7-c4-42241211.XXXXXXXX)"
pkg="$base/pkg"; mkdir "$pkg"
pin=7d923865ba31ab4b2c13bf9c09027958fac3e0a2
if ! git cat-file -e "$pin^{commit}"; then git fetch --no-tags origin "$pin"; fi
git cat-file -e "$pin^{commit}"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,hashlib,json,subprocess
p=pathlib.Path(sys.argv[1]);pin="7d923865ba31ab4b2c13bf9c09027958fac3e0a2"
show=lambda path:subprocess.check_output(["git","show",pin+":checkpoints/q7-odd-422412/"+path])
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=show("SHA256SUMS")
assert sha(manifest)=="75b01dfcfdd31dd3129b2ea69940f5484ee0afccceb30a5b4a4ae4feecb1bd8a"
pins={f:h for h,f in (x.split() for x in manifest.decode().splitlines())}
cs=show("cases.json");assert sha(cs)==pins["cases.json"]
m=show("manifest.json");assert sha(m)==pins["manifest.json"]
cases=json.loads(cs);m=json.loads(m)
selected=[["42241211",2,"8949d1d34df66b56f3242632fbca3673255b938d3a26391df15ef87d5373cd8b","c602c4323a9920f00b34ea7c29aee02f8c0b91ef29add031ddfcd6bdb1893190"],["422412111",2,"fe1e6883650de55572dd65d604aa283b6e0f0ccd0fa8a277bbf786c122124008","7cfe568fd3aed04752732f85d99b9226523d3629ba0ffc428ffd66df8bbddf59"],["4224121111",3,"e81488867b1498930d3aafd37215872faac5c7da0f1b9b53018e247a8e56a29c","dcc0e40da14fdc31ccba3438753e0af3130045a13777f326f96def1cdfd82574"],["42241211111",2,"4312a9668729fbf3423c3413620c8149ee400458254e489cb30796a4a89f4b6d","2390f2fd390e4eb31e046220667499b7f91fd1c95a3848e500210539370255ba"],["422412111111",0,"091064f39680e6044ab3680c3ad95f4953152c429c0b5d9689a7d11aa8ef3bd3","2e0e4cfa69987bd6025eae5e3b8c39c8f45e76dff18cb5db91d18dbc7f03b1f0"],["422412111112",0,"9874f2515de0a41602c8c5b457c83b59a95a65bc03381f74a229a604b48d8806","a620a9ba378867c9d303d424de0db2f747aad000e564793feec3bf9d7b1ea529"],["42241211112",0,"156b9f89034e5c446bb5eb89e68d4d9ad14b550f5c8193fb33f88559370fafb6","0ae833a131205deda2ad154da59a065c4dac14c23765623305db6e4179223007"],["42241211113",0,"0578fd38861286b0e62b4b6af4f2e7655787b2e146c6ffd556f57dfc5f95112d","77c7d23baf178365ae1c4b1dbf684dcc50f0a4ba2ae4f2fcb67f96b986c4179e"],["4224121112",0,"c1ba8d858ec282cab0a65251f9e7ce814a3fe033385c4444a6722fd22fc3d1d4","dfcd3f0002c26de4f35ca06cac8eee7cc12f43998550776cb6d2fca472601acb"],["422412112",0,"3dd89ca3e4de91d8d14a4a96b412abfc478dff4d4928fa655d2aa988b02942ed","73f5b775e686066cb470eaa64fa60971ec5636093c19f0541e8adc44c2741602"]]
assert len(m)==1044 and len(cases)==1044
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

# Transport-only replacement: copy a previously verified, clean exact OMA object checkout.
source_tree=''
for x in "$persist/OMA26b4-pinned" "$work"/result.*/oma; do
 [[ -d "$x/.git" ]] || continue
 [[ "$(git -C "$x" rev-parse HEAD 2>/dev/null || true)" == 26b4f6bc54ca49aa93a9f51111849daac01d9519 ]] || continue
 [[ -z "$(git -C "$x" status --porcelain)" ]] || continue
 if python3 -I - "$x" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]); lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Pinned 15 OMA objects exact",p)
PY
 then source_tree="$x"; break; fi
done
if [[ -z "$source_tree" ]]; then
 # Only one exact public OMA pin setup for the whole 20-node subtree.
 source_tree="$base/oma"
 git init -q "$source_tree"
 git -C "$source_tree" remote add origin https://github.com/lefttosolve2/open-math-agents.git
 for delay in 0 30 60 120; do
  sleep "$delay"
  if timeout 100 git -C "$source_tree" fetch --no-tags --filter=blob:none --depth=1 origin 26b4f6bc54ca49aa93a9f51111849daac01d9519; then break; fi
 done
 git -C "$source_tree" cat-file -e '26b4f6bc54ca49aa93a9f51111849daac01d9519^{commit}'
 (cd "$source_tree"; python3 -B "$pkg/fetch-inputs.py")
 (cd "$source_tree"; cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin)
 git -C "$source_tree" checkout -q --detach 26b4f6bc54ca49aa93a9f51111849daac01d9519
fi
# Verify exact public OMA files again independently before any check.
test "$(git -C "$source_tree" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
test -z "$(git -C "$source_tree" status --porcelain)"
python3 -I - "$source_tree" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]);lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Exact pinned 15 public OMA files verified")
PY
if [[ ! -e "$persist/OMA26b4-pinned" ]]; then
 cp -a "$source_tree" "$persist/OMA26b4-pinned"
 test "$(git -C "$persist/OMA26b4-pinned" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
 test -z "$(git -C "$persist/OMA26b4-pinned" status --porcelain)"
 source_tree="$persist/OMA26b4-pinned"
 python3 -I - "$source_tree" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]);lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Persistent exact OMA copy readback passed")
PY
fi
echo "LOCAL OMA TRANSPORT $source_tree"
local_check() (
  set -euo pipefail
  export OMA_FC="$work/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
  unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
  unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
  local out mode
  out="$(mktemp -d "$work/result.XXXXXXXX")"
  mode=check
  (cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test -z "$(git -C "$OMA_FC" status --porcelain)"
  (cd "$OMA_FC"; sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
  )
  lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
  cd "$out"
one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}
  one "$1"
)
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
    if ! python3 -I - "$pkg" "$evidence" "$key" <<'Q7GATE'
import pathlib,json,sys,hashlib
p,e,k=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3]
c=json.loads((p/"cases.json").read_text())
for i in range(1,c[k]["subgoals"]+1):
 ch=k+str(i);d=e/ch;v=json.loads((d/"verdict.json").read_text());lin=json.loads((d/"tests/lineage.json").read_text())
 assert v["ok"] and v["verdict"]=="accepted" and v["problem"]==c[ch]["target"] and v["file"]==c[ch]["file"]
 assert lin["sha256"]==c[ch]["sha256"] and lin["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
 assert "OMA guard: ok" in v["log"]
 for row in (d/"checked.sha256").read_text().splitlines():
  h,f=row.split("  ");assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h
Q7GATE
    then echo "HOLD $key: exact child verdict absent";continue;fi
    clean_generated "$work" || return 3
    if (( $(df -Pk "$work" | awk 'END{print $4}') < 2097152 )); then echo "STOP: less than 2GiB free"; return 5; fi
    echo "BEGIN $key $(date -u)"
    local_check "$key" &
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
echo '42241211 WARM FC READY'
worker "$work" odd4_delivery422412111111 odd4_delivery422412111112 odd4_delivery42241211111 odd4_delivery42241211112 odd4_delivery42241211113 odd4_delivery4224121111 odd4_delivery4224121112 odd4_delivery422412111 odd4_delivery422412112 odd4_delivery42241211
python3 -I - "$evidence" <<'Q7SEAL'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1])
rows=[["42241211",2,"8949d1d34df66b56f3242632fbca3673255b938d3a26391df15ef87d5373cd8b","c602c4323a9920f00b34ea7c29aee02f8c0b91ef29add031ddfcd6bdb1893190"],["422412111",2,"fe1e6883650de55572dd65d604aa283b6e0f0ccd0fa8a277bbf786c122124008","7cfe568fd3aed04752732f85d99b9226523d3629ba0ffc428ffd66df8bbddf59"],["4224121111",3,"e81488867b1498930d3aafd37215872faac5c7da0f1b9b53018e247a8e56a29c","dcc0e40da14fdc31ccba3438753e0af3130045a13777f326f96def1cdfd82574"],["42241211111",2,"4312a9668729fbf3423c3413620c8149ee400458254e489cb30796a4a89f4b6d","2390f2fd390e4eb31e046220667499b7f91fd1c95a3848e500210539370255ba"],["422412111111",0,"091064f39680e6044ab3680c3ad95f4953152c429c0b5d9689a7d11aa8ef3bd3","2e0e4cfa69987bd6025eae5e3b8c39c8f45e76dff18cb5db91d18dbc7f03b1f0"],["422412111112",0,"9874f2515de0a41602c8c5b457c83b59a95a65bc03381f74a229a604b48d8806","a620a9ba378867c9d303d424de0db2f747aad000e564793feec3bf9d7b1ea529"],["42241211112",0,"156b9f89034e5c446bb5eb89e68d4d9ad14b550f5c8193fb33f88559370fafb6","0ae833a131205deda2ad154da59a065c4dac14c23765623305db6e4179223007"],["42241211113",0,"0578fd38861286b0e62b4b6af4f2e7655787b2e146c6ffd556f57dfc5f95112d","77c7d23baf178365ae1c4b1dbf684dcc50f0a4ba2ae4f2fcb67f96b986c4179e"],["4224121112",0,"c1ba8d858ec282cab0a65251f9e7ce814a3fe033385c4444a6722fd22fc3d1d4","dfcd3f0002c26de4f35ca06cac8eee7cc12f43998550776cb6d2fca472601acb"],["422412112",0,"3dd89ca3e4de91d8d14a4a96b412abfc478dff4d4928fa655d2aa988b02942ed","73f5b775e686066cb470eaa64fa60971ec5636093c19f0541e8adc44c2741602"]]
for k,n,h,ch in rows:
 d=p/("odd4_delivery"+k);v=json.loads((d/"verdict.json").read_text());l=json.loads((d/"tests/lineage.json").read_text())
 assert v["ok"] and v["verdict"]=="accepted" and l["sha256"]==h and l["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
 for row in (d/"checked.sha256").read_text().splitlines():
  digest,f=row.split("  ");assert hashlib.sha256((d/f).read_bytes()).hexdigest()==digest
print("WHOLE_42241211_ACTUAL_10_OF_10")
Q7SEAL
