#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD)" = "e19578b3f449ee437f63ae585bd115e65dc3dde5"
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/$branch | cut -f1)"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/42241214-resume-remaining.log") 2>&1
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
base="$(mktemp -d /tmp/q7-c4-42241214.XXXXXXXX)"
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
selected=[["42241214",2,"121e8e9337da84bebb06cd60f91b68d185b5aca42ec71358e9915a2e44dc4c65","3a5afd4a121a2b603dbd464d7893cbe47af072ba6af4fe652225b118508e37ab"],["422412141",2,"b35763945ca3d8b125a04c80dbec1fae4d147fda6354fea47cb554b7a0d1b1bb","46cd32387ac008e514f1032622f6162f901bcff03490625c8bbc9b11f671a99a"],["4224121411",4,"6d7fccab5572c7b417866ce99858132908539f84449d6a5d9a77907f21c92a58","35afef723554d4851aba9a42d621fe4a6f1fd59289c8bc4cb60e14ddb19e1f34"],["42241214111",3,"12ac96a30b68f2476d00cac9240117fa653f6a293679a9970a2fd0f8df0d6155","3311f432f30bc7ffe8aa2fc7a07adf3232f4e9864d13ab701e0b75e6dcf883ca"],["422412141111",3,"eb67aa766fc64acfc5ea8d4da2f1ea093f2aeea05f56189977dce6868c23a162","3b2a2fb21b0d3fbf15d89a5af25ff8a28e62d0bd72861d06c3a92166a20d0d4a"],["4224121411111",0,"5b44979b3cf694cb012b5614acb04b2f339966a64aa8ca14ce005f1c829b97af","804a2b20cccae5787d1eac05ca032270da83b94a577848e6c5ed3f8ad34bce15"],["4224121411112",3,"547e8e04a8e6be4d76c80b06daf7c0314af7fcdfdd42924fe2ca2a5e0a2adcaa","0d7aec18e35d9bf0e15c82555c7080f132124db4ed65078fb4f969e52f5069ac"],["42241214111121",0,"d232ef824be78a73d2d7a91f782a225a9a75c2ce723782f3d126353e1cd8607a","9ad8572ed6339c0d774d7c66a6334e4b5ff6574c0759b08df5866fb18f12cf04"],["42241214111122",4,"0ba09b754bb8ae85d7250ec9197417068cd867460a3dda80492adf187592336c","ea2a2b9ef68fc9cc9aef2102c9574ae00d0045168351ac1f3e61abc6661ff434"],["422412141111221",0,"54ae10a7c684ed9c5467695f8a7f59bd4f4e5c8eb94b4e501b640e3c63ff82d0","766e866b135bbfd3ff292594b38cc3dd27853d36809883cadd35a2d320205572"],["422412141111222",0,"d63485338e3a97a2698fb58fe007484a67afb4c5d33f714fb5470f08cca2fc38","0633cb768369ca7270548f3b5f3782bed0cb371cbb4f81266d8493ec18e2de5b"],["422412141111223",0,"81802f01359f36cfd17de2329aef21ac3981d3280c87098df3a1fb8f06d14c82","386253c77d617d188e4516e95b12a6390f729025b4b63e0799c0e889b9a0b2ce"],["422412141111224",0,"698d50d6b18adb5ab377a07c67f3fdaa53cd364786e06148929722bbfa38d507","a67025697fd46470197cb6f9971b302011f7140f3822b41fe637a707e1360577"],["42241214111123",0,"0daacc03ccb0648b69abc982c672500dc94df5872eb66933e29d048229716b65","1eae37ad5ed8643afa3860503d68e4ca3ad72a05ad05e2b1dc610aba12556af1"],["4224121411113",0,"eacdac712f54263175d9f0f7d0e95bb68a73b289fd769f5b6a983c819fcb2d19","89cad70567e8da3a1ed87994c4649c1f1dd892aa18f50601479a3856c6a30068"],["422412141112",0,"2882a65685590b5a45524f56f5a8338a105627741782b44dbaf37175a4fa1d70","4c17ae586709d8f6cadd38f8536f7bb92243bbe8e8bb736fd373efa3698e0b56"],["422412141113",0,"5c78bd879d45c4b33f49e248ea0dacea4c7c78b66a8d97f74d32b5e2ea8980e5","891200743d57db281b3e14019e9a670db00d4e4d3fa7cc020707aa457d9f715b"],["42241214112",0,"b1a93acef1d68c6d5d28980ac6c34e9e5ebfbedf462b55d2e87b945b6027d3b8","95abc6c01029d072310d5a8e2b02fc93f2c041bbc4f5acf4e2254a2d47b1fd90"],["42241214113",3,"4558bfb976f14a70c71f565f97c4d867e538cabb60a7418b5b5248312e50c8c5","e66dec66fb77802e4d28d43f4065c1942929ce1b784f846505a6a927b7b4e50b"],["422412141131",0,"701824bd709952a033aef4d9c7e36f2a54589d39124338a81eb09acd86a97a03","7d584a8c5dfb20f22acbac01f89b299edd1d18b47f60064a1733b31efb543970"],["422412141132",0,"8d4f7ff73a7d9517cce66bc8f805b8d76bc73a4dd975a06b3199e7aad243608c","6231b1add5f76fa08cac30435ec3f660a33e7f08c980bef1e3e421703db0fdee"],["422412141133",0,"bec4b0192162f84080c4915fb671b38e5a3df96aa8c62ac3b7d03f5064502015","1d53b5e6bd8f24cd400134d91564be9eb0462cff2ca67236170a30262c8ed6f6"],["42241214114",0,"32bffb7004bc65b34b4c8b615d30149cc8d82af4f02022cd8a4ff651ec4013af","b71d72cc85fe8b46d2dcaa7bfd6bda1d6cef3639fa1c5cccb2803468708c3a29"],["4224121412",0,"456a8ec530c737965dcd7b2a146744a3b416b708b51fbb94fc4626103501c984","deb213ac72b09d83d8233c46f222f8ff6b3c223d4f86fd8f1bb18b3b9ca2578b"],["422412142",0,"5991b3995a6c9adbfd3b6b7cf11fdec16b3ee66209e89c047d5829752f303663","a9ea10475d927386c5f6be30d87b6215acd4cfcc90ae0da126c8bb91c6fa01b2"]]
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
if [[ -z "$source_tree" ]]; then echo 'STOP exact persistent OMA cache absent; no cold network fetch';exit 4;fi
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
verify_receipts() { python3 -I - "$pkg" "$evidence" "$1" <<'Q7V'
import pathlib,json,sys,hashlib,re
p,e,k=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3]
cases=json.loads((p/"cases.json").read_text())
pins={f:h for h,f in (x.split() for x in (p/"SHA256SUMS").read_text().splitlines())}
def verified(ch):
 c=cases[ch];d=e/ch
 v=json.loads((d/"verdict.json").read_text());t=json.loads((d/"tests/lint.json").read_text());lin=json.loads((d/"tests/lineage.json").read_text())
 assert v["ok"] and v["verdict"]=="accepted" and v["problem"]==c["target"]+(".R1" if c["subgoals"] else "") and v["file"]==c["file"]
 assert all(v.get(a)==t.get(a) for a in ("file","theorem","imports","target","hypotheses","prerequisite","type","polarity"))
 assert lin["sha256"]==c["sha256"]==pins[c["file"]] and lin["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
 assert "OMA guard: ok" in v["log"]
 m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"])
 assert m and set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}
 actual=re.findall(r"Proposed ancestor (\S+) ([0-9a-f]{64})",(d/"lint.log").read_text())
 assert actual==[(pathlib.Path(f).name,pins[f]) for f in c["inputs"]]
 for row in (d/"checked.sha256").read_text().splitlines():
  h,f=row.split("  ");assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h
 return True
if k=="SEAL":
 for ch in ("odd4_delivery42241214","odd4_delivery422412141","odd4_delivery4224121411","odd4_delivery42241214111","odd4_delivery422412141111","odd4_delivery4224121411111","odd4_delivery4224121411112","odd4_delivery42241214111121","odd4_delivery42241214111122","odd4_delivery422412141111221","odd4_delivery422412141111222","odd4_delivery422412141111223","odd4_delivery422412141111224","odd4_delivery42241214111123","odd4_delivery4224121411113","odd4_delivery422412141112","odd4_delivery422412141113","odd4_delivery42241214112","odd4_delivery42241214113","odd4_delivery422412141131","odd4_delivery422412141132","odd4_delivery422412141133","odd4_delivery42241214114","odd4_delivery4224121412","odd4_delivery422412142"):assert verified(ch)
 print("WHOLE_42241214_ACTUAL_25_OF_25")
elif k.startswith("SKIP:"):
 assert verified(k.split(":",1)[1])
else:
 for i in range(1,cases[k]["subgoals"]+1):assert verified(k+str(i))
Q7V
}
worker() {
  local work=$1 key receipt dest
  shift
  for key in "$@"; do
    if [[ -f "$evidence/$key/checked.sha256" ]]; then
      (cd "$evidence/$key" && sha256sum --quiet -c checked.sha256)
      verify_receipts "SKIP:$key"
      echo "SKIP exact accepted $key"
      continue
    fi
    shopt -s nullglob
    for prior in "$persist"/failed."$key".*; do
      if [[ -f "$prior/verdict.json" ]];then echo "STOP $key has prior actual verdict; manual exact audit needed";return 6;fi
    done
    if ! verify_receipts "$key";then echo "HOLD $key: exact child verdict absent";continue;fi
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
echo '42241214 WARM FC READY'
worker "$work" odd4_delivery422412141111221 odd4_delivery422412141111222 odd4_delivery422412141111223 odd4_delivery422412141111224 odd4_delivery42241214111121 odd4_delivery42241214111122 odd4_delivery42241214111123 odd4_delivery4224121411111 odd4_delivery4224121411112 odd4_delivery4224121411113 odd4_delivery422412141111 odd4_delivery422412141112 odd4_delivery422412141113 odd4_delivery422412141131 odd4_delivery422412141132 odd4_delivery422412141133 odd4_delivery42241214111 odd4_delivery42241214112 odd4_delivery42241214113 odd4_delivery42241214114 odd4_delivery4224121411 odd4_delivery4224121412 odd4_delivery422412141 odd4_delivery422412142 odd4_delivery42241214
verify_receipts SEAL
