#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD^)" = "9a532e46fc5f190fa75a5311698d8e8b4bfe6e1c"
test "$(git diff --name-only 9a532e46fc5f190fa75a5311698d8e8b4bfe6e1c HEAD)" = "q7-422323.sh"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/422323-remaining.log") 2>&1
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
base="$(mktemp -d /tmp/q7-c4-422323.XXXXXXXX)"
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
selected=[["422323",3,"6b72c138a5bc141625225a539e6eb83b0dccc124ae4bb6f638a9f770173e1389","ee115cbfe768efdd6ad7d6b6ca8aef665de91bc1d00eb79821a1253ada170598"],["4223231",0,"ed64462ad6f5eedd1b39ccb3cbeba6fab14c4d548d64021e168b39a13afcfa46","fa3519ba2a44820043a74d654dfa4d0e2a8f461339248f3363bbc567b94faf66"],["4223232",0,"29a3ed97c7676af188943ecc05748eee7ae8723227952f617564c85403f28f4a","0427e75bb5b453b0f340dc1d13e7ed5459945b9e7402c35340eeb826e5a15709"],["4223233",2,"0df05018617b011f5ecc600cb5ed2c24a2eff268e693f2bde0d2a5650a70480e","fcf4355e276d17828cfd0ff2caea478025df9caa8b9447695ef8bb6e095f1308"],["42232331",2,"e10699beea5392fdff3d10bb17313dc82d878793c103b616a74bd1520140248d","f4a17cf5017b9c9626d7cf0f06df411e38fecfc73a04255f9ba57310ea3dcc64"],["422323311",2,"665c5f9e601ddc2674b2be9b91629fc271ca7b72489f9f3726b0b0c69b8852b9","10220f79eb2c4c4338168bd930c15a51ef7a10977c853a28091a3a3890a6f787"],["4223233111",3,"19c276fd37cbad8b275a0325f2c3b2758ff0465d1a9c831a0232ccd4671db2d2","f50326fa24783422b1b759746f1d49186b9a898bd95f1a5cc1fa98f67d75b98c"],["42232331111",4,"4c1626865718ff36dbf2a84a64b7c54735edbbe3bd1af77e1d9d2b74f53b5eb9","056877fcde83e91377a2a836cdf3f3926dafdb0200d4c70947bb07ede95b2b46"],["422323311111",0,"56ee5a238e329c62e402a56bb71b0b9e0514bd7749a44b4d818084b898edf7dd","628ab1f5fe96bfdc34551a69d02375b775ac49eae5a2c83498cbddebb5b0ea23"],["422323311112",2,"65d1f91670c75a732e8f49491e1ca0dfc61beed327f74d66c244c7cceced8ee8","fccfc57732a719e0e55b16e90b9d754f0ca45deeef7c37400b7f5f8c29601699"],["4223233111121",0,"e9c950ceccf3b767274b58731172f6cadf23fe222394ad29c29114dad9e7334d","c959f96819a0aa86c3eeb647eb2523c3e3685b49c10e49b1779529789f926952"],["4223233111122",0,"12f62405ad169fb21e42bd438d57acf35f58c2e56466703c97a1761e9a115d8f","278e97aed7201162d057fb4426d95622ebb16e60461577d11124fa136e8bc24e"],["422323311113",0,"2456d3358b6cd306057938f63402b09b666f85b9f2c276351982288a9face36d","0c481564b86dca55f7f8fe4580b66df1b4f68f41857d5c81d0243ef31bb444e7"],["422323311114",2,"f85fce7f64fad705b6113b82746e35ca0038b70db05c40163d79e2bd49e27094","5616797db7bb9450660afecbe7f8aeb60a466e1c9395dedbbe71267b0179b080"],["4223233111141",0,"a0e3dda22f094b1a1c5c174dea3f0bae623e00d480d09888545a5f424cf698ba","1ad677cee8dd844511aea1e61bd04e133c5b4e8f6378243725e7a1d978f97e24"],["4223233111142",0,"c28278886f53aad63b7ddfbc590d682feb2818355936bb4c4e80515c23064c5a","e46fac970717d368e4875f11159a39cb376914da91d9d0189131e5499ea6c035"],["42232331112",3,"a7b8abaf524e5565bac134943a1d505c9d1896e1b7e1a38343ed2efc2cbb25e6","6ff0e9c9a4462b8e5727ac891e5a6ed8be3b04646257db2f076ab15167f0ae02"],["422323311121",0,"8b646c88a60f668d9879cab0407e3cc8b969bef41d29a0f0a687aa964deaca62","a86c18e7edc249728e9b9895a3b7046ba2734633b6be605bf57c519c1bfbd2ba"],["422323311122",0,"e789d2c6a0db38fb67bfa6b0375586cf74c278dacaaedf1d9b60a49f1b71bc55","e6cef40c16a547b9f06d813dafe390f709d071283f9de0795759d4e640f77b1b"],["422323311123",0,"70117965d06568e45b22091ae0651e73abcb002bb36e982d5eecfd39ac8a1664","95424b4cf55c92dc37a959901a797aa7492fa97d34e93d5f4c051e5a64bfa3b3"],["42232331113",0,"b82cac6faeb1c184fd8ee4be63d22ab66ae4617c8650e362d74220efd9ed055d","aaa36e5d103622f16af3619a67c8aebf8738f6a5f00718b8311f4758ca8d5213"],["4223233112",4,"3e97c1435f0aa2367aec01e139ef37c84155aaa912fb5ef07f6d60ff4de533b2","7133a6e264c90d6a9179e9f28b445cab30f239217b51f8de011d5672715f6f0d"],["42232331121",0,"ba23bfa4ecfeb8c2a599ad270ee73fa0fc272fd1d15c36475b39ff190ff03982","164c14eb18c6b1ed77a16e9f9588a51df48db1a9e46861b6f1e3a631bd7bbc8f"],["42232331122",4,"94bbfe6546a4a48fe3aa5dea96409d43ab6ee0b1f2b297096454df99c16c711f","2b66e78a5bf2abf4538f025bfe108aad38ac31c822cec9cfb3e0f23265ec4cc1"],["422323311221",0,"eb9d8c9c691fed6efc86701c5248834d40c1dfeb9c464e32138ac7646262477a","74639ce9a7f502419ddfcdfaa11fcf236e9bdb662b12e2e205336d39a6877efe"],["422323311222",0,"2c198c872cf24a4ed473edc80fae28ec05775a9b9d1a7d458b111f402ca3d7af","8aa2dfce58487c23b4ba20ab97cf1c7041f68eebe739384246e3baa48098cb43"],["422323311223",2,"995236fd14113de039efc301cdaf7dcf4d8254b24121f03dcd209d38f7c7816f","fcc10ce4cef1f16965beedb7a6658535825c823852142f5011d199823c358c45"],["4223233112231",0,"08fc0412b08b6abb09ed0bee59f979560382e36230841707fec814fd6b97d3b3","ea3cd394ae7815d88ad62fe9459f00a11dcd0126aec94e70cc55504ff61dd812"],["4223233112232",0,"38e35404b7093edb58b1880016bfed2c3a8a2fd185e833b9493055e233bd4cb2","3efd090e5a6c66a350a5a8538205816bcee83c71775f4d02cb821c3b6051c2c6"],["422323311224",0,"97bf3734086cc238448eb2e1085c004fa68bb0ec3fd78135754bfbda133264b3","db20c86c48bf1fe1304497ec410ebc5c81762200354931ba93f17c40cfa8eb2c"],["42232331123",0,"54d52f7ca87ac005d916d8ebf70ca68964e9593b6e705e673f61a0eccf941108","ae4eaffe3b0619b5b1ca3a8914f911520b417b9984ae7a819702b63c32d0a522"],["42232331124",2,"897010bc8322141981232ddfb972283c537ef158819642dd7961011b1c1b8e07","24152cd689e71d11eb059645276254c9e9b1cea8e8c4fa60d69148dc80adf326"],["422323311241",0,"1fea50cfa08f1477c90de6233e94e501b855eeb10da193153204bd139c6d66d1","3574cd165bd11670b96653494ff233fcd891f3a7675b615193125eb64b03f480"],["422323311242",0,"969009815324fb38be5fcfbe188de7e8f81e924c606caadc795ae1af3f03281b","b767ff3db2e51e55887681a43e26a2d6865c598fbde4949e02a182a450b21e76"],["422323312",0,"e0e855ee57d0b90bb11c87796acec32a4807e94b098180bf300d516ffda9128c","b95e21e12e8b219d50ff4029b7d8ce5fa04ad9b5c74fcb6bb615ab930a184357"],["42232332",2,"78b42d61baa8923b27805b0b6a9b7702ba013e81fb23bd7ee3f91833df760110","a841d47f146e07a0999deefe86ee76782dfe78768fee0cb64b13c8c35f8e2a98"],["422323321",0,"61ddc54c382156c727fab27fceda61d57299e70927b4702e50ea392522a0a3aa","214b43bc9794a12d4069f7f4509bb08934d14fe304c617d62b8f9151e84c476f"],["422323322",0,"8989e4bf33b1a2e05a83270f1aa450141659fef800ef1d3c2724c53626d22799","c7fbe819f0c9d654bdb2866862915c86bc24095feacf2e0106f9636cdb91e771"]]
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
 # Only one exact public OMA pin setup for the whole 38-node subtree.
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
echo '422323 WARM FC READY'
worker "$work" odd4_delivery422323 odd4_delivery4223231 odd4_delivery4223232 odd4_delivery4223233 odd4_delivery42232331 odd4_delivery422323311 odd4_delivery4223233111 odd4_delivery42232331111 odd4_delivery422323311111 odd4_delivery422323311112 odd4_delivery4223233111121 odd4_delivery4223233111122 odd4_delivery422323311113 odd4_delivery422323311114 odd4_delivery4223233111141 odd4_delivery4223233111142 odd4_delivery42232331112 odd4_delivery422323311121 odd4_delivery422323311122 odd4_delivery422323311123 odd4_delivery42232331113 odd4_delivery4223233112 odd4_delivery42232331121 odd4_delivery42232331122 odd4_delivery422323311221 odd4_delivery422323311222 odd4_delivery422323311223 odd4_delivery4223233112231 odd4_delivery4223233112232 odd4_delivery422323311224 odd4_delivery42232331123 odd4_delivery42232331124 odd4_delivery422323311241 odd4_delivery422323311242 odd4_delivery422323312 odd4_delivery42232332 odd4_delivery422323321 odd4_delivery422323322
echo '422323 CHECK FINISHED'
