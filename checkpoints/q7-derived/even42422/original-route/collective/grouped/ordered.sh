#!/usr/bin/env bash
# Only public pinned C4 even 012347 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset HF_API_TOKEN HF_HUB_TOKEN GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
if [[ ${PLAN_ONLY:-0} == 1 ]];then export VERIFY_ONLY=1;else
  [[ ${ONE_SPINE_CHECK:-} == "$1" && $1 =~ ^424224423$ ]] || exit 64
  unset VERIFY_ONLY
fi
shard=$1
[[ $shard == 424224423 ]] || exit 64
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$pkg" "$run"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import subprocess,sys,hashlib,json,os,shutil,concurrent.futures
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/7983ecb0fdf1c24c9b9f49f5fc20d71f28101e6f/checkpoints/q7-derived/even42422/original-route/collective/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','8cb0ad54fe6f8164f44a601d1ef59b8f5feca5f29f07edf691aa83be5cc1e8b3')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={k:[k]for k in rows}
assert sorted(rows)==["424224422","424224423","424224431","424224432","424224433","424224441","424224442"] and g in rows
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert rows[g]['state']=='HOLD_PARENT_RAW_AND_ALLOCATION' and len(rows[g]['ancestors'])==11 and len(rows[g]['children'])==4
files={'pins.py','check-leaves.sh','fetch-inputs.py','validate.py','oma-main.txt','oma-objects.txt'}
selected={}
# Physical file audit only. All runtime is excluded.
for k in groups[g]:
 key='even4_delivery'+k;c=cases[key];v=rows[k]
 assert c['file']==v['file'] and c['sha256']==v['source']==pins[c['file']] and c['target']==v['target']
 assert [pins[p] for p in c['inputs']]==v['ancestors']
 a=v['ancestors'];h=a[0]
 for u in a[1:]+[v['source']]:h=sha(bytes.fromhex(h+u))
 assert h==v['ordered_chain']
 assert v['children']==[k+str(i+1)for i in range(c['subgoals'])]
 files.update(c['inputs']+[c['file']]);selected[key]=c
def fetch(f):
 p=out/f;p.parent.mkdir(exist_ok=True);p.write_bytes(fixed('kit/'+f,pins[f]))
with concurrent.futures.ThreadPoolExecutor(7)as pool:list(pool.map(fetch,sorted(files)))
(out/'cases.json').write_text(json.dumps(selected,sort_keys=True,separators=(',',':'))+'\n')
files.add('cases.json')
(out/'SHA256SUMS').write_text(''.join(sha((out/f).read_bytes())+'  '+f+'\n'for f in sorted(files)))
assert __debug__ and list(selected)==['even4_delivery'+g]
lint=json.loads(fixed(g+'.lint.json',v['lint']))
assert lint['ok'] and not lint['errors'] and lint['file']==c['file'] and lint['target']=='OMA.R_'+c['target'][:-3].replace('.','_')+c['target'][-3:] and len(lint.get('hypotheses',[]))==len(v['children'])
url='https://raw.githubusercontent.com/patriciomvera/snake_box/c3a792739d6f1d0fa9c79d68ff8c35ac867b14b0/checkpoints/q7-derived/even42422/original-route/spine/'
if os.getenv('DRY_PACKAGE'):os.environ['DRY_PACKAGE']=str(Path(os.environ['DRY_PACKAGE']).parent/'spine')
hs={"kit/SHA256SUMS": "f54adb3f36c2a3c2384c847e713b884274b6135eda43aa144debc04325bb1e01", "kit/cases.json": "e8bea36b94b477327710aa1d3410cf1c2cbbf61cd7817b51dc2ccc676d5db27e", "kit/scope.json": "43a998ee5a4f6bcc5e44dbcae5b658c8c2479a972d45a2cf54f1cf379f8437ab", "audit.py": "aac765013b560d6cc0466ff2f3dae0ff1404ae1935d8aa615744f82aaa4c5151", "chain.json": "21211b9c6e69af19cfb13f325dd9883e1c480ba935e40e73ca732f4cb303f680", "raw.json": "30ab6110a5349a64e8b649fafa3b8e7bba75b70f5186dc92199ad073e464eec3", "lint.json": "f2a3bfbe7e5311e271693c37a528ff53fb24930618ab050723cd38aa0fc35c6b", "actual-52592259683/verify.py": "b9c6a7f3b94738be29e20888569eb863dc2ad39b88e3a61f10b64246cab8cb3f", "actual-52592259683/markers.txt": "5a4ec7e4e15129c019df25f338bb84af441872e4f41f46af30c51ee802d0221e", "actual-52592259683/reduction.json": "2a6afa2d7b4bbe2fdd283aa73e8d4b3239f9060b42bbe69a6cf39341a1a81c53"}
evidence=work/'spine'
for p in c['inputs'][:-1]+['pins.py','check-leaves.sh','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']:
 q=evidence/'kit'/p;q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes((out/p).read_bytes())
def grab(rel):
 dst=evidence/rel;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(fixed(rel,hs[rel]))
with concurrent.futures.ThreadPoolExecutor(6) as pool:list(pool.map(grab,hs))
r=evidence/'actual-52592259683'
assert subprocess.check_output(['python3','-I','-B',str(r/'verify.py')])==(r/'reduction.json').read_bytes()
y=json.loads((r/'reduction.json').read_bytes())
assert y['inputs']+[y['source']]==v['ancestors'][:-1] and g[:-1] in y['children'] and y['chain']=='763b213cf44cce828dc5a2008e75e7346694515cad264b516dcbb4bfdb893705'
assert c['inputs'][-2]==json.loads((evidence/'kit/cases.json').read_bytes())[y['case']]['file']
base=g[:-1]
assert base==v['requires']
url='https://raw.githubusercontent.com/patriciomvera/snake_box/43dbcfa99eb09e5ee062c4483506b21881d6318c/checkpoints/q7-derived/even42422/original-route/children4/'
if os.getenv('DRY_PACKAGE'):os.environ['DRY_PACKAGE']=str(Path(os.environ['DRY_PACKAGE']).parent/'children4')
evidence=work/'children4'
for p in c['inputs']:
 q=evidence/'kit'/p;q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes((out/p).read_bytes())
hs={"kit/SHA256SUMS":"c6c3d7f09bf9f4457bfe4d21ab4b2bdea537568c7370ebe87151e2c65d43f99a","kit/cases.json":"20275fc981ae74869ba68e5a60aa56fb74532620b2b3f707d5276d330213b26a","kit/scope.json":"4d75e58617373816c11df7f664ee729a5d9f65e15664a9abf0450d11191b5f82","actual-52595907716/verify.py":"d91c3291ad49c16611987cd463ddce94ec80172e3218e329b8ce9abae68521cf","42422442.lint.json":"ac2a80d98e4cc7c3f1c6ffbc680ae54cd77745591c8426df593b836363c1f1aa","actual-52595907716/42422442.json":"7fe779f1b137bdba7f697a5d959d1696d2cb9b28de6b920ec2f35cb79d22db81","actual-52595907716/42422442.txt":"b2d38cf2345a94422e6a01088b99bcbef16ad135f5717a7bbd2b87a54aefbafa","42422443.lint.json":"092c7a7bc7100fc48aa48afd83bf4389fe400dc169e0bf4e4ca3e84c79cc30c8","actual-52595907716/42422443.json":"6fb09fcbbc0c101fa901b4f10c816551ffbbf2cbdbe642bae68bdfd1d8ee89b9","actual-52595907716/42422443.txt":"ef1cc3765ac79b8fccc7ac688cb63107521af5cbc7cc64261b3c485a776c1d87","42422444.lint.json":"1e0d898ae7d97de0309f4b503c7bce340587a14413e9e3337ec61d573c665ca7","actual-52595907716/42422444.json":"f8f93ab47d15f37773e260a5469a0a738d1d0c3e0bd6650ef7638b73bec352ca","actual-52595907716/42422444.txt":"00f67b10dc9b9d0063bf508b78785e0cf9c85630ca489dff14cdd832a34a51d9"}
with concurrent.futures.ThreadPoolExecutor(6) as pool:list(pool.map(grab,[f for f in hs if not re.search('4242244[1-4]',f) or base in f]))
r=evidence/'actual-52595907716'
assert subprocess.check_output(['python3','-I','-B',str(r/'verify.py'),base])==(r/(base+'.json')).read_bytes()
y=json.loads((r/(base+'.json')).read_bytes())
assert y['inputs']+[y['source']]==v['ancestors'] and g in y['children']
assert c['inputs'][-1]==json.loads((evidence/'kit/cases.json').read_bytes())[y['case']]['file']
print('Q7_AUDITED_EXTERNAL 11',y['chain'])
# The second reduction is a consumer. It must wait for the first actual receipt.
url='https://raw.githubusercontent.com/patriciomvera/snake_box/02bcdef00d61fcde47eacc453a22e82936f52fe9/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244232/'
if os.getenv('DRY_PACKAGE'):os.environ['DRY_PACKAGE']=str(Path(os.environ['DRY_PACKAGE']).parent/'collective/grouped')
m=fixed('kit/SHA256SUMS','16e327b04904ff9f4cbae74d116e3f6d35bd800279dbcf910673d7592dca3e6e')
b={f:h for h,f in (s.split() for s in m.decode().splitlines())}
n=g+'2';nk='even4_delivery'+n
nc=json.loads(fixed('kit/cases.json',b['cases.json']))[nk]
ns=json.loads(fixed('kit/scope.json',b['scope.json']))
assert ns['checker']==pin
nv=ns['rows'][n]
assert nc['inputs']==c['inputs']+[c['file']]
assert nv['ancestors']==v['ancestors']+[v['source']]==[b[p]for p in nc['inputs']]
assert nv['source']==nc['sha256']==b[nc['file']]=='57babbceb12b507c272e5ebd913d67e558aa83d9f5ff14e77fc6c39e50218f81'
assert sha(bytes.fromhex(v['ordered_chain']+nv['source']))==nv['ordered_chain']
assert nv['target']==nc['target']==c['target']+'.R1.H2' and nc['file']==nv['file']=='reductions/'+nc['target']+'.R1.lean'
assert nv['children']==[n+str(i)for i in range(1,5)] and nc['subgoals']==4
assert nv['lint']=='46a6c140c1d5e9ee869de0fb2c1b47a5587ac437c30a5b034b81c1c370e3a59d'
(out/nc['file']).write_bytes(fixed('kit/'+nc['file'],nv['source']))
files.add(nc['file']);selected[nk]=nc;rows[n]=nv
(out/'cases.json').write_text(json.dumps(selected,sort_keys=True,separators=(',',':'))+'\n')
(out/'SHA256SUMS').write_text(''.join(sha((out/f).read_bytes())+'  '+f+'\n'for f in sorted(files)))
groups[g]=[g,n]
with (work/'schedule').open('w')as fp:
 for k in groups[g]:
  key='even4_delivery'+k
  print('Q7_LINEAGE',key,rows[k]['source'],*rows[k]['ancestors'])
  print(key,*(['even4_delivery'+g] if k==n else []),file=fp)
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then echo "PLAN_ONLY_OK $shard";exit 0; fi
test "$(uname -m)" = x86_64
curl -q --proto '=https' -fsSL --retry 4 https://deb.debian.org/debian/pool/main/t/time/time_1.9-0.1_amd64.deb -o "$work/time.deb"
echo "d449fb1c5c0bf780de04bd9cb5c25e09992cc1ed714567a6e195aed8aa94a123  $work/time.deb" | sha256sum --quiet -c -
dpkg-deb -x "$work/time.deb" "$work/native"
timer="$work/native/usr/bin/time"
echo "8f691f006f1e922e59889531a641409df3652f95095bf492191dfac1c61c57ab  $timer" | sha256sum --quiet -c -
"$timer" -f 'GNU_TIME_SELFTEST elapsed=%e peak_kb=%M exit=%x' /bin/true
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

# Fetch only the exact pinned public Git objects before unchanged probe.
fetch_exact() {
  local dst="$1" remote="$2" rev="$3"
  git init -q "$dst"
  git -C "$dst" remote add origin "$remote"
  for delay in 0 15 45 90;do
    sleep "$delay"
    if timeout 420 git -C "$dst" fetch --no-tags --depth=1 origin "$rev";then break;fi
  done
  git -C "$dst" checkout -q --detach "$rev"
  test "$(git -C "$dst" rev-parse HEAD)" = "$rev"
}
fetch_exact "$run/FC" https://github.com/google-deepmind/formal-conjectures.git 9097e2f90e66d2f6244209cb1c07f7120d17ec53
echo "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  $run/FC/lake-manifest.json" | sha256sum --quiet -c -
fetch_exact "$run/FC/.lake/packages/mathlib" https://github.com/leanprover-community/mathlib4 0df444a360eaa60ab8c11dca51a86af692955474
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

  git init -q "$oma"
  cd "$oma"
  git remote add origin https://github.com/lefttosolve2/open-math-agents.git
  for wait_time in 0 30 60 120; do
    sleep "$wait_time"
    if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
  done
  python3 -B "$pkg/fetch-inputs.py"
cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
git checkout -q --detach "$OMA_LINT_BASE"
source_tree=$oma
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
  "$timer" -f "Q7_TIME $1 elapsed=%e peak_kb=%M exit=%x" bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  grep '^Q7_TIME ' "$dest/check.log" || true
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
  grep -q 'OMA guard: ok' verdict.json
  grep -q 'Client exit 0' check.log
  grep -q '^Q7_TIME .*exit=0' check.log
  python3 -I - "$pkg/cases.json" "$1" <<'PY'
import json,sys
from pathlib import Path
c=json.load(open(sys.argv[1]))[sys.argv[2]]
assert json.load(open('tests/lineage.json'))['sha256']==c['sha256']
assert Path('tests/identifier').read_text().strip()==Path(c['file']).stem
assert 'sorryAx' not in json.load(open('verdict.json'))['log']
PY
  echo "Verified $id"
}

declare -A passed=()
result=0
while read -r -u 9 key children; do
  blocked=0
  for child in $children; do
    if [[ -z ${passed[$child]:-} ]];then blocked=1;continue;fi
    (cd "$out/$child" && sha256sum --quiet -c checked.sha256) || blocked=1
  done
  if [[ $blocked == 1 ]];then echo "Q7_BLOCKED $key";result=1;continue;fi
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_HF_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_HF_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    python3 -I - "$pkg/cases.json" "$dest" "$key" <<'PY'
import sys,json,hashlib
from pathlib import Path
pkg=Path(sys.argv[1]).parent;dst=Path(sys.argv[2]);c=json.load(open(sys.argv[1]))[sys.argv[3]]
assert [l.split()[2:] for l in (dst/'lint.log').read_text().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,hashlib.sha256((pkg/p).read_bytes()).hexdigest()]for p in c['inputs']]
assert json.load(open(dst/'tests/ancestors.json'))['ok']
assert json.load(open(dst/'tests/lineage.json'))['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
PY
    passed[$key]=1
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;exit 1
  fi
done 9<"$work/schedule"
exit "$result"
