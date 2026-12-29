#!/usr/bin/env bash
# Only public pinned C4 even 012347 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset HF_API_TOKEN HF_HUB_TOKEN GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
shard=$1
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$pkg" "$run"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import subprocess,sys,hashlib,json,os,shutil,concurrent.futures
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/caee7092ae24a40b2883471b2465e3c6cd7820d3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-parent/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','792b0ea009bbc411d46c0d6681b18fc3b35032191d4756fd73c9dad6ff91f3d8')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"join":["4242244234"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==1 and sorted(sum(groups.values(),[]))==sorted(rows)
assert g in groups and 1<=len(groups[g])<=24
files={'pins.py','check-leaves.sh','fetch-inputs.py','validate.py','oma-main.txt','oma-objects.txt'}
selected={}
for group,keys in groups.items():
 done=set() if group!='join' else set(rows['4242244234']['children'])
 for k in keys:
  assert all(c in done for c in rows[k]['children'])
  done.add(k)
for k in groups[g]:
 key='even4_delivery'+k;c=cases[key];v=rows[k]
 assert c['file']==v['file'] and c['sha256']==v['source']==pins[c['file']] and c['target']==v['target']
 assert [pins[p] for p in c['inputs']]==v['ancestors']
 a=v['ancestors'];h=a[0]
 for u in a[1:]+[v['source']]:h=sha(bytes.fromhex(h+u))
 assert h==v['ordered_chain']
 assert v['children']==[k+str(i+1)for i in range(c['subgoals'])]
 files.update(c['inputs']+[c['file']]);selected[key]=c
def audit(k):
  v=rows[k];key='even4_delivery'+k
  d=receipts[key];assert d['status']=='ACCEPTED'
  h,*parents=d['lineage'];assert h==v['source'] and parents==v['ancestors']
  b={}
  for f,(n,checksum,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==checksum
  assert len(b)==8 and {p:h for h,p in (l.split() for l in b['checked.sha256'].decode().splitlines())}=={p:sha(z) for p,z in b.items() if p!='checked.sha256'}
  y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
  assert y['file']==v['file'] and y['ok'] and not y.get('errors') and y['verdict']=='accepted'
  assert y['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
  assert len(y.get('hypotheses') or [])==len(v['children'])
  assert lint['ok'] and all(y.get(z)==lint.get(z) for z in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
  assert anc['ok'] and len(anc['checked'])==4+len(parents) and lin['rev']==pin and lin['sha256']==h
  assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
  m=re.search(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
  assert m and set(re.split(r',\s*',m[1]))<={'propext','Classical.choice','Quot.sound'}

  assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
  assert [l.split()[2:]for l in b['lint.log'].decode().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(cases[key]['inputs'],parents,strict=True)]
if g=='join' and os.environ.get('VERIFY_ONLY')!='1':
 primary=rows['4242244234']
 links={"aseal":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/seal.json","0fafba93ed22070f88be8bc0edd9532505ecbc56366787315da4a484558e8355"],"161967848210":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161967848210.json","af2249ade3326f795f153f1b50c2c7671f1b9c053dad24f8c41579f8f3660efa"],"161891378619":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161891378619.json","6e1292bb7cfab5747401f118b5e64c867befad71c87f7d615864137fd7d19c27"],"161891378518":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161891378518.json","381edc246e7b408a05d40f8861123c7d4ce17a63fb9b0dbf4f3fd2ba82ae07ea"],"161931272287":["f29a3c3762d97e96fab6bde865eb84b1c0b9cbd6/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/52343147937/161931272287.json","677b150b70c4450733bd83c18b6f67cb03158abe717df87ab1d109ec0d1d9af7"],"acases":["0f504d1d68e66b954542fdfe536a4e7080ea6246/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/kit/cases.json","c5893be786083610567e05d1a5028d8bea829dc5185b1e32c8caaa23853bd82b"],"ascope":["0f504d1d68e66b954542fdfe536a4e7080ea6246/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/kit/scope.json","ef6f5f01f34c85383463ec8fa2af8f99bce9e1af03eff71df6a99e23bb75be13"],"bseal":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/seal.json","9fee286fcd19a3e818f933596a57040552c191fc48ec2ca230a06bffa353940c"],"162188885194":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/162188885194.json","92949c71822f62c19f0105b7bb7cdc44fb07983c5bf32ae55fb064a6b574da36"],"161976070797":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070797.json","4b1062d7697decb077fbbbbb540e27d691414f48eef94a5726ba660b8e4501e9"],"161976070884":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070884.json","6bb5f30373cf4c3a3b5094afad160566fc1bc9a33cef1c0a49700dc4136728de"],"161976070774":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070774.json","93592bbe3481abbd7044fcc1a58752f25d957696806cbb101f9345cb763e5253"],"161976070905":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070905.json","ea57d9cce258a9adad4b4f0b261ca9fe0ecf5f4940818a9f6ebe11597b2083c8"],"161976070801":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070801.json","1ab7df896f9a9416fd50d8d835ebb82c927769ee54352695f9e2dd564da8827f"],"161976070481":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070481.json","c4dbd53641fc15b143d3a5c25324c56e55bd7c225272cd3b8a64a06f213eb450"],"161976070738":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070738.json","d911385838fe4b3b19e4746c496d0179bbd7dd4eecc4b703ff24a04aea87cbf2"],"161976070926":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070926.json","692c621eb3dfda6617013e30244856074432958a3c0340929ec058a81804d520"],"161976070742":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070742.json","478ba14814d186b0fe75287778bec8abaa8819030e76328a8dc7cb2a1654276b"],"161976070939":["edd5eae847b726cd3c9ee413c9f14452d83d0fa3/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/52367858286/161976070939.json","fa8080029763d32a14798e3932073aaaea26e42cfdd8c85c31fa25034ce399c9"],"bcases":["fe66cb6e2c9f599b599df21a967383320bf58728/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/kit/cases.json","834180edf3a34d79c5538b7f95f3b9c81c70e6ce907f32a01206e11659a49c26"],"bscope":["fe66cb6e2c9f599b599df21a967383320bf58728/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/kit/scope.json","c59d2a433c561fd14bf34c4a257617f82663ff82532fd338979972e7caddddfc"]}
 def download(src):
  path,h=src
  b=subprocess.check_output(['curl','-q','--proto','=https','--retry','5','--retry-all-errors','--max-time','90','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+path])
  assert sha(b)==h
  return json.loads(b)
 with concurrent.futures.ThreadPoolExecutor(4) as pool:
  docs=dict(zip(links,pool.map(download,links.values()),strict=True))
 receipts={}
 for tag,doc in docs.items():
  if tag.isdecimal():
   assert not doc.keys()&receipts.keys()
   receipts.update(doc)
 need=set()
 for tag in ['a','b']:
  evidence=docs[tag+'seal']
  assert evidence['complete'] and not evidence['remaining'] and evidence['checker']==pin
  part=docs[tag+'scope']['rows']
  assert set(evidence['receipts'])==set(part)
  assert not rows.keys()&part.keys()
  rows.update(part);cases.update(docs[tag+'cases'])
  need.update(part)
  for k,v in part.items():
   assert evidence['receipts'][k]['chain']==v['ordered_chain']
   assert evidence['receipts'][k]['source']==v['source']
 assert len(need)==403 and set(receipts)=={'even4_delivery'+k for k in need}
 for k in sorted(need,key=len,reverse=True):
  parent=rows[k[:-1]];child=rows[k]
  assert k in parent['children'] and set(child['children'])<=need
  assert child['ancestors']==parent['ancestors']+[parent['source']]
  assert sha(bytes.fromhex(parent['ordered_chain']+child['source']))==child['ordered_chain']
  assert cases['even4_delivery'+k]['inputs'] == cases['even4_delivery'+k[:-1]]['inputs']+[parent['file']]
  audit(k)
 print('Q7_COMPLETE_CHILDREN_AUDITED',len(need))
def fetch(f):
 p=out/f;p.parent.mkdir(exist_ok=True);p.write_bytes(fixed('kit/'+f,pins[f]))
with concurrent.futures.ThreadPoolExecutor(3)as pool:list(pool.map(fetch,sorted(files)))
(out/'cases.json').write_text(json.dumps(selected,sort_keys=True,separators=(',',':'))+'\n')
files.add('cases.json')
(out/'SHA256SUMS').write_text(''.join(sha((out/f).read_bytes())+'  '+f+'\n'for f in sorted(files)))
with (work/'schedule').open('w')as fp:
 for k in groups[g]:
  key='even4_delivery'+k
  print('Q7_LINEAGE',key,rows[k]['source'],*rows[k]['ancestors'])
  print(key,*['even4_delivery'+x for x in rows[k]['children'] if x in groups[g]],file=fp)
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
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
    passed[$key]=1
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;exit 1
  fi
done 9<"$work/schedule"
exit "$result"
