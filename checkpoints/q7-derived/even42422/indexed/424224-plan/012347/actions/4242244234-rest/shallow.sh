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
url='https://raw.githubusercontent.com/patriciomvera/snake_box/fe66cb6e2c9f599b599df21a967383320bf58728/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','0751726d0af071050c616fb35756a49a71a72a53324dd88031fccf870d07f66d')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"s1":["42422442341134","424224423411334","4242244234113332","4242244234113331","424224423411333","4242244234113324","42422442341133232","42422442341133231","4242244234113323","42422442341133222","42422442341133221","4242244234113322","42422442341133213","424224423411332122","424224423411332121","42422442341133212","42422442341133211","4242244234113321","424224423411332","4242244234113313","4242244234113312","4242244234113311","424224423411331","42422442341133","42422442341132","424224423411313","424224423411312","4242244234113112","4242244234113111","424224423411311","42422442341131","4242244234113"],"s2":["42422442344142","42422442344141","4242244234414","42422442344133","42422442344132","424224423441313","4242244234413122","4242244234413121","424224423441312","424224423441311","42422442344131","4242244234413","4242244234412","42422442344114","424224423441133","4242244234411322","4242244234411321","424224423441132","424224423441131","42422442344113","424224423441123","424224423441122","4242244234411212","4242244234411211","424224423441121","42422442344112","424224423441113","424224423441112","424224423441111","42422442344111","4242244234411","424224423441"],"s3":["42422442344243","42422442344242","42422442344241","4242244234424","42422442344234","42422442344233","42422442344232","424224423442313","424224423442312","424224423442311","42422442344231","4242244234423","42422442344223","42422442344222","42422442344221","4242244234422","42422442344214","424224423442133","424224423442132","424224423442131","42422442344213","424224423442123","424224423442122","424224423442121","42422442344212","424224423442112","424224423442111","42422442344211","4242244234421","424224423442","42422442341123","42422442341122","424224423411212","424224423411211","42422442341121","4242244234112"],"s4":["42422442341443","42422442341442","424224423414412","424224423414411","42422442341441","4242244234144","42422442341434","424224423414332","424224423414331","42422442341433","42422442341432","424224423414312","424224423414311","42422442341431","4242244234143","42422442341423","42422442341422","42422442341421","4242244234142","42422442341414","424224423414132","424224423414131","42422442341413","424224423414122","424224423414121","42422442341412","42422442341411","4242244234141","424224423414","42422442341314","424224423413132","424224423413131","42422442341313","42422442341312","42422442341311","4242244234131"],"s5":["4242244234323","42422442343223","42422442343222","424224423432212","424224423432211","42422442343221","4242244234322","42422442343213","424224423432122","424224423432121","42422442343212","424224423432114","4242244234321132","4242244234321131","424224423432113","424224423432112","4242244234321112","4242244234321111","424224423432111","42422442343211","4242244234321","424224423432","42422442341214","4242244234121342","4242244234121341","424224423412134","424224423412133","4242244234121323","4242244234121322","4242244234121321","424224423412132","424224423412131","42422442341213","42422442341212","42422442341211","4242244234121"],"s6":["42422442341144","424224423411432","424224423411431","42422442341143","424224423411423","4242244234114222","4242244234114221","424224423411422","4242244234114213","4242244234114212","4242244234114211","424224423411421","42422442341142","424224423411413","4242244234114122","4242244234114121","424224423411412","424224423411411","42422442341141","4242244234114","42422442341234","424224423412333","424224423412332","424224423412331","42422442341233","424224423412323","424224423412322","424224423412321","42422442341232","424224423412313","424224423412312","4242244234123112","4242244234123111","424224423412311","42422442341231","4242244234123"],"s7":["42422442341323","424224423413224","4242244234132232","4242244234132231","424224423413223","424224423413222","424224423413221","42422442341322","424224423413214","424224423413213","424224423413212","4242244234132114","4242244234132113","4242244234132112","42422442341321112","42422442341321111","4242244234132111","424224423413211","42422442341321","4242244234132","4242244234444","4242244234443","42422442344422","42422442344421","4242244234442","42422442344413","42422442344412","424224423444113","424224423444112","424224423444111","42422442344411","4242244234441","424224423444"],"s8":["4242244234434","42422442344332","42422442344331","4242244234433","42422442344323","42422442344322","424224423443213","424224423443212","424224423443211","42422442344321","4242244234432","42422442344313","42422442344312","424224423443112","424224423443111","42422442344311","4242244234431","424224423443","42422442341333","424224423413323","4242244234133222","4242244234133221","424224423413322","4242244234133213","4242244234133212","4242244234133211","424224423413321","42422442341332","424224423413313","4242244234133122","4242244234133121","424224423413312","424224423413311","42422442341331","4242244234133"],"s9":["424224423412243","424224423412242","4242244234122413","4242244234122412","4242244234122411","424224423412241","42422442341224","42422442341223","42422442341222","42422442341221","4242244234122","42422442341243","424224423412424","424224423412423","424224423412422","424224423412421","42422442341242","424224423412412","424224423412411","42422442341241","4242244234124","42422442341113","424224423411123","4242244234111222","4242244234111221","424224423411122","424224423411121","42422442341112","42422442341111","4242244234111"],"s10":["4242244234313","42422442343122","42422442343121","4242244234312","42422442343113","42422442343112","42422442343111","4242244234311","424224423431","4242244234333","42422442343322","42422442343321","4242244234332","42422442343313","42422442343312","42422442343311","4242244234331","424224423433","42422442341344","42422442341343","42422442341342","424224423413412","424224423413411","42422442341341","4242244234134","4242244234343","4242244234342","42422442343413","42422442343412","42422442343411","4242244234341","424224423434"],"join":["424224423411","424224423412","424224423413","42422442341","42422442343","42422442344"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==344 and sorted(sum(groups.values(),[]))==sorted(rows)
assert g in groups and 1<=len(groups[g])<=36
files={'pins.py','check-leaves.sh','fetch-inputs.py','validate.py','oma-main.txt','oma-objects.txt'}
selected={}
for group,keys in groups.items():
 done=set() if group!='join' else set(rows)-set(keys)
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
 receipts={}
 
 for file in sorted(Path(os.environ['EVIDENCE']).rglob('even112.log')):
  for line in Path(file).read_text().splitlines():
   if not re.match(r'^Q7_(LINEAGE|HF_(HASH|RECEIPT|ACCEPTED|UNVERIFIED)) even4_delivery4242244234',line):continue
   tag,key,*args=line.split()
   if tag=='Q7_LINEAGE':
    assert key not in receipts
    receipts[key]=dict(lineage=args,f={})
   d=receipts[key]
   if tag=='Q7_HF_HASH':
    name,size,h=args;assert name not in d['f'];d['f'][name]=[int(size),h,[],None]
   if tag=='Q7_HF_RECEIPT':
    name,i,count,x=args;p=d['f'][name];assert int(i)==len(p[2])+1 and p[3] in (None,int(count))
    p[2].append(x);p[3]=int(count)
   if tag in ('Q7_HF_ACCEPTED','Q7_HF_UNVERIFIED'):
    assert 'status' not in d
    d['status']=tag[6:]
 required=set(rows)-set(groups[g])
 assert set(receipts)=={'even4_delivery'+k for k in required}
 for x in required:audit(x)
 print("Q7_AUDITED_EXTERNAL",len(required))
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
