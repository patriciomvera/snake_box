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
url='https://raw.githubusercontent.com/patriciomvera/snake_box/5261da1bcc0e6dfe75375c0aeffa2e478642c786/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244233/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','b4cbf5449a74d868926048c8d77db6d40ed85848da736f51d9713bac37b0a32f')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"s1":["424224423331143","4242244233311422","4242244233311421","424224423331142","424224423331141","42422442333114","424224423331134","4242244233311332","4242244233311331","424224423331133","424224423331132","4242244233311312","4242244233311311","424224423331131","42422442333113","424224423331124","424224423331123","424224423331122","424224423331121","42422442333112","424224423331114","4242244233311132","4242244233311131","424224423331113","4242244233311122","4242244233311121","424224423331112","4242244233311114","4242244233311113","4242244233311112","4242244233311111","424224423331111","42422442333111","4242244233311","4242244233113","4242244233114"],"s2":["424224423333442","424224423333441","42422442333344","42422442333343","424224423333423","424224423333422","4242244233334213","4242244233334212","42422442333342112","42422442333342111","4242244233334211","424224423333421","42422442333342","424224423333413","4242244233334122","4242244233334121","424224423333412","4242244233334113","4242244233334112","4242244233334111","424224423333411","42422442333341","4242244233334","42422442333333","42422442333332","424224423333312","424224423333311","42422442333331","4242244233333","4242244233332","4242244233331","424224423333","4242244233442","4242244233441","424224423344"],"s3":["424224423313243","424224423313242","4242244233132412","4242244233132411","424224423313241","42422442331324","424224423313234","4242244233132332","4242244233132331","424224423313233","424224423313232","424224423313231","42422442331323","424224423313223","424224423313222","424224423313221","42422442331322","424224423313213","424224423313212","424224423313211","42422442331321","4242244233132","424224423311242","424224423311241","42422442331124","424224423311232","424224423311231","42422442331123","424224423311222","424224423311221","42422442331122","424224423311213","424224423311212","424224423311211","42422442331121","4242244233112"],"s4":["424224423322243","424224423322242","4242244233222412","4242244233222411","424224423322241","42422442332224","424224423322233","424224423322232","424224423322231","42422442332223","424224423322222","424224423322221","42422442332222","424224423322214","4242244233222132","4242244233222131","424224423322213","424224423322212","424224423322211","42422442332221","4242244233222","424224423312344","424224423312343","424224423312342","424224423312341","42422442331234","424224423312332","424224423312331","42422442331233","424224423312322","424224423312321","42422442331232","424224423312312","424224423312311","42422442331231","4242244233123"],"s5":["424224423331243","424224423331242","4242244233312412","4242244233312411","424224423331241","42422442333124","424224423331233","424224423331232","424224423331231","42422442333123","424224423331223","424224423331222","424224423331221","42422442333122","424224423331214","424224423331213","424224423331212","424224423331211","42422442333121","4242244233312","4242244233111243","4242244233111242","4242244233111241","424224423311124","4242244233111233","4242244233111232","42422442331112313","42422442331112312","42422442331112311","4242244233111231","424224423311123","424224423311122","4242244233111212","4242244233111211","424224423311121","42422442331112"],"s6":["42422442333242","42422442333241","4242244233324","4242244233323","42422442333223","42422442333222","424224423332213","424224423332212","424224423332211","42422442333221","4242244233322","42422442333213","424224423332122","424224423332121","42422442333212","424224423332112","424224423332111","42422442333211","4242244233321","424224423332","42422442331213","424224423312124","424224423312123","424224423312122","424224423312121","42422442331212","4242244233121133","4242244233121132","4242244233121131","424224423312113","4242244233121122","4242244233121121","424224423312112","424224423312111","42422442331211","4242244233121"],"s7":["4242244233111144","4242244233111143","4242244233111142","4242244233111141","424224423311114","4242244233111133","4242244233111132","4242244233111131","424224423311113","4242244233111123","4242244233111122","4242244233111121","424224423311112","4242244233111114","4242244233111113","4242244233111112","4242244233111111","424224423311111","42422442331111","424224423313143","424224423313142","424224423313141","42422442331314","424224423313133","424224423313132","424224423313131","42422442331313","42422442331312","424224423313113","424224423313112","424224423313111","42422442331311","4242244233131"],"s8":["424224423313343","424224423313342","424224423313341","42422442331334","424224423313334","424224423313333","424224423313332","424224423313331","42422442331333","42422442331332","424224423313312","424224423313311","42422442331331","4242244233133","42422442334114","424224423341132","424224423341131","42422442334113","424224423341122","424224423341121","42422442334112","424224423341113","4242244233411122","4242244233411121","424224423341112","424224423341111","42422442334111","4242244233411","424224423311133","4242244233111322","4242244233111321","424224423311132","4242244233111312","4242244233111311","424224423311131","42422442331113"],"s9":["4242244233111442","4242244233111441","424224423311144","42422442331114332","42422442331114331","4242244233111433","4242244233111432","4242244233111431","424224423311143","424224423311142","424224423311141","42422442331114","42422442334134","424224423341332","424224423341331","42422442334133","424224423341322","424224423341321","42422442334132","424224423341313","424224423341312","424224423341311","42422442334131","4242244233413","42422442332213","424224423322122","424224423322121","42422442332212","424224423322114","424224423322113","424224423322112","424224423322111","42422442332211","4242244233221"],"s10":["42422442332243","424224423322423","424224423322422","424224423322421","42422442332242","424224423322413","424224423322412","424224423322411","42422442332241","4242244233224","4242244233344","42422442333433","42422442333432","42422442333431","4242244233343","4242244233342","42422442333412","42422442333411","4242244233341","424224423334","42422442334124","42422442334123","424224423341222","424224423341221","42422442334122","424224423341213","424224423341212","424224423341211","42422442334121","4242244233412","42422442331223","424224423312222","424224423312221","42422442331222","42422442331221","4242244233122"],"s11":["4242244233144","4242244233143","42422442331422","42422442331421","4242244233142","42422442331412","42422442331411","4242244233141","424224423314","4242244233213","42422442332123","42422442332122","424224423321212","424224423321211","42422442332121","4242244233212","4242244233211","424224423321","42422442333144","42422442333143","424224423331422","424224423331421","42422442333142","424224423331412","424224423331411","42422442333141","4242244233314","42422442332233","424224423322322","424224423322321","42422442332232","424224423322312","424224423322311","42422442332231","4242244233223"],"s12":["42422442331244","42422442331243","42422442331242","424224423312412","424224423312411","42422442331241","4242244233124","4242244233233","4242244233232","42422442332313","42422442332312","42422442332311","4242244233231","424224423323","4242244233424","4242244233423","42422442334222","42422442334221","4242244233422","4242244233421","424224423342","42422442331343","42422442331342","424224423313412","424224423313411","42422442331341","4242244233134","42422442334143","42422442334142","424224423341412","424224423341411","42422442334141","4242244233414"],"s13":["4242244233244","4242244233243","4242244233242","4242244233241","424224423324","42422442333134","42422442333133","42422442333132","42422442333131","4242244233313","4242244233434","4242244233433","4242244233432","4242244233431","424224423343"],"join":["4242244233111","424224423311","424224423312","424224423313","42422442331","424224423322","42422442332","424224423331","42422442333","424224423341","42422442334","4242244233"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==449 and sorted(sum(groups.values(),[]))==sorted(rows)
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
   if not re.match(r'^Q7_(LINEAGE|HF_(HASH|RECEIPT|ACCEPTED|UNVERIFIED)) even4_delivery4242244233',line):continue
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
