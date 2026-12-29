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
url='https://raw.githubusercontent.com/patriciomvera/snake_box/02bcdef00d61fcde47eacc453a22e82936f52fe9/checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244232/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 if os.getenv('DRY_PACKAGE') and os.getenv('VERIFY_ONLY')=='1':
  return (Path(os.environ['DRY_PACKAGE'])/f).read_bytes()
 return subprocess.check_output(['curl','-q','--proto','=https','--max-time','80','--retry','7','--retry-all-errors','-fsSL',url+f])
def fixed(f,h):
 b=get(f);assert sha(b)==h,f
 return b
import base64,gzip,re
raw=fixed('kit/SHA256SUMS','16e327b04904ff9f4cbae74d116e3f6d35bd800279dbcf910673d7592dca3e6e')
pins={f:h for h,f in (l.split()for l in raw.decode().splitlines())}
scope=json.loads(fixed('kit/scope.json',pins['scope.json']))
cases=json.loads(fixed('kit/cases.json',pins['cases.json']))
rows=scope['rows'];pin=scope['checker'];groups={"s1":["424224423212243","424224423212242","4242244232122412","4242244232122411","424224423212241","42422442321224","424224423212234","424224423212233","424224423212232","4242244232122312","4242244232122311","424224423212231","42422442321223","424224423212224","424224423212223","4242244232122222","4242244232122221","424224423212222","4242244232122213","4242244232122212","4242244232122211","424224423212221","42422442321222","424224423212213","4242244232122123","4242244232122122","4242244232122121","424224423212212","4242244232122113","42422442321221122","42422442321221121","4242244232122112","4242244232122111","424224423212211","42422442321221","4242244232122"],"s2":["42422442322343","424224423223423","424224423223422","424224423223421","42422442322342","42422442322341","4242244232234","424224423223343","424224423223342","424224423223341","42422442322334","42422442322333","42422442322332","424224423223312","424224423223311","42422442322331","4242244232233","42422442322324","42422442322323","42422442322322","424224423223212","424224423223211","42422442322321","4242244232232","42422442322314","42422442322313","42422442322312","424224423223113","424224423223112","424224423223111","42422442322311","4242244232231","424224423223"],"s3":["4242244232244","42422442322433","42422442322432","424224423224313","424224423224312","424224423224311","42422442322431","4242244232243","42422442322423","42422442322422","42422442322421","4242244232242","42422442322414","424224423224133","424224423224132","424224423224131","42422442322413","424224423224123","424224423224122","4242244232241212","4242244232241211","424224423224121","42422442322412","424224423224113","4242244232241123","4242244232241122","4242244232241121","424224423224112","424224423224111","42422442322411","4242244232241","424224423224","424224423212143","424224423212142","424224423212141","42422442321214"],"s4":["42422442324244","42422442324243","424224423242422","424224423242421","42422442324242","42422442324241","4242244232424","42422442324234","424224423242332","424224423242331","42422442324233","42422442324232","424224423242312","424224423242311","42422442324231","4242244232423","42422442324223","42422442324222","424224423242212","424224423242211","42422442324221","4242244232422","42422442324214","424224423242132","424224423242131","42422442324213","42422442324212","424224423242112","424224423242111","42422442324211","4242244232421","424224423242","424224423213123","424224423213122","424224423213121","42422442321312"],"s5":["42422442323143","42422442323142","42422442323141","4242244232314","42422442323133","424224423231322","424224423231321","42422442323132","424224423231312","424224423231311","42422442323131","4242244232313","42422442323123","42422442323122","42422442323121","4242244232312","424224423231142","424224423231141","42422442323114","424224423231133","4242244232311322","4242244232311321","424224423231132","424224423231131","42422442323113","42422442323112","424224423231112","424224423231111","42422442323111","4242244232311","424224423231","42422442322123","42422442322122","42422442322121","4242244232212"],"s6":["4242244232413","42422442324124","424224423241233","424224423241232","424224423241231","42422442324123","42422442324122","424224423241212","424224423241211","42422442324121","4242244232412","42422442324114","4242244232411342","4242244232411341","424224423241134","4242244232411332","4242244232411331","424224423241133","424224423241132","424224423241131","42422442324113","42422442324112","424224423241113","4242244232411122","4242244232411121","424224423241112","424224423241111","42422442324111","4242244232411","424224423241","42422442322113","42422442322112","424224423221112","424224423221111","42422442322111","4242244232211"],"s7":["42422442323243","42422442323242","42422442323241","4242244232324","42422442323233","42422442323232","424224423232312","424224423232311","42422442323231","4242244232323","42422442323223","42422442323222","42422442323221","4242244232322","42422442323214","424224423232132","424224423232131","42422442323213","42422442323212","424224423232113","4242244232321122","4242244232321121","424224423232112","424224423232111","42422442323211","4242244232321","424224423232","4242244232121342","4242244232121341","424224423212134","4242244232121332","4242244232121331","424224423212133","424224423212132","424224423212131","42422442321213"],"s8":["424224423213243","4242244232132422","4242244232132421","424224423213242","42422442321324132","42422442321324131","4242244232132413","4242244232132412","4242244232132411","424224423213241","42422442321324","424224423213233","424224423213232","424224423213231","42422442321323","424224423213223","424224423213222","4242244232132212","4242244232132211","424224423213221","42422442321322","424224423213213","424224423213212","424224423213211","42422442321321","4242244232132","4242244232121242","4242244232121241","424224423212124","424224423212123","4242244232121223","4242244232121222","4242244232121221","424224423212122","424224423212121","42422442321212"],"s9":["4242244232344","42422442323433","424224423234322","424224423234321","42422442323432","424224423234312","424224423234311","42422442323431","4242244232343","42422442323423","424224423234223","424224423234222","424224423234221","42422442323422","424224423234213","424224423234212","424224423234211","42422442323421","4242244232342","42422442323413","42422442323412","42422442323411","4242244232341","424224423234","424224423211243","424224423211242","424224423211241","42422442321124","424224423211232","424224423211231","42422442321123","424224423211222","424224423211221","42422442321122","42422442321121","4242244232112"],"s10":["42422442322242","42422442322241","4242244232224","42422442322233","424224423222323","4242244232223222","4242244232223221","424224423222322","424224423222321","42422442322232","424224423222312","424224423222311","42422442322231","4242244232223","4242244232222","42422442322214","42422442322213","42422442322212","424224423222112","424224423222111","42422442322211","4242244232221","424224423222","4242244232121143","4242244232121142","4242244232121141","424224423212114","4242244232121132","4242244232121131","424224423212113","4242244232121123","4242244232121122","4242244232121121","424224423212112","424224423212111","42422442321211"],"s11":["424224423213134","4242244232131333","42422442321313322","42422442321313321","4242244232131332","4242244232131331","424224423213133","42422442321313242","42422442321313241","4242244232131324","42422442321313233","42422442321313232","42422442321313231","4242244232131323","4242244232131322","4242244232131321","424224423213132","4242244232131312","4242244232131311","424224423213131","42422442321313","4242244232434","42422442324333","42422442324332","42422442324331","4242244232433","4242244232432","42422442324314","42422442324313","424224423243122","424224423243121","42422442324312","42422442324311","4242244232431","424224423243"],"s12":["4242244232444","42422442324434","42422442324433","42422442324432","42422442324431","4242244232443","4242244232442","424224423244142","424224423244141","42422442324414","424224423244132","424224423244131","42422442324413","424224423244122","424224423244121","42422442324412","424224423244112","424224423244111","42422442324411","4242244232441","424224423244","42422442321424","424224423214233","424224423214232","4242244232142313","4242244232142312","4242244232142311","424224423214231","42422442321423","42422442321422","424224423214212","424224423214211","42422442321421","4242244232142"],"s13":["42422442322134","424224423221332","424224423221331","42422442322133","424224423221324","424224423221323","4242244232213222","4242244232213221","424224423221322","4242244232213212","4242244232213211","424224423221321","42422442322132","424224423221313","424224423221312","4242244232213112","4242244232213111","424224423221311","42422442322131","4242244232213","42422442321134","424224423211332","424224423211331","42422442321133","424224423211323","424224423211322","424224423211321","42422442321132","424224423211312","424224423211311","42422442321131","4242244232113"],"s14":["42422442321144","424224423211434","4242244232114332","4242244232114331","424224423211433","424224423211432","424224423211431","42422442321143","424224423211422","424224423211421","42422442321142","424224423211414","4242244232114132","4242244232114131","424224423211413","424224423211412","424224423211411","42422442321141","4242244232114","4242244232333","42422442323322","42422442323321","4242244232332","42422442323314","424224423233132","424224423233131","42422442323313","42422442323312","42422442323311","4242244232331","424224423233"],"s15":["424224423214144","424224423214143","424224423214142","4242244232141412","4242244232141411","424224423214141","42422442321414","424224423214132","424224423214131","42422442321413","42422442321412","424224423214114","4242244232141132","4242244232141131","424224423214113","424224423214112","424224423214111","42422442321411","4242244232141","42422442321114","42422442321113","424224423211122","424224423211121","42422442321112","424224423211114","424224423211113","424224423211112","424224423211111","42422442321111","4242244232111"],"s16":["42422442321334","424224423213332","424224423213331","42422442321333","424224423213324","424224423213323","4242244232133222","4242244232133221","424224423213322","4242244232133212","4242244232133211","424224423213321","42422442321332","424224423213313","424224423213312","424224423213311","42422442321331","4242244232133","42422442321433","424224423214323","424224423214322","424224423214321","42422442321432","424224423214313","424224423214312","424224423214311","42422442321431","4242244232143","42422442321244","42422442321243","42422442321242","424224423212413","424224423212412","424224423212411","42422442321241","4242244232124"],"s17":["42422442321443","42422442321442","424224423214413","4242244232144123","4242244232144122","4242244232144121","424224423214412","424224423214411","42422442321441","4242244232144","42422442322144","424224423221432","424224423221431","42422442322143","42422442322142","424224423221413","424224423221412","424224423221411","42422442322141","4242244232214","4242244232131132","4242244232131131","424224423213113","4242244232131123","4242244232131122","4242244232131121","424224423213112","424224423213111","42422442321311","42422442321233","42422442321232","424224423212313","424224423212312","424224423212311","42422442321231","4242244232123"],"s18":["424224423213143","4242244232131423","4242244232131422","4242244232131421","424224423213142","4242244232131412","4242244232131411","424224423213141","42422442321314","42422442321343","42422442321342","424224423213413","424224423213412","424224423213411","42422442321341","4242244232134"],"join":["424224423211","4242244232121","424224423212","4242244232131","424224423213","424224423214","42422442321","424224423221","42422442322","42422442323","42422442324","4242244232"]}
assert pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert len(rows)==618 and sorted(sum(groups.values(),[]))==sorted(rows)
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
   if not re.match(r'^Q7_(LINEAGE|HF_(HASH|RECEIPT|ACCEPTED|UNVERIFIED)) even4_delivery4242244232',line):continue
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
