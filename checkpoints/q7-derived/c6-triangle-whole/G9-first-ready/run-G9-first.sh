#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?G9_physical|G9_lower_half|G9_upper_half}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in G9_physical|G9_lower_half|G9_upper_half) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'G9_physical': '407315dd2c5c88cf28a00edbf7b31e9fb4f12a2f963b14e3f018f9743338404c', 'G9_lower_half': '5c2e9f0e7b67e1c67db6d92f37c2eaffe315bae7502fc45e1263dc309cccd026', 'G9_upper_half': '26d57485afcdec6110da97feded0e3a2b4702e4de287053993657c98aab884ce'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals']=={'G9_physical': 0, 'G9_lower_half': 2, 'G9_upper_half': 2}[key] and (p/c['file']).stat().st_size<=524288
parents=json.loads((p/'PARENTS.json').read_text());assert c['inputs']==[a['path'] for a in parents]
for i,a in enumerate(parents):
 b=(p/a['path']).read_bytes();assert sha(b)==a['sha256']
 if i:assert ('import OMAReductions.R_'+pathlib.Path(parents[i-1]['path']).stem.replace('.','_')+'\n').encode() in b
b=(p/c['file']).read_bytes();assert ('import OMAReductions.R_'+pathlib.Path(parents[-1]['path']).stem.replace('.','_')+'\n').encode() in b
l=json.loads((p/(key+'-lint-only.json')).read_bytes());assert l['ok'] and len(l.get('hypotheses',[]))==c['subgoals'] and l['file']==c['file']
print('Q7_C6_PLAN',key,c['sha256'],c['target'],*(x['sha256']for x in parents),flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# A source-only plan is intentionally not a dispatch entitlement.
if [[ "$mode" == --run ]]; then
  python3 -I - "$pkg" <<'PYGATE'
import sys,pathlib,json,re,hashlib,urllib.request
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'ROOT-ACCEPTED.json').read_text())
assert re.fullmatch('[0-9a-f]{40}',r['ref']) and r['path'].startswith('checkpoints/q7-derived/c6-triangle-whole/')
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+r['ref']+'/'+r['path'].rstrip('/')+'/'
get=lambda f:urllib.request.urlopen(base+f,timeout=60).read()
sha=lambda b:hashlib.sha256(b).hexdigest()
v0=get('verdict.json');assert sha(v0)==r['verdict_sha256'];v=json.loads(v0)
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']=='c823857c8b43bfa81fd3f00c2738e6eb42d20320cc08b824c4ee5b8f87e051c4' and not l['present']
a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==6
h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode());assert h==['2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a','594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa']
assert 'Client exit 0'in get('check.log').decode()
print('ACTUAL_ROOT_RECEIPT_GATE_OK',sha(v0),flush=True)
PYGATE
  python3 -I - "$pkg" <<'PYGROUP'
import sys,pathlib,json,re,hashlib,urllib.request
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'GROUPS-ACCEPTED.json').read_text())
assert re.fullmatch('[0-9a-f]{40}',r['ref']) and r['path'].startswith('checkpoints/q7-derived/c6-triangle-whole/')
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+r['ref']+'/'+r['path'].rstrip('/')+'/'
get=lambda f:urllib.request.urlopen(base+f,timeout=60).read()
sha=lambda b:hashlib.sha256(b).hexdigest()
v0=get('verdict.json');assert sha(v0)==r['verdict_sha256'];v=json.loads(v0)
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']=='5b2ada79471bb634a5b88c983b627151e6246834bd624f33c90086e9c31a1241' and not l['present']
a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==7
h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode());assert h==['2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a','594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa','c823857c8b43bfa81fd3f00c2738e6eb42d20320cc08b824c4ee5b8f87e051c4']
assert 'Client exit 0'in get('check.log').decode()
print('ACTUAL_GROUPS_RECEIPT_GATE_OK',sha(v0),flush=True)
PYGROUP
  python3 -I - "$pkg" <<'PYG33'
import sys,pathlib,json,re,hashlib,urllib.request
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'G79-ACCEPTED.json').read_text())
assert re.fullmatch('[0-9a-f]{40}',r['ref']) and r['path'].startswith('checkpoints/q7-derived/c6-triangle-whole/')
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+r['ref']+'/'+r['path'].rstrip('/')+'/'
get=lambda f:urllib.request.urlopen(base+f,timeout=60).read()
sha=lambda b:hashlib.sha256(b).hexdigest()
v0=get('verdict.json');assert sha(v0)==r['verdict_sha256'];v=json.loads(v0)
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']=='67a945e6b779d09cf32ea31629aec10fa100d2af4d7e9a5d07a35d28c25db384' and not l['present']
a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==8
h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode());assert h==['2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a','594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa','c823857c8b43bfa81fd3f00c2738e6eb42d20320cc08b824c4ee5b8f87e051c4','5b2ada79471bb634a5b88c983b627151e6246834bd624f33c90086e9c31a1241']
assert 'Client exit 0'in get('check.log').decode()
print('ACTUAL_G79_RECEIPT_GATE_OK',sha(v0),flush=True)
PYG33
  python3 -I - "$pkg" <<'PYG9'
import sys,pathlib,json,re,hashlib,urllib.request
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'G9-ROOT-ACCEPTED.json').read_text())
assert re.fullmatch('[0-9a-f]{40}',r['ref']) and r['path'].startswith('checkpoints/q7-derived/c6-triangle-whole/')
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+r['ref']+'/'+r['path'].rstrip('/')+'/'
get=lambda f:urllib.request.urlopen(base+f,timeout=60).read()
sha=lambda b:hashlib.sha256(b).hexdigest()
v0=get('verdict.json');assert sha(v0)==r['verdict_sha256'];v=json.loads(v0)
assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in axes)
l=json.loads(get('tests/lineage.json'));assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']=='3f007e0d369578aaef076d4f4689c58b42c1d54f0904327f4b9ecccbb5de74d9' and not l['present']
a=json.loads(get('tests/ancestors.json'));assert a['ok'] and len(a['checked'])==9
h=re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',get('lint.log').decode());assert h==['2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a','594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa','c823857c8b43bfa81fd3f00c2738e6eb42d20320cc08b824c4ee5b8f87e051c4','5b2ada79471bb634a5b88c983b627151e6246834bd624f33c90086e9c31a1241','67a945e6b779d09cf32ea31629aec10fa100d2af4d7e9a5d07a35d28c25db384']
assert 'Client exit 0'in get('check.log').decode()
print('ACTUAL_G9_ROOT_RECEIPT_GATE_OK',sha(v0),flush=True)
PYG9
fi

# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="$(mktemp -d /tmp/q7-c6-half.XXXXXXXX)";echo "Q7_C6_WORK $work"
export HOME="$work/home";mkdir -p "$HOME" "$work/run"
export PATH="$HOME/.elan/bin:$PATH"
# Exact proven C4 transport reconstruction: 15 pinned public blobs +184 immutable metadata objects.
# Fetch only pinned files from the user's public checkpoint; no upstream Git transport at runtime.
offline="$work/pinned-oma"; vendor="$work/oma-vendor"; metadata="$work/oma-metadata"; mkdir -p "$vendor" "$metadata"
python3 -I - "$pkg" "$work" <<'PYVENDOR'
import concurrent.futures,subprocess,hashlib,sys,pathlib
pkg,work=map(pathlib.Path,sys.argv[1:]);base='https://raw.githubusercontent.com/patriciomvera/snake_box/618dd9f339fd497b0e42d5f1ad7c861c523f9081/checkpoints/q7-c4-42222-recovery/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def retrieve(item):
 rel,h=item;dest=work/rel;dest.parent.mkdir(parents=True,exist_ok=True);subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+rel,'-o',str(dest)],check=True);b=dest.read_bytes();assert sha(b)==h,rel;return rel,len(b)
fixed=[('prepare-oma-offline.sh','bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc'),('oma-metadata/chunks.sha256','8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2'),('oma-metadata/objects.txt','fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5')]
with concurrent.futures.ThreadPoolExecutor(4) as e:initial=list(e.map(retrieve,fixed))
rows=[line.split() for line in (pkg/'oma-objects.txt').read_text().splitlines()];assert len(rows)==15
items=[('oma-vendor/'+name,digest)for blob,digest,name in rows]
chunks=[line.split()for line in (work/'oma-metadata/chunks.sha256').read_text().splitlines()];assert len(chunks)==9 and all(name==f'part-{i:02d}.b64'for i,(_,name)in enumerate(chunks));items.extend(('oma-metadata/'+name,digest)for digest,name in chunks)
with concurrent.futures.ThreadPoolExecutor(6) as e:done=list(e.map(retrieve,items))
print('Q7_HF_OFFLINE_VENDOR_VERIFIED',len(initial)+len(done),sum(n for _,n in initial+done),flush=True)
PYVENDOR
bash "$work/prepare-oma-offline.sh" "$vendor" "$pkg/oma-objects.txt" "$offline" "$metadata"
export GIT_NO_LAZY_FETCH=1
test "$(git -C "$offline" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519

export OMA_PINNED_LOCAL="$offline"
run="$work/run"
if [[ "$mode" == --verify-only ]]; then
  mkdir "$work/static"
  cp -a "$offline" "$work/static/oma"
  python3 -I - "$pkg" "$key" "$work/static/oma" <<'PYSTATIC'
import pathlib,sys,json,shutil
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];oma=pathlib.Path(sys.argv[3]);c=json.loads((p/'cases.json').read_text())[key]
for f in c['inputs']:
 d=oma/'reductions'/pathlib.Path(f).name;assert not d.exists();shutil.copyfile(p/f,d)
d=oma/c['file'];assert not d.exists();shutil.copyfile(p/c['file'],d)
print(c['file'])
PYSTATIC
  f="$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))[sys.argv[2]]["file"])' "$pkg/cases.json" "$key")"
  (cd "$work/static/oma";OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 bash tools/check.sh "$f" "$work/static/lint.json" --batch-lint-only)
  echo Q7_C6_OFFLINE_LINT_OK
  exit 0
fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh;fi
fi
if ! command -v elan >/dev/null;then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# cold worker cache restored solely with official pinned commands; no duplicated prior proof roots.
bash "$pkg/check-leaves-local-transport.sh" probe "$run"
bash "$pkg/check-leaves-local-transport.sh" warm "$run"
echo "Q7_C6_BEGIN $key $(date -u)"
rc=0
export GROUP="$key" RUN="$run" PKG="$pkg"
test -x /usr/bin/time
sudo -n --preserve-env=GROUP,RUN,PKG,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" /usr/bin/time -v -o "$work/metrics.txt" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
cat "$work/metrics.txt"
cat "$work/check.log"
python3 -I - "$run" "$key" "$rc" <<'PYRECEIPT'
import pathlib,sys,gzip,base64,hashlib,json
run=pathlib.Path(sys.argv[1]);key=sys.argv[2]
dirs=list(run.glob('result.*/'+key))
if dirs:
 assert len(dirs)==1
 p=dirs[0]
 for f in ['verdict.json','check.log','lint.log','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
  x=p/f
  if not x.is_file():continue
  b=x.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode();chunks=[s[i:i+1800]for i in range(0,len(s),1800)]
  print('Q7_C6_RAW_FILE',key,f,len(b),hashlib.sha256(b).hexdigest(),len(chunks),flush=True)
  for i,c in enumerate(chunks,1):print('Q7_C6_RAW_CHUNK',key,f,i,len(chunks),c,flush=True)
print('Q7_C6_END',key,sys.argv[3],flush=True)
PYRECEIPT
exit "$rc"
