#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?exact inherited_range_1..4}"; case "$key" in inherited_range_1|inherited_range_2|inherited_range_3|inherited_range_4) ;; *) exit 64;; esac
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
expected={'inherited_range_1': '8ae6240c5ceb8b1ef57dd62277cb125ca6284c12db0db9b6461ee4fca71bf34b', 'inherited_range_2': 'a17944bb8bd801745413f1052735a75427d265e3b74beb733e5447f332dee3ff', 'inherited_range_3': 'edc25349a4f7543c81de89b0d857f221645fcb2049ebad6f4300c1c4f45c5d0e', 'inherited_range_4': 'deee0fe378ca1028c217173e9e473e1e155ebdf343a66418cd086ae3761c4a16'};assert c['sha256']==expected[key] and sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals']==0 and (p/c['file']).stat().st_size<=524288
parents=json.loads((p/'PARENTS.json').read_text());assert c['inputs']==[x['path']for x in parents] and len(parents)==15
r=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());assert r['root']['source']==parents[5]['sha256'];assert [x['source']for x in r['midpoints'].values()]==[x['sha256']for x in parents[6:13]]
for ak,x in [('root',r['root']),*r['midpoints'].items()]:
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
pv=json.loads((p/'actual/physical/verdict.json').read_bytes());pl=json.loads((p/'actual/physical/lineage.json').read_bytes());pa=json.loads((p/'actual/physical/audit.json').read_bytes());assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok' in pv['log'] and pl['rev']==pa['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and pl['sha256']==pa['sourceSHA']=='fe1363cc7779855d01ce0ddaca80ad4966af0391f9227cba90c95a9931ae1860' and sha((p/'actual/physical/verdict.json').read_bytes())==pa['verdictSHA']
outer=json.loads((p/'ACTUAL-OUTER-PINS.json').read_bytes());assert [x['source']for x in outer.values()]==[x['sha256']for x in parents[2:5]]
for ak,x in outer.items():
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
va=json.loads((p/'actual/v5/audit.json').read_bytes());vv=json.loads((p/'actual/v5/verdict.json').read_bytes());vl=json.loads((p/'actual/v5/lineage.json').read_bytes());assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log'] and va['sourceSHA']==vl['sha256']==parents[-2]['sha256']=='53ab63b1babe7c01a27d7505a85792a7142c966e544ce2c482673cf8b4dca562' and va['checker']==vl['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and sha((p/'actual/v5/verdict.json').read_bytes())==va['verdictSHA']=='679aa44fe7d1123df553f9187b602a96349716e0551f7b031ead2edbf11719d8'
ia=json.loads((p/'actual/inherited_root/audit.json').read_bytes());iv=json.loads((p/'actual/inherited_root/verdict.json').read_bytes());il=json.loads((p/'actual/inherited_root/lineage.json').read_bytes());assert iv['ok'] and iv['verdict']=='accepted' and 'OMA guard: ok' in iv['log'] and ia['sourceSHA']==il['sha256']==parents[-1]['sha256']=='9de703f15b64c5c65a01aa23db4feb49a3fc9f8d765fa5c62690970d49360680' and ia['checker']==il['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and sha((p/'actual/inherited_root/verdict.json').read_bytes())==ia['verdictSHA']=='590e0bebd3e4ea1eb9ad0de03beb047e470150e78d9790c808ea9d5f27f4e831'
for i,x in enumerate(parents):
 b=(p/x['path']).read_bytes();assert sha(b)==x['sha256']
 if i:assert ('import OMAReductions.R_'+pathlib.Path(parents[i-1]['path']).stem.replace('.','_')+'\n').encode()in b
assert ('import OMAReductions.R_'+pathlib.Path(parents[-1]['path']).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
l=json.loads((p/'batch-lint-only.json').read_bytes())[key];assert l['ok']and l['file']==c['file']and not l.get('hypotheses')
print('Q7_U25_INHERITED_RANGE_TERMINAL_V3_PLAN',key,c['sha256'],c['target'],*(x['sha256']for x in parents),flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-inherited-terminal-${key}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_INHERITED_RANGE_TERMINAL_WORK $work"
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
  echo Q7_U25_INHERITED_RANGE_TERMINAL_OFFLINE_LINT_OK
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
echo "Q7_U25_INHERITED_RANGE_TERMINAL_BEGIN $key $(date -u)"
rc=0
sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,GIT_CONFIG_GLOBAL,GIT_CONFIG_NOSYSTEM,GIT_NO_LAZY_FETCH,OMA_PINNED_LOCAL systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" GROUP="$key" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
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
  print('Q7_U25_INHERITED_RANGE_TERMINAL_RAW_FILE',key,f,len(b),hashlib.sha256(b).hexdigest(),len(chunks),flush=True)
  for i,c in enumerate(chunks,1):print('Q7_U25_INHERITED_RANGE_TERMINAL_RAW_CHUNK',key,f,i,len(chunks),c,flush=True)
print('Q7_U25_INHERITED_RANGE_TERMINAL_END',key,sys.argv[3],flush=True)
PYRECEIPT
exit "$rc"
