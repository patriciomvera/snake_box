#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--run}";group="${2:?exact selector}";case "$group" in map1|map2|map3|map4) ;; *) exit 64;; esac
test "$#" = 2
case "$mode" in --plan|--run) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$group" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);group=sys.argv[2];cases=json.loads((p/'cases.json').read_bytes());m=json.loads((p/'FINAL-MAP-SCOPE.json').read_bytes());sel=json.loads((p/'SELECTORS.json').read_bytes());assert m['selectors']==sel and m['cases']==cases and sorted(sum(sel.values(),[]))==sorted(cases) and len(sum(sel.values(),[]))==4;keys=sel[group];assert list(cases)==[f'fourth_map_{i}'for i in range(1,5)]
sha=lambda b:hashlib.sha256(b).hexdigest();parents=json.loads((p/'PARENTS.json').read_bytes());assert len(parents)==13 and parents[-1]['sha256']=='9006857ee12bb0ea691cf594efbe76093b044c2b58387deb43a99670546d6ad3'
priorSeal=p/'FIRST-U25-TRANSITION-COMPLETE.json';assert sha(priorSeal.read_bytes())==m['priorTransitionSealSHA']=='3a8046d5bda80f31bc4717f31fd57c5b7bbadc25e20cb716948d0a88692354c4';ps=json.loads(priorSeal.read_bytes());assert ps['complete'] and ps['allNodes']==33 and ps['edges']==32 and not ps['missing'] and not ps['duplicate'] and ps['target']==m['firstCompletedTarget']
second=p/'SECOND-U25-TRANSITION-COMPLETE.json';assert sha(second.read_bytes())==m['priorSecondSealSHA'];ss=json.loads(second.read_bytes());assert ss['complete'] and ss['allNodes']==23 and ss['edges']==22 and not ss['missing'] and not ss['duplicate'] and ss['target']==m['secondCompletedTarget'] and ss['inputCut']==1773 and ss['outputCut']==2547 and ss['outputRows']==3281 and len(ss['rowsExact'])==23 and all(x['guard'] and not set(x['axioms'])-{'propext','Classical.choice','Quot.sound'} for x in ss['rowsExact'])
r=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());assert r['root']['source']==parents[5]['sha256'];assert [x['source']for x in list(r['midpoints'].values())[:6]]==[x['sha256']for x in parents[6:12]]
for ak,x in [('root',r['root']),*r['midpoints'].items()]:
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
pv=json.loads((p/'actual/physical/verdict.json').read_bytes());pl=json.loads((p/'actual/physical/lineage.json').read_bytes());pa=json.loads((p/'actual/physical/audit.json').read_bytes());assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok' in pv['log'] and pl['rev']==pa['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and pl['sha256']==pa['sourceSHA']=='fe1363cc7779855d01ce0ddaca80ad4966af0391f9227cba90c95a9931ae1860' and sha((p/'actual/physical/verdict.json').read_bytes())==pa['verdictSHA']
outer=json.loads((p/'ACTUAL-OUTER-PINS.json').read_bytes());assert [x['source']for x in outer.values()]==[x['sha256']for x in parents[2:5]]
for ak,x in outer.items():
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
third=p/'THIRD-U25-TRANSITION-COMPLETE.json';assert sha(third.read_bytes())==m['priorThirdSealSHA']=='d62e8dc48a4fa59992ab6b4bf97d5c901976efb63d0a5504108c00921b4db200';tt=json.loads(third.read_bytes());assert tt['complete'] and tt['allNodes']==23 and tt['edges']==22 and not tt['missing'] and not tt['duplicate'] and tt['inputCut']==2547 and tt['outputCut']==3592 and tt['outputRows']==3548 and tt['target']==pathlib.Path(parents[-1]['path']).stem+'.H1' and len(tt['rowsExact'])==23 and all(x['guard'] and not set(x['axioms'])-{'propext','Classical.choice','Quot.sound'} for x in tt['rowsExact'])
import zipfile
q=p/'ACTUAL-THIRD-BALANCED-REPRESENTATIVE.json';zf=p/'ACTUAL-THIRD-BALANCED-REPRESENTATIVE.zip';assert sha(q.read_bytes())=='b922fcaabf8b025564ccbfc7f047602fbc885c6cc1ccffa1f4179d0c2c65a1b6' and sha(zf.read_bytes())=='2066f470f8b398462d1eb39ea50fbc55026d9ab13e6ed1dbd52950684d211be2';s3=json.loads(q.read_bytes());assert s3['exactAll6'] and not s3['duplicateCount'];pr=s3['rows'][0];c3=json.loads((p/'ACTUAL-THIRD-REPRESENTATIVE-SOURCE-SCOPE.json').read_bytes())['cases']['third_parent'];assert pr['key']=='third_parent' and pr['status'].startswith('ACTUAL accepted')and pr['guard']and pr['target']==tt['actualOriginalParent']['target']==c3['target'] and pr['sourceSHA']==tt['actualOriginalParent']['sourceSHA']==parents[-1]['sha256']==c3['sha256'] and pr['verdictSHA']==tt['actualOriginalParent']['verdictSHA'];assert c3['inputs']==[x['path']for x in parents[:-1]]
with zipfile.ZipFile(zf)as z:
 assert z.testzip() is None
 raw={}
 for f,h in pr['rawFileSHAs'].items():
  hits=[x for x in z.namelist()if x.endswith('/receipts/third_parent/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json']);assert sha(raw['verdict.json'])==pr['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and l['sha256']==c3['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and a['ok'];assert v['file']==c3['file'] and len(t['hypotheses'])==c3['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['checked']==pr['orderedAncestors'];assert a['checked'][:len(c3['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c3['inputs'])] and len(a['checked'])==len(c3['inputs'])+4
 assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert sha(raw[f])==h
import zipfile
sealfile=p/'ACTUAL-FOURTH-BALANCED-REPRESENTATIVE.json';zf=p/'ACTUAL-FOURTH-BALANCED-REPRESENTATIVE.zip';assert sha(sealfile.read_bytes())=='11e188ebb2595ab9c84600f430eb177bc2cdc832c02c67193fb20d2f02c6fc43' and sha(zf.read_bytes())=='96b7a36a1daf9ce7a7b0d00074793db83b80212e1eac9257d2a7aa1e185b6125';seal=json.loads(sealfile.read_bytes());ac=json.loads((p/'ACTUAL-REPRESENTATIVE-SOURCE-SCOPE.json').read_bytes())['cases'];assert seal['exactAll5'] and not seal['duplicateCount'] and [x['key']for x in seal['rows']]==list(ac)
known={x['path']:x['sha256']for x in parents}
with zipfile.ZipFile(zf)as z:
 assert z.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=ac[k];assert row['status'].startswith('ACTUAL accepted')and row['guard']and row['sourceSHA']==c['sha256']and row['target']==c['target']and all(x in known for x in c['inputs']);assert not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'}
  raw={}
  for f,h in row['rawFileSHAs'].items():
   hits=[x for x in z.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json']);assert sha(raw['verdict.json'])==row['verdictSHA']and v['ok']and v['verdict']=='accepted'and 'OMA guard: ok'in v['log']and l['sha256']==c['sha256']and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and not l['present'] and a['ok'];assert v['file']==c['file']and len(t.get('hypotheses',[]))==c['subgoals']and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['checked']==row['orderedAncestors'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])];assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert sha(raw[f])==h
  if c['subgoals']:
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
assert len(known)==17
rootSealFile=p/'ACTUAL-FOURTH-BALANCED-REMAINING-ROOTS.json';zf=p/'ACTUAL-FOURTH-BALANCED-REMAINING-ROOTS.zip';assert sha(rootSealFile.read_bytes())=='98afaa9a3a3e1823113b59a76d21ebcf5aabb8fef7b625567bbaedb501f3f7a6' and sha(zf.read_bytes())=='814e71a9f7d939a50bd9b45fd638bc883dbf522c6d58fe33d2f0d91d16585659';seal=json.loads(rootSealFile.read_bytes());assert seal['exactAll8'] and seal['duplicateCount']==0
rootcases=json.loads((p/'ACTUAL-REMAINING-ROOTS-SOURCE-SCOPE.json').read_bytes())['cases'];assert [x['key']for x in seal['rows']]==list(rootcases);new={};pins={x['path']:x['sha256']for x in json.loads((p/'CHAIN-PINS.json').read_bytes())}
with zipfile.ZipFile(zf)as z:
 assert z.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=rootcases[k];assert row['status'].startswith('ACTUAL accepted')and row['guard']and row['sourceSHA']==c['sha256']and row['target']==c['target']and all(x in known or x in new for x in c['inputs']) and c['requires']==[new[x]for x in c['inputs']if x in new];assert sha((p/c['file']).read_bytes())==pins[c['file']]==c['sha256'] and c['file']not in known and c['file']not in new
  raw={}
  for f,h in row['rawFileSHAs'].items():
   hits=[x for x in z.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json']);assert sha(raw['verdict.json'])==row['verdictSHA']and v['ok']and v['verdict']=='accepted'and 'OMA guard: ok'in v['log']and l['sha256']==c['sha256']and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'and not l['present']and a['ok'];assert v['file']==c['file']and len(t['hypotheses'])==c['subgoals']and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])and a['checked']==row['orderedAncestors'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])];assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert sha(raw[f])==h
  new[c['file']]=k
assert set(known)|set(new)==set(pins)
packet_scope=json.loads((p/'PACKET-SOURCE-SCOPE.json').read_bytes());pc=packet_scope['cases'];allkeys=set();allrows=0;allhints=0
for gr,exact in m['packetGroups'].items():
 zf=p/f'ACTUAL-PACKETS-{gr}.zip';sf=p/f'ACTUAL-PACKETS-{gr}.json';assert sha(zf.read_bytes())==exact['artifactSHA'] and sha(sf.read_bytes())==exact['sealSHA'];sg=json.loads(sf.read_bytes());assert sg['accepted']==sg['expected']==len(packet_scope['selectors'][gr]);assert [x['key']for x in sg['rows']]==packet_scope['selectors'][gr]
 with zipfile.ZipFile(zf)as z:
  assert z.testzip() is None
  for row in sg['rows']:
   k=row['key'];c=pc[k];assert k not in allkeys and row['status']=='ACTUAL accepted' and row['guard'] and row['sourceSHA']==c['sha256'] and row['target']==c['target'] and not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'};allkeys.add(k);assert row['rows']==c['rows'] and row['hints']==c['hints'];allrows+=c['rows'];allhints+=c['hints']
   raw={}
   for f,h in row['rawFileSHAs'].items():
    hits=[x for x in z.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
   v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json']);assert sha(raw['verdict.json'])==row['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and a['ok'];assert v['file']==c['file'] and not t.get('hypotheses') and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['checked']==row['orderedAncestors'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])] and len(a['checked'])==len(c['inputs'])+4
   assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
   for line in raw['checked.sha256'].decode().splitlines():
    h,f=line.split(maxsplit=1);assert sha(raw[f])==h
assert set(pc)==allkeys and allrows+400==m['rows']==1628 and allhints+800==m['hints']==15990
assert [cases[k]['range']for k in cases]==[[0,960],[960,1920],[1920,2880],[2880,3811]]
for k,c in cases.items():
 assert c['inputs'][:13]==[x['path']for x in parents] and all(x in known or x in new for x in c['inputs']) and not c['requires'];assert c['target'].rsplit('.H',1)[0]==pathlib.Path(c['inputs'][-1]).stem and c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and c['range'][0]<c['range'][1]<=3811;assert sha((p/c['file']).read_bytes())==c['sha256'] and len((p/c['file']).read_bytes())<=524288
 for i,x in enumerate(c['inputs']):
  b=(p/x).read_bytes();assert sha(b)==pins[x]
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
 assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in(p/c['file']).read_bytes()
 l=json.loads((p/'batch-lint-only.json').read_bytes())[k];assert l['ok']and l['file']==c['file']and not l.get('hypotheses')and l['prerequisite']==c['inputs'][-1]
 if k in keys:print('Q7_U25_FOURTH_BALANCED_MAP_PLAN',group,k,c['sha256'],c['target'],len(c['inputs']),c['range'],flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-fourth-balanced-maps-${group}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_FOURTH_BALANCED_MAPS_WORK $work"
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
clean_generated() {
 local fc="$run/FC" save statuses
 statuses="$(git -C "$fc" status --porcelain)"
 [[ -z "$statuses" ]] && return 0
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$'|grep -q .;then printf 'Unexpected FC changes:\n%s\n' "$statuses";return 1;fi
 save="$(mktemp -d "$run/generated.XXXXXXXX")"
 git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]]||mv "$fc/$d" "$save/$d";done
 test -z "$(git -C "$fc" status --porcelain)"
}
mapfile -t keys < <(python3 -I -c 'import json,sys;print(*json.load(open(sys.argv[1]))[sys.argv[2]],sep="\n")' "$pkg/SELECTORS.json" "$group")
mkdir "$work/receipts"
for key in "${keys[@]}"; do
 clean_generated || exit 3
 python3 -I - "$pkg" "$work" "$key" <<'PYREQ'
import pathlib,json,sys,hashlib,re
p,w=map(pathlib.Path,sys.argv[1:3]);key=sys.argv[3];cases=json.loads((p/'cases.json').read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
for req in cases[key]['requires']:
 c=cases[req];d=w/'receipts'/req;v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==c['sha256'] and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])];assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for row in (d/'checked.sha256').read_text().splitlines():
  h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
PYREQ
 echo "Q7_U25_FOURTH_BALANCED_MAPS_BEGIN $key $(date -u)"
 rc=0
 sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,GIT_CONFIG_GLOBAL,GIT_CONFIG_NOSYSTEM,GIT_NO_LAZY_FETCH,OMA_PINNED_LOCAL systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" GROUP="$key" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/$key.log" 2>&1 || rc=$?
 cat "$work/$key.log"
 python3 -I - "$pkg" "$work" "$run" "$key" "$rc" <<'PYRECEIPT'
import pathlib,sys,gzip,base64,hashlib,json,re,shutil
pkg,work,run=map(pathlib.Path,sys.argv[1:4]);key=sys.argv[4];rc=int(sys.argv[5]);dirs=list(run.glob('result.*/'+key));sha=lambda b:hashlib.sha256(b).hexdigest();c=json.loads((pkg/'cases.json').read_bytes())[key]
if dirs:
 assert len(dirs)==1
 p=dirs[0];d=work/'receipts'/key;d.mkdir(exist_ok=False)
 for f in ['verdict.json','check.log','lint.log','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
  x=p/f
  if not x.is_file():continue
  b=x.read_bytes();y=d/f;y.parent.mkdir(exist_ok=True);y.write_bytes(b);s=base64.b64encode(gzip.compress(b,mtime=0)).decode();chunks=[s[i:i+1800]for i in range(0,len(s),1800)]
  print('Q7_U25_FOURTH_BALANCED_MAPS_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_FOURTH_BALANCED_MAPS_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_FOURTH_BALANCED_MAPS_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_FOURTH_BALANCED_MAPS_ALL_ACCEPTED
