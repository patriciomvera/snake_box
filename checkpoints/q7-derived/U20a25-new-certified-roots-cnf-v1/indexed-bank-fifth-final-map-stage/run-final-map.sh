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
p=pathlib.Path(sys.argv[1]);group=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();m=J('FINAL-MAP-SCOPE.json');cases=J('cases.json');sel=J('SELECTORS.json');keys=list(cases);assert keys==m['keys']==[f'fifth_map_{i}'for i in range(1,5)] and m['cases']==cases and m['selectors']==sel and sorted(sum(sel.values(),[]))==sorted(keys) and len(sum(sel.values(),[]))==4 and all(len(v)==1 for v in sel.values())
ps=J('PARENTS.json');assert len(ps)==13 and ps[-1]['sha256']=='d5b01e8b7e1e753d40585d10b7d0d5f813224a0e1457ee18bcb54b785693a0fe'
for i,x in enumerate(ps):
 b=(p/x['path']).read_bytes();assert sha(b)==x['sha256'] and len(b)<=524288
 if i:assert ('import OMAReductions.R_'+pathlib.Path(ps[i-1]['path']).stem.replace('.','_')+'\n').encode()in b
x=J('FOURTH-U25-TRANSITION-COMPLETE.json');assert sha((p/'FOURTH-U25-TRANSITION-COMPLETE.json').read_bytes())==m['priorFourthSealSHA']=='7e61417d438e36caf2957eff8392e0c27d7b983de443b0da685d61a3f98cea93';assert x['complete'] and x['allNodes']==27 and x['edges']==26 and not x['missing'] and not x['duplicate'] and x['inputCut']==3592 and x['outputCut']==5220 and x['outputRows']==3811 and len(x['rowsExact'])==27 and len({r['target']for r in x['rowsExact']})==27 and all(r['guard'] and r['status'].startswith('ACTUAL accepted') and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}for r in x['rowsExact']);assert x['target'].startswith(pathlib.Path(ps[-3]['path']).stem+'.H1')
r=J('ACTUAL-ANCESTOR-PINS.json');assert r['root']['source']==ps[5]['sha256'] and [x['source']for x in r['midpoints'].values()]==[x['sha256']for x in ps[6:11]]
o=J('ACTUAL-OUTER-PINS.json');assert [x['source']for x in o.values()]==[x['sha256']for x in ps[2:5]]
for k,v in [('root',r['root']),*r['midpoints'].items(),*o.items()]:
 vv=J('actual/'+k+'/verdict.json');ll=J('actual/'+k+'/lineage.json');assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and ll['sha256']==v['source'] and sha((p/'actual'/k/'verdict.json').read_bytes())==v['verdictSHA'] and not set(z.strip()for z in re.search(r'depends on axioms:\s*\[([^\]]*)\]',vv['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
pv=J('actual/physical/verdict.json');pl=J('actual/physical/lineage.json');pa=J('actual/physical/audit.json');assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok'in pv['log'] and pl['rev']==pa['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and pl['sha256']==pa['sourceSHA']=='fe1363cc7779855d01ce0ddaca80ad4966af0391f9227cba90c95a9931ae1860' and sha((p/'actual/physical/verdict.json').read_bytes())==pa['verdictSHA']

import zipfile
q=J('ACTUAL-FIFTH-OUTER-MIDPOINT.json');oc=J('OUTER-CASE.json');z=p/'U25-fifth-midpoint-52465557602.zip';assert sha((p/'ACTUAL-FIFTH-OUTER-MIDPOINT.json').read_bytes())=='34edbd00f68afe7eb70bd2552e3e1c98edcf9950ca9a166b9836d55ade9f742b' and sha(z.read_bytes())==q['artifactSHA']=='9a92ec81108406c39207a87ac17dc1536d374015d803d5787069be2548e17615';assert q['guard'] and q['sourceSHA']==oc['sha256']==ps[-2]['sha256'] and q['target']==oc['target'] and oc['inputs']==[x['path']for x in ps[:-2]] and q['inputCut']==5220 and q['mid']==6534 and q['outputCut']==7962
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for f,h in q['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/fifth_outer_midpoint/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==oc['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==q['verdictSHA'];assert v['file']==oc['file'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==q['orderedAncestors'] and aa['checked'][:len(oc['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(oc['inputs'])] and len(aa['checked'])==len(oc['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
q=J('ACTUAL-FIFTH-INNER-MIDPOINT.json');oc=J('INNER-CASE.json');z=p/'U25-fifth-inner-midpoint-52468158532.zip';assert sha((p/'ACTUAL-FIFTH-INNER-MIDPOINT.json').read_bytes())=='68a80f0b3e65b53c03b6223517440cb3f9be2af7c6dcb4c922531ba719479f2d' and sha(z.read_bytes())==q['artifactSHA']=='bb28710e2f62f566eb5419c782024cda957e17dff2a5299bc7e3db42ec751b84';assert q['guard'] and q['sourceSHA']==oc['sha256']==ps[-1]['sha256'] and q['target']==oc['target'] and oc['inputs']==[x['path']for x in ps[:-1]] and q['inputCut']==5220 and q['mid']==5936 and q['outputCut']==6534
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for f,h in q['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/fifth_inner_midpoint/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==oc['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==q['verdictSHA'];assert v['file']==oc['file'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==q['orderedAncestors'] and aa['checked'][:len(oc['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(oc['inputs'])] and len(aa['checked'])==len(oc['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])

seal=J('ACTUAL-FIFTH-BALANCED-REPRESENTATIVE.json');z=p/'U25-fifth-representative-52470848533.zip';ac=J('REPRESENTATIVE-CASES.json');assert sha((p/'ACTUAL-FIFTH-BALANCED-REPRESENTATIVE.json').read_bytes())=='3b132b259f915949599c81c30ee6d4f49648439b6a8f73726b64081fc0ed66f2' and sha(z.read_bytes())==seal['artifactSHA']=='caabaa7e584a53c811f1767def6a0e92fcc516772006450cbc45fc1467a25294' and seal['exactAll5'] and not seal['duplicateCount'] and len(seal['rows'])==5
known={x['path']:x['sha256']for x in ps}
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=ac[k];assert row['guard'] and row['status'].startswith('ACTUAL accepted') and row['target']==c['target'] and row['sourceSHA']==c['sha256'] and all(x in known for x in c['inputs']);raw={}
  for f,h in row['rawFileSHAs'].items():
   matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
  if c['subgoals']:
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
assert len(known)==17
seal=J('ACTUAL-FIFTH-BALANCED-REMAINING-ROOTS.json');z=p/'U25-fifth-remaining-roots-52475304196.zip';ac=J('REMAINING-ROOT-CASES.json');assert sha((p/'ACTUAL-FIFTH-BALANCED-REMAINING-ROOTS.json').read_bytes())=='5d4eecb9820b4a3f84ffc43d67cd4336e9cfb111d7c7fca75c3e47a6bfae87dd' and sha(z.read_bytes())==seal['artifactSHA']=='3c2701d02b53d1faa304329229b266bdde9230cc931bf46460250baa67850a0c' and seal['exactAll6'] and not seal['duplicateCount'] and len(seal['rows'])==6
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=ac[k];assert row['guard'] and row['status'].startswith('ACTUAL accepted') and row['target']==c['target'] and row['sourceSHA']==c['sha256'] and all(x in known for x in c['inputs']);raw={}
  for f,h in row['rawFileSHAs'].items():
   matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
  if c['subgoals']:
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
assert len(known)==23


G=J('SOURCE-GRAPH.json');assert sha((p/'SOURCE-GRAPH.json').read_bytes())==m['sourceGraphSHA'] and len(G['nodes'])==23 and G['edges']==22
pins={x['path']:x['sha256']for x in J('CHAIN-PINS.json')};assert known==pins
pc=J('PACKET-CASES.json');expected={'g1':('d65e359623d02dcba13165197da238e0daa3173fd54585db140ca0f1645bd211','a3cf87cf455b8819d02a6f96227749fc77802d1563c6df2d9ee1b5523914cc46'),'g2':('4c49ede305b2cf6b148b57ff7d5814a4712ce07e74410d29ed8ce1f40ba236a5','5d84930158d9dfc4e3397aee32307a0637990f718a9e15c718298c25d4a4a09f'),'g3':('8409c60ca99549bfb2c25b36ab178a0abfa39d135c3ae6dc4e3facc0a3bc86ab','57e2c091c9f2ed339635773aecb7782c660cd7f3cc534c1484802c0178b29c69'),'g4':('558161d113e3be7539ef95f63419ab7982756decf43bdc42217d7b22a3cffbb7','ad2becde213473b03ad47630d33015cafbab591faefecc5eea1713c12cddd7b3')};allkeys=set();rows=0;hints=0
for gk,(sh,zh) in expected.items():
 seal=J('ACTUAL-PACKET-'+gk+'.json');z=p/('U25-fifth-packets-'+gk+'.zip');assert sha((p/('ACTUAL-PACKET-'+gk+'.json')).read_bytes())==sh and sha(z.read_bytes())==seal['artifactSHA']==zh and seal['accepted']==seal['expected']==2
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip() is None
  for row in seal['rows']:
   k=row['key'];c=pc[k];assert k not in allkeys;allkeys.add(k);rows+=c['rows'];hints+=c['hints'];assert row['guard'] and row['status']=='ACTUAL accepted' and row['target']==c['target'] and row['sourceSHA']==c['sha256']==G['nodes'][c['target']]['sha256'] and row['rows']==c['rows'] and row['hints']==c['hints'] and all(x in known for x in c['inputs']);assert sha((p/c['file']).read_bytes())==c['sha256'];raw={}
   for f,h in row['rawFileSHAs'].items():
    matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
   v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and not t.get('hypotheses',[]) and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
   for line in raw['checked.sha256'].decode().splitlines():
    h,f=line.split(maxsplit=1);assert h==sha(raw[f])
assert allkeys==set(pc) and len(allkeys)==8 and rows+84==716 and hints+1800==15979
assert [c['range']for c in cases.values()]==m['ranges']==[[0,960],[960,1920],[1920,2880],[2880,3903]]
for k,c in cases.items():
 assert c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and not c['requires'] and G['nodes'][c['target']]['sha256']==c['sha256'] and not G['nodes'][c['target']]['children'] and c['inputs'][:13]==[x['path']for x in ps] and all(x in known for x in c['inputs'])
 for i,x in enumerate(c['inputs']):
  b=(p/x).read_bytes();assert sha(b)==pins[x]
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
 b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and len(b)<=524288 and ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in b
 l=J('batch-lint-only.json')[k];assert l['ok'] and l['file']==c['file'] and not l.get('hypotheses',[]) and l['prerequisite']==c['inputs'][-1]
 if k in sel[group]:print('Q7_U25_FIFTH_MAP_PLAN',group,k,c['sha256'],c['target'],c['range'],flush=True)

PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-fifth-balanced-maps-${group}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_FIFTH_BALANCED_MAPS_WORK $work"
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
 echo "Q7_U25_FIFTH_BALANCED_MAPS_BEGIN $key $(date -u)"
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
  print('Q7_U25_FIFTH_BALANCED_MAPS_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_FIFTH_BALANCED_MAPS_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_FIFTH_BALANCED_MAPS_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_FIFTH_BALANCED_MAPS_ALL_ACCEPTED
