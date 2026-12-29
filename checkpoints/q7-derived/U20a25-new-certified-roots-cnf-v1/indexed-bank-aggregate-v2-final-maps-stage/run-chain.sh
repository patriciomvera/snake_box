#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--run}"
group="${2:?g1..g4}"
test "$#" = 2
case "$group" in g[1-4]) ;; *) exit 64;; esac
case "$mode" in --plan|--run) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$group" <<'PYPLAN'

import pathlib,json,sys,hashlib,re,zipfile
p=pathlib.Path(sys.argv[1]);group=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();m=J('CHAIN-SCOPE.json');cases=J('cases.json');gs=J('SELECTORS.json');assert gs==m['selectors'] and list(cases)==m['keys'] and m['cases']==cases and len(cases)==4 and set(sum(gs.values(),[]))==set(cases) and len(sum(gs.values(),[]))==4
ps=J('PARENTS.json');assert len(ps)==13 and ps[-1]['sha256']==m['aggregateRootExpectedSHA']=='85feb15721e8ce2dd2a18cd8fe9ee70a3f0619a5d13106a645625c6d09d18866'
# Gate: exact root receipt and raw archive cannot be optional or synthesized.
r=J('ACTUAL-AGGREGATE-V2-ROOT.json');assert r['sourceSHA']==ps[-1]['sha256'] and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and r['guard'] and r['status'].startswith('ACTUAL accepted') and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}
z=p/'AGGREGATE-V2-ROOT-RAW.zip';assert sha(z.read_bytes())==r['artifactSHA']
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 raw={}
 for f,h in r['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/aggregate_v2_shared_root/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==ps[-1]['sha256'] and ll['rev']==r['checker'] and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==r['verdictSHA'];assert v['file']==ps[-1]['path'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==r['orderedAncestors'] and aa['checked'][:12]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(ps[:-1])] and len(aa['checked'])==16
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
q=J('ACTUAL-AGGREGATE-V2-Q9.json');qc=J('Q9-CASES.json');z=p/'AGGREGATE-Q9-RAW.zip';assert sha((p/'ACTUAL-AGGREGATE-V2-Q9.json').read_bytes())==m['q9SealSHA']=='2d3b2ec73b8fb20f55fb8cd330104854fbde9559a5f7b32d1161b17861768f47' and q['exactAll6'] and not q['duplicateCount'] and [x['key']for x in q['rows']]==list(qc) and sha(z.read_bytes())==q['artifactSHA']=='c3abbf7c222e82f7caf91c4476fc1a846ee7aee10627e78c9eb6592a2aa097a1'
known={x['path']:x['sha256']for x in ps};passed=set()
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 for row in q['rows']:
  k=row['key'];c=qc[k];assert row['status'].startswith('ACTUAL accepted')and row['guard']and row['sourceSHA']==c['sha256']and row['target']==c['target']and all(x in known for x in c['inputs']) and all(x in passed for x in c['requires']);assert not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'}
  raw={}
  for f,h in row['rawFileSHAs'].items():
   hits=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=zz.read(hits[0]);assert sha(raw[f])==h
  v,ll,t,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json']]
  assert sha(raw['verdict.json'])==row['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'];assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and aa['checked']==row['orderedAncestors'] and len(aa['checked'])==len(c['inputs'])+4 and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])]
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
  if c['subgoals']:assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
  passed.add(k)
# All remaining13 genuine root receipts are separately actual and exact; gate every imported premise.
rc=J('REMAINING-ROOT-CASES.json');rg=J('REMAINING-ROOT-SELECTORS.json');assert len(rc)==13 and set(sum(rg.values(),[]))==set(rc)
for gg,ks in rg.items():
 seal=J('ACTUAL-REMAINING-ROOTS-'+gg+'.json');z=p/('REMAINING-ROOTS-'+gg+'-RAW.zip');assert seal['accepted']==len(ks) and [r['key']for r in seal['rows']]==ks and sha(z.read_bytes())==seal['artifactSHA'] and seal['sourceStage']=='9c66e9993f9567a2d5325bea4470919d5fb99def'
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip()is None
  for row in seal['rows']:
   k=row['key'];c=rc[k];assert row['status'].startswith('ACTUAL accepted')and row['guard']and row['sourceSHA']==c['sha256']and row['target']==c['target'] and all(x in known for x in c['inputs']) and all(x in passed for x in c['requires']);assert not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'}
   raw={}
   for f,h in row['rawFileSHAs'].items():
    hits=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=zz.read(hits[0]);assert sha(raw[f])==h
   v,ll,t,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json']];assert sha(raw['verdict.json'])==row['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'];assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and aa['checked']==row['orderedAncestors'] and len(aa['checked'])==len(c['inputs'])+4 and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])]
   for line in raw['checked.sha256'].decode().splitlines():
    h,f=line.split(maxsplit=1);assert h==sha(raw[f])
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256'];passed.add(k)
assert len(known)==31
root=J('ROOT-CASE.json');r=J('ACTUAL-Q13-SPLIT-ROOT.json');z=p/'Q13-SPLIT-ROOT-RAW.zip';assert sha((p/'ACTUAL-Q13-SPLIT-ROOT.json').read_bytes())==m['splitRootAuditSHA']=='cae0f690a46884b11d2557981662c9519ffaf07c4efbc1e606b5ead0b0d6cb7c' and sha(z.read_bytes())==r['artifactSHA'] and r['sourceSHA']==root['sha256']=='5d939e2329f2899ddf98ec8dabd108d62a75d837facf343e1ac5a37b0c9f735f' and r['guard'] and r['status']=='ACTUAL accepted' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'} and all(x in known for x in root['inputs'])
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 raw={}
 for f,h in r['rawFileSHAs'].items():
  hits=[x for x in zz.namelist()if x.endswith('/receipts/aggregate_q13_split_root/'+f)];assert len(hits)==1;raw[f]=zz.read(hits[0]);assert sha(raw[f])==h
 v,ll,t,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json']];assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and ll['sha256']==root['sha256'] and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==r['verdictSHA'];assert v['file']==root['file'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==r['orderedAncestors'] and len(aa['checked'])==len(root['inputs'])+4 and aa['checked'][:len(root['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(root['inputs'])]
 for ln in raw['checked.sha256'].decode().splitlines():
  h,f=ln.split(maxsplit=1);assert sha(raw[f])==h
assert sha((p/root['file']).read_bytes())==root['sha256'];known[root['file']]=root['sha256']
# Gate all16 actual standard terminal packet receipts, plus q9 already verified above.
std=J('STD-PACKET-CASES.json');sg=J('STD-PACKET-SELECTORS.json');assert len(std)==16 and set(sum(sg.values(),[]))==set(std)
def check_terminal(row,c,zz):
 k=row['key'];assert row['status']=='ACTUAL accepted' and row['guard'] and row['sourceSHA']==c['sha256'] and row['target']==c['target'] and not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'}
 raw={}
 for f,h in row['rawFileSHAs'].items():
  hits=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=zz.read(hits[0]);assert sha(raw[f])==h
 v,ll,t,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json']];assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and ll['sha256']==c['sha256'] and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and not t.get('hypotheses',[]) and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and len(aa['checked'])==len(c['inputs'])+4 and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])]
 for ln in raw['checked.sha256'].decode().splitlines():
  h,f=ln.split(maxsplit=1);assert sha(raw[f])==h
for gg,ks in sg.items():
 seal=J('ACTUAL-STD-'+gg+'.json');z=p/('STD-'+gg+'-RAW.zip');assert seal['accepted']==len(ks)==2 and [r['key']for r in seal['rows']]==ks and sha(z.read_bytes())==seal['artifactSHA'] and seal['sourceStage']=='ef4a67b2ddb7cc622deffe7adaae5b5d3583ac1b'
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip()is None
  for row in seal['rows']:check_terminal(row,std[row['key']],zz)
# Fail closed until both corrective H1/H2 actual, no old rejected terminal credit.
qc=J('Q13-LEAF-CASES.json');assert len(qc)==2
for j,k in enumerate(qc,1):
 seal=J('ACTUAL-Q13-H'+str(j)+'.json');z=p/('Q13-H'+str(j)+'-RAW.zip');assert sha(z.read_bytes())==seal['artifactSHA'] and seal['sourceStage']==('496103c46198ab01c5d4276bc7f38f1dedc11e1a' if j==1 else 'bb872ea7c9277dae2343e7beb0de3fd526e1eaee')
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip()is None
  check_terminal(seal,qc[k],zz)
print('Q7_U25_AGGREGATE_ALL18_PACKET_COVERAGE_ACTUAL',flush=True)
pins={x['path']:x['sha256']for x in J('CHAIN-PINS.json')};l=J('batch-lint-only.json')
for gg,ks in gs.items():
 for k in ks:
  c=cases[k];assert c['file']not in known and c['subgoals']==0 and not c['requires'] and c['file']=='proofs/'+c['target']+'.lean' and c['target'].rsplit('.H',1)[0]==pathlib.Path(c['inputs'][-1]).stem
  assert c['inputs'][:13]==[x['path']for x in ps] and all(x in known for x in c['inputs'])
  for i,x in enumerate(c['inputs']):
   data=(p/x).read_bytes();assert sha(data)==pins[x]
   if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in data
  data=(p/c['file']).read_bytes();assert sha(data)==pins[c['file']]==c['sha256'] and len(data)<=524288 and ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in data
  assert l[k]['ok'] and l[k]['file']==c['file'] and not l[k].get('hypotheses',[]) and l[k]['prerequisite']==c['inputs'][-1]
  if gg==group:print('Q7_U25_AGGREGATE_FINAL_MAPS_PLAN',group,k,c['sha256'],len(c['inputs']),flush=True)
assert set(pins)==set(known)|{c['file']for c in cases.values()}
old=J('FAILED-CASE.json');c=root;assert c['target']==old['target'] and c['inputs']==old['inputs'] and old['sha256']=='dec43e5f2d2820efa78c7641ecc3ba2c6310482844cc749767f67ff956a5f2b0' and c['sha256']=='5d939e2329f2899ddf98ec8dabd108d62a75d837facf343e1ac5a37b0c9f735f'
f=J('failed-q13/ACTUAL-Q13-HF-TIMEOUT.json');assert sha((p/'failed-q13/ACTUAL-Q13-HF-TIMEOUT.json').read_bytes())=='865c1bf46958e0282ed4c4186755ff514ca95e080dd250fd27d180bd54a93547' and f['sourceSHA']==old['sha256'] and not f['accepted']
for name,h in f['rawFileSHAs'].items():assert sha((p/'failed-q13'/name).read_bytes())==h
v=J('failed-q13/verdict.json');ll=J('failed-q13/tests/lineage.json');t=J('failed-q13/tests/lint.json');aa=J('failed-q13/tests/ancestors.json');assert v['verdict']=='rejected' and v['reason']=='timeout: over 30 minutes' and ll['sha256']==old['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and t['ok'] and aa['ok'] and aa['checked']==f['orderedAncestors']
print('Q7_U25_AGGREGATE_FINAL_MAPS_TIMEOUT_GATE_OK',c['sha256'],len(c['inputs']),flush=True)


PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-aggregate-final-maps-${group}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_AGGREGATE_FINAL_MAPS_WORK $work"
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
 echo "Q7_U25_AGGREGATE_FINAL_MAPS_BEGIN $key $(date -u)"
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
  print('Q7_U25_AGGREGATE_FINAL_MAPS_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_AGGREGATE_FINAL_MAPS_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_AGGREGATE_FINAL_MAPS_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_AGGREGATE_FINAL_MAPS_ALL_ACCEPTED
