#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--run}"
test "$#" = 1
case "$mode" in --plan|--run) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" <<'PYPLAN'

import pathlib,json,sys,hashlib,re,zipfile
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();m=J('CHAIN-SCOPE.json');cases=J('cases.json');assert list(cases)==m['keys']==['u60a7_balanced_r2'] and m['cases']==cases
c=cases['u60a7_balanced_r2'];ps=J('PARENTS.json');assert len(ps)==7 and ps[-1]['sha256']=='4ff2621c6594da2918aef127fde55f56657bd44299929fa5a72c5d9fb7d51f39'
assert c['target']==pathlib.Path(ps[-1]['path']).stem+'.H2' and c['file']=='reductions/'+c['target']+'.R2.lean' and c['sha256']=='bbe6570ec0396fa9d24571803aed812f8976954a084925ecb43806cf505992a0' and c['subgoals']==2 and not c['requires'] and c['inputs']==[x['path']for x in ps]
assert J('CHAIN-PINS.json')==ps+[dict(path=c['file'],sha256=c['sha256'])]
for i,x in enumerate(J('CHAIN-PINS.json')):
 b=(p/x['path']).read_bytes();assert sha(b)==x['sha256'] and len(b)<=524288
 if i:assert ('import OMAReductions.R_'+pathlib.Path(ps[i-1]['path']).stem.replace('.','_')+'\n').encode()in b
l=J('batch-lint-only.json')['u60a7_balanced_r2'];assert l['ok'] and l['file']==c['file'] and len(l['hypotheses'])==2 and l['prerequisite']==ps[-1]['path']
a=J('SOURCE-AUDIT.json');assert a['traceSHA']=='a2c8da060a51ef81b4ff7cb0b6edb18496d7edd0b30b7a949215bf290954061b' and a['rootMaskMappingExact']==3713 and a['physicalRootCount']==3390 and a['exactWordRoundtrip'] and a['files']['proofs/'+pathlib.Path(ps[-1]['path']).stem+'.H1.lean']['sha256']==m['physicalSource'] and a['parentSourceSHA']==ps[-2]['sha256']
z=p/'H4-parent-raw.zip';assert sha(z.read_bytes())==m['parentRawSHA']=='97e970468e9d92c0acb70a5ec71e7202af463a8c6e25424ffece55be1e92bfa9'
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 raw={x.split('/receipts/group_h4/')[1]:zz.read(x)for x in zz.namelist()if '/receipts/group_h4/'in x};v,t,ll,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']]
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and ll['sha256']==ps[-2]['sha256'] and not ll['present'];assert sha(raw['verdict.json'])==m['parentVerdictSHA']=='d3ef696d05476793f04044bb514966b981f27ab3df77bf1884220728cbcc3811';assert v['file']==ps[-2]['path'] and t['ok'] and len(t['hypotheses'])==3 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['ok'] and aa['checked'][:5]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(ps[:-2])] and len(aa['checked'])==9;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
r=J('ACTUAL-U60a7-ROOT.json');assert sha((p/'ACTUAL-U60a7-ROOT.json').read_bytes())==m['rootActualAuditSHA']=='ba8fdd48a112ea341992e06fabf7a17575adb44de9e45e2867090444b0c446f1' and r['status'].startswith('ACTUAL accepted') and r['guard'] and r['sourceSHA']==ps[-1]['sha256'] and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}
z=p/'U60a7-ROOT-RAW.zip';assert sha(z.read_bytes())==r['artifactSHA']==m['rootRawSHA']
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 raw={x.split('/receipts/u60a7_bank_root/')[1]:zz.read(x)for x in zz.namelist()if '/receipts/u60a7_bank_root/'in x};assert all(sha(raw[f])==h for f,h in r['rawFileSHAs'].items())
 v,t,ll,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']]
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['rev']==r['checker'] and ll['sha256']==ps[-1]['sha256'] and not ll['present'];assert sha(raw['verdict.json'])==m['rootVerdictSHA']==r['verdictSHA'];assert v['file']==ps[-1]['path'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['ok'] and aa['checked']==r['orderedAncestors'] and aa['checked'][:6]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(ps[:-1])] and len(aa['checked'])==10
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
b=J('BALANCED-LANE-SOURCE-AUDIT.json');assert b['roots'][0]['sourceSHA']==c['sha256'] and b['target']==c['target'] and b['parentSource']==ps[-1]['sha256'] and b['totalAdds']==103593 and b['totalHints']==2742053 and b['laneCount']==8 and len(b['roots'])==7 and b['terminalEmpty']
# Physical is a sibling, not an imported theorem; require independently accepted exact raw.
r=J('ACTUAL-U60a7-PHYSICAL.json');assert r['sourceSHA']==m['physicalSource']=='0e17bbb5c0f27702e6dd923329b2c19e2e5c5b190ede78cc84dcee059230c4ed' and r['status'].startswith('ACTUAL accepted') and r['guard'] and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}
raw={f:(p/'physical-actual-raw'/f).read_bytes()for f,h in r['rawFileSHAs'].items()};assert all(sha(raw[f])==h for f,h in r['rawFileSHAs'].items());v,t,ll,aa=[json.loads(raw[f])for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']];assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['rev']==r['checker'] and ll['sha256']==r['sourceSHA'] and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==r['verdictSHA'];assert v['file']=='proofs/'+pathlib.Path(ps[-1]['path']).stem+'.H1.lean' and t['ok'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==r['orderedAncestors'] and aa['checked'][:7]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(ps)] and len(aa['checked'])==11
for line in raw['checked.sha256'].decode().splitlines():
 h,f=line.split(maxsplit=1);assert h==sha(raw[f])
print('Q7_U60A7_BALANCED_R2_PLAN',c['sha256'],c['target'],len(ps),flush=True)

PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u60a7-balanced-r2"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_U60A7_BALANCED_R2_WORK $work"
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
mapfile -t keys < <(python3 -I -c 'import json,sys;print(*json.load(open(sys.argv[1])),sep="\n")' "$pkg/cases.json")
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
 echo "Q7_U25_U60A7_BALANCED_R2_BEGIN $key $(date -u)"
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
  print('Q7_U25_U60A7_BALANCED_R2_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_U60A7_BALANCED_R2_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_U60A7_BALANCED_R2_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_U60A7_BALANCED_R2_ALL_ACCEPTED
