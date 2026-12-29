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
import pathlib,json,sys,hashlib,re,zipfile
p=pathlib.Path(sys.argv[1]);group=sys.argv[2];cases=json.loads((p/'cases.json').read_bytes());m=json.loads((p/'FINAL-MAP-SCOPE.json').read_bytes());sel=json.loads((p/'SELECTORS.json').read_bytes());assert m['selectors']==sel and m['cases']==cases and sorted(sum(sel.values(),[]))==sorted(cases) and len(sum(sel.values(),[]))==4;keys=sel[group];assert list(cases)==[f'v7_final_map_{i}'for i in range(1,5)]
sha=lambda b:hashlib.sha256(b).hexdigest();parents=json.loads((p/'PARENTS.json').read_bytes());assert len(parents)==15
r=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());assert r['root']['source']==parents[5]['sha256'];assert [x['source']for x in r['midpoints'].values()]==[x['sha256']for x in parents[6:13]]
for ak,x in [('root',r['root']),*r['midpoints'].items()]:
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
pv=json.loads((p/'actual/physical/verdict.json').read_bytes());pl=json.loads((p/'actual/physical/lineage.json').read_bytes());pa=json.loads((p/'actual/physical/audit.json').read_bytes());assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok' in pv['log'] and pl['rev']==pa['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and pl['sha256']==pa['sourceSHA']=='fe1363cc7779855d01ce0ddaca80ad4966af0391f9227cba90c95a9931ae1860' and sha((p/'actual/physical/verdict.json').read_bytes())==pa['verdictSHA']
outer=json.loads((p/'ACTUAL-OUTER-PINS.json').read_bytes());assert [x['source']for x in outer.values()]==[x['sha256']for x in parents[2:5]]
for ak,x in outer.items():
 v=json.loads((p/'actual'/ak/'verdict.json').read_bytes());l=json.loads((p/'actual'/ak/'lineage.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==x['source'] and sha((p/'actual'/ak/'verdict.json').read_bytes())==x['verdictSHA']
va=json.loads((p/'actual/v5/audit.json').read_bytes());vv=json.loads((p/'actual/v5/verdict.json').read_bytes());vl=json.loads((p/'actual/v5/lineage.json').read_bytes());assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log'] and va['sourceSHA']==vl['sha256']==parents[-2]['sha256']=='53ab63b1babe7c01a27d7505a85792a7142c966e544ce2c482673cf8b4dca562' and va['checker']==vl['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and sha((p/'actual/v5/verdict.json').read_bytes())==va['verdictSHA']=='679aa44fe7d1123df553f9187b602a96349716e0551f7b031ead2edbf11719d8'
ra=json.loads((p/'actual/v7root/audit.json').read_bytes());rv=json.loads((p/'actual/v7root/verdict.json').read_bytes());rl=json.loads((p/'actual/v7root/lineage.json').read_bytes());assert rv['ok'] and rv['verdict']=='accepted' and 'OMA guard: ok' in rv['log'] and ra['sourceSHA']==rl['sha256']==parents[-1]['sha256']=='73c5a9cc47b45f741a44c8a8374d53e12a299a6f5f0f36f29a9f147ffdac2818' and ra['checker']==rl['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and sha((p/'actual/v7root/verdict.json').read_bytes())==ra['verdictSHA']=='196e85fd098bb74e9dea0e0fe956c00a55aa8ef44b5b697f9287a7790f9a15ff'
pa=json.loads((p/'actual/v7packet1/audit.json').read_bytes());pv=json.loads((p/'actual/v7packet1/verdict.json').read_bytes());pl=json.loads((p/'actual/v7packet1/lineage.json').read_bytes());plint=json.loads((p/'actual/v7packet1/lint.json').read_bytes());pan=json.loads((p/'actual/v7packet1/ancestors.json').read_bytes());assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok' in pv['log'] and pa['sourceSHA']==pl['sha256']=='d5000e45d7880319d0d4006e532d692d0081d285c693ba768609cb06e4ad76fc' and pl['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and sha((p/'actual/v7packet1/verdict.json').read_bytes())==pa['verdictSHA']=='ed83af0aab0fd122eeb28cb1e875f898db4d18ee7c1257a2efbc041c81b6ede0';assert pan['ok'] and pan['checked'][:15]==['OMAReductions/R_'+pathlib.Path(v['path']).stem.replace('.','_')+'.lean'for v in reversed(parents)];assert all(pv.get(k)==plint.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert set(re.search(r'depends on axioms:\s*\[([^\]]*)\]',pv['log'])[1].replace('\n','').replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'}
sealfile=p/'ACTUAL-V7-ROOT-CHAIN.json';zf=p/'ACTUAL-V7-ROOT-CHAIN.zip';assert sha(sealfile.read_bytes())=='db27b534eb7db3f6c3d73dbb17ee727b4e2c7d3505ec488d1d51b9243c123c86' and sha(zf.read_bytes())=='497d6f68d89f240ec15c4e0c72ae61970aa25e3f5bb9f17022661b9b5e26b527';seal=json.loads(sealfile.read_bytes());assert seal['exactAll11'] and seal['duplicateCount']==0 and seal['artifactSHA']==sha(zf.read_bytes())
rootcases=json.loads((p/'ROOT-CHAIN-SOURCE-SCOPE.json').read_bytes())['cases'];assert list(rootcases)==[f'v7_root{i:02d}'for i in range(2,12)]+['v7_final_map_root'];assert [x['key']for x in seal['rows']]==list(rootcases)
with zipfile.ZipFile(zf)as z:
 assert z.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=rootcases[k];assert row['status'].startswith('ACTUAL accepted') and row['guard'] and row['sourceSHA']==c['sha256'] and row['target']==c['target'] and c['inputs']==[x['path']for x in parents];assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['target']==pathlib.Path(parents[-1]['path']).stem+'.H2';assert sha((p/c['file']).read_bytes())==c['sha256'];assert set(row['axioms'])<={'propext','Classical.choice','Quot.sound'}
  raw={}
  for f,h in row['rawFileSHAs'].items():
   hits=[x for x in z.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json'])
  assert sha(raw['verdict.json'])==row['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']and l['sha256']==c['sha256']and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and a['ok']
  assert v['file']==c['file']and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['checked']==row['orderedAncestors'];assert a['checked'][:len(parents)]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(parents)]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert sha(raw[f])==h
  parents.append(dict(path=c['file'],sha256=c['sha256']))
assert parents==json.loads((p/'CHAIN-PINS.json').read_bytes())
packetSealFile=p/'ALL-V7-PACKETS-ACTUAL.json';assert sha(packetSealFile.read_bytes())=='c9e1575bef2b7dbb8bff9fbfa659bfd66fd64e3c877d033af9a0ceb98a2c8bff';packetSeal=json.loads(packetSealFile.read_bytes());assert packetSeal['exactAll11Packets'] and packetSeal['exactRows']==1773 and packetSeal['exactHints']==15981 and not packetSeal['missingPackets'] and not packetSeal['duplicatePackets'];assert packetSeal['firstPacket']['sourceSHA']==pa['sourceSHA'] and packetSeal['firstPacket']['verdictSHA']==pa['verdictSHA']
packetCases=json.loads((p/'PACKET-SOURCE-SCOPE.json').read_bytes())['cases'];seen=set();totalRows=pa['rows'];totalHints=pa['hints']
for g in packetSeal['groups']:
 zf=p/('ACTUAL-PACKETS-'+g['group']+'.zip');assert sha(zf.read_bytes())==g['artifactSHA'] and g['accepted']==g['expected']==len(g['rows'])
 with zipfile.ZipFile(zf)as z:
  assert z.testzip() is None
  for row in g['rows']:
   k=row['key'];assert k not in seen;seen.add(k);c=packetCases[k];assert row['status']=='ACTUAL accepted' and row['guard'] and row['sourceSHA']==c['sha256'] and row['target']==c['target'] and row['directRoot']==c['directRoot'] and c['inputs']==[x['path']for x in parents[:len(c['inputs'])]];assert c['file']=='proofs/'+c['target']+'.lean' and c['target']==pathlib.Path(c['inputs'][-1]).stem+'.H1';assert set(row['axioms'])<={'propext','Classical.choice','Quot.sound'}
   raw={}
   for f,h in row['rawFileSHAs'].items():
    hits=[x for x in z.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(hits)==1;raw[f]=z.read(hits[0]);assert sha(raw[f])==h
   v=json.loads(raw['verdict.json']);l=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);a=json.loads(raw['tests/ancestors.json']);assert sha(raw['verdict.json'])==row['verdictSHA'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']and l['sha256']==c['sha256']and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and a['ok'];assert v['file']==c['file'] and not t.get('hypotheses') and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['checked']==row['orderedAncestors'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(c['inputs'])];assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
   for line in raw['checked.sha256'].decode().splitlines():
    h,f=line.split(maxsplit=1);assert sha(raw[f])==h
   totalRows+=row['rows'];totalHints+=row['hints']
assert seen==set(packetCases) and totalRows==1773 and totalHints==15981
for k,c in cases.items():
 j=int(k[-1]);root=rootcases['v7_final_map_root'];assert c['directRoot']=='v7_final_map_root' and c['inputs']==[x['path']for x in parents] and c['inputs'][-1]==root['file'] and len(parents)==26;assert c['target']==pathlib.Path(root['file']).stem+f'.H{j}' and c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and not c['requires'];assert sha((p/c['file']).read_bytes())==c['sha256'] and len((p/c['file']).read_bytes())<=524288 and c['range']==packetSeal['finalMapRanges'][j-1]
 for i,x in enumerate(parents):
  b=(p/x['path']).read_bytes();assert sha(b)==x['sha256']
  if i:assert ('import OMAReductions.R_'+pathlib.Path(parents[i-1]['path']).stem.replace('.','_')+'\n').encode()in b
 assert ('import OMAReductions.R_'+pathlib.Path(root['file']).stem.replace('.','_')+'\n').encode()in(p/c['file']).read_bytes()
 l=json.loads((p/'batch-lint-only.json').read_bytes())[k];assert l['ok'] and l['file']==c['file'] and not l.get('hypotheses') and l['prerequisite']==root['file']
 if k in keys:print('Q7_U25_V7_FINAL_MAP_PLAN',group,k,c['sha256'],c['target'],len(c['inputs']),c['range'],flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-v7-final-map-${group}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_V7_FINAL_MAP_WORK $work"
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
 echo "Q7_U25_V7_FINAL_MAP_BEGIN $key $(date -u)"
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
  print('Q7_U25_V7_FINAL_MAP_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_V7_FINAL_MAP_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_V7_FINAL_MAP_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_V7_FINAL_MAP_ALL_ACCEPTED
