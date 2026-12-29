#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";grp="${2:?root}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$grp" in p1) keys=(r7_shared_first_packet_new);; p2) keys=(r7_shared_external_h1);; p3) keys=(r7_shared_external_h2);; p4) keys=(r7_shared_external_h3);; p5) keys=(r7_shared_external_h4);; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "${keys[0]}" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.loads((p/'cases.json').read_bytes());P=json.loads((p/'PARENTS.json').read_bytes());L=json.loads((p/'SOURCE-LINT.json').read_bytes());A=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());c=C[key];sha=lambda b:hashlib.sha256(b).hexdigest()
assert key in ['r7_shared_first_packet_new', 'r7_shared_external_h1', 'r7_shared_external_h2', 'r7_shared_external_h3', 'r7_shared_external_h4'] and len(c['inputs'])==17 and c['subgoals']==0 and c['sha256']=={'r7_shared_first_packet_new': '0d6d7187ec6c9d358c0318ac6165f86fc6a8ebb9c0f69714c0c23774cb8e300a', 'r7_shared_external_h1': 'd9c8d5742d1b043fd0d36bdc70cb1d75d2bd35e33525bf8d874da7024904b25d', 'r7_shared_external_h2': 'f78e633256e51d273c1ed98918f2e02ebad2206cfdd941dafe257fd6612407fe', 'r7_shared_external_h3': '005da94c887670790862ed76ca0d04a60f1f56e52fc66e5869feca67c3156e7c', 'r7_shared_external_h4': '668195af8124d6c8ed7234d479f09f9373dd5b41b620e8de9304c312e0892ab4'}[key]
def rawcheck(q,source,vhash,arity):
 v=json.loads((q/'verdict.json').read_bytes());assert sha((q/'verdict.json').read_bytes())==vhash and v['ok'] and v['verdict']=='accepted' and len(v['hypotheses'])==arity and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in z.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for z in axes)
 l=json.loads((q/'tests/lineage.json').read_bytes());assert l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==source
 for z in (q/'checked.sha256').read_text().splitlines():
  h,f=z.split(None,1);assert sha((q/f.strip()).read_bytes())==h
 assert json.loads((q/'tests/ancestors.json').read_bytes())['ok']
for i,x in enumerate(c['inputs']):
 b=(p/x).read_bytes();assert sha(b)==P[x]
 if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
 if i==3:
  z=A['root'];assert z['commit']=='85c0c4837692469f4f9660f5e90486b28ec1e93b' and z['source']==P[x];rawcheck(p/'accepted-ancestors/root',P[x],z['verdict_sha256'],3)
 if 4<=i<7:
  k=f'r7_chronological_{i-3:02d}';q=p/'accepted-ancestors'/k;z=A['chronological'][k];assert z['commit']=='7991af97028d413e7a771d19628c2f5eb5ece1eb' and z['source']==P[x] and sha((q/'ACTUAL-RESULT.json').read_bytes())==z['actual_result_sha256']
  a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],z['verdict_sha256'],2)
 if i==7:
  q=p/'accepted-ancestors/r7_monotone_first_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'ef0f14a76044b6458448c33fbb77164b9f1b9577c1de38aeab013fba32083b85',2)
 if i==8:
  q=p/'accepted-ancestors/r7_monotone_second_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'4eb16b53b4765c96e98c9688f56cb2f8bdbc4ebe73abd8be22532da77a4adbb3',2)
 if i==9:
  q=p/'accepted-ancestors/r7_monotone_third_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'41160a6a387ea0f6d0045c8bdd99a8745665997aaac0c402fa2434881485bac5',2)
 if i==10:
  q=p/'accepted-ancestors/r7_monotone_fourth_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'398d071b451f1668325a4b4e816be04489233318a736ef2d90e198f84d5accf3',2)
 if i==11:
  q=p/'accepted-ancestors/r7_monotone_fifth_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'256cc4bb5e981f00da987e85a487d06be045e0b638c4f437425c0efa295b90e3',2)
 if i==12:
  q=p/'accepted-ancestors/r7_monotone_sixth_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'c840d053f602a215a6ad25969155bae945efa9538d2c5dbee5bc7b8b539c3384',2)
 if i==13:
  q=p/'accepted-ancestors/r7_monotone_seventh_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'28d9d3a57edfdca8ce990115108324002ddf6756423cef067a2126f8d21f03e0',2)
 if i==14:
  q=p/'accepted-ancestors/r7_monotone_eighth_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'05410bdbee5da9591dede9827772bffa3082662b8626a7a35b252dd966bf7a93',2)
 if i==15:
  q=p/'accepted-ancestors/r7_shared_next8_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'2c0e15c63ebe8bea8ca8d14b0707553e1fff2fa2d96804151831bc82aeb308d8',2)
 if i==16:
  q=p/'accepted-ancestors'/{'r7_shared_first_packet_new': 'r7_shared_first_packet_root', 'r7_shared_external_h1': 'r7_shared_external_root', 'r7_shared_external_h2': 'r7_shared_external_root', 'r7_shared_external_h3': 'r7_shared_external_root', 'r7_shared_external_h4': 'r7_shared_external_root'}[key];a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_shared_first_packet_new': '422492184f60d8bf538e09a30f5bafc26c817d0e64c37f48d95c9d47821450d9', 'r7_shared_external_h1': '9a70965124edbf7dc88bd4e333d46423fd09c7a8e6e1ed981b307d9dd77f9857', 'r7_shared_external_h2': '9a70965124edbf7dc88bd4e333d46423fd09c7a8e6e1ed981b307d9dd77f9857', 'r7_shared_external_h3': '9a70965124edbf7dc88bd4e333d46423fd09c7a8e6e1ed981b307d9dd77f9857', 'r7_shared_external_h4': '9a70965124edbf7dc88bd4e333d46423fd09c7a8e6e1ed981b307d9dd77f9857'}[key],{'r7_shared_first_packet_new': 2, 'r7_shared_external_h1': 4, 'r7_shared_external_h2': 4, 'r7_shared_external_h3': 4, 'r7_shared_external_h4': 4}[key])
assert sha((p/c['file']).read_bytes())==c['sha256']==L[key]['sha256'];assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
v=json.loads((p/f'{key}-batch-lint-only.json').read_bytes());assert v['ok'] and len(v.get('hypotheses')or[])==c['subgoals'] and v['file']==c['file']
a=json.loads((p/'SOURCE-LINT-AUDIT.json').read_bytes())[key];assert a['target']==c['target'] and a['file']==c['file'] and a['source_sha256']==c['sha256'] and a['actual_parent_source']==P[c['inputs'][-1]] and a['ordered_ancestor_shas']==[P[x]for x in c['inputs']] and a['archive_packet']['inherited_outputs']==0
print('Q7_C6_SECOND_ROOT_PLAN',key,c['sha256'],c['target'],*(P[x]for x in c['inputs']),flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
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
 for key in "${keys[@]}"; do
  mkdir "$work/static-$key"
  cp -a "$offline" "$work/static-$key/oma"
  f="$(python3 -I - "$pkg" "$key" "$work/static-$key/oma" <<'PYSTATIC'
import pathlib,sys,json,shutil
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];oma=pathlib.Path(sys.argv[3]);c=json.loads((p/'cases.json').read_text())[key]
for rel in c['inputs']:
 d=oma/'reductions'/pathlib.Path(rel).name;assert not d.exists();shutil.copyfile(p/rel,d)
d=oma/c['file'];d.parent.mkdir(exist_ok=True);assert not d.exists();shutil.copyfile(p/c['file'],d);print(c['file'])
PYSTATIC
)"
  (cd "$work/static-$key/oma";OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 bash tools/check.sh "$f" "$work/static-$key/lint.json" --batch-lint-only)
  echo Q7_C6_OFFLINE_LINT_OK "$key"
 done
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
clean_generated() {
 local fc="$run/FC" statuses save
 statuses="$(git -C "$fc" status --porcelain)"
 [[ -z "$statuses" ]] && return 0
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then echo "Unexpected FC changes: $statuses";return 1;fi
 save="$(mktemp -d "$work/generated.XXXXXXXX")"
 git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d";done
 test -z "$(git -C "$fc" status --porcelain)"
}
for key in "${keys[@]}";do
 clean_generated
 echo "Q7_C6_BEGIN $key $(date -u)"
 rc=0
 GROUP="$key" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/$key.log" 2>&1 || rc=$?
 grep -E 'check times:|ACCEPTED|REJECTED|kernel accepted|OMA guard:|Official lint and staged ancestry|Proposed ancestor' "$work/$key.log" | tail -25 || true
 if [[ $rc != 0 ]];then tail -n 10 "$work/$key.log" | cut -c1-1000;fi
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
if [[ "$rc" != 0 ]];then exit "$rc";fi
done
