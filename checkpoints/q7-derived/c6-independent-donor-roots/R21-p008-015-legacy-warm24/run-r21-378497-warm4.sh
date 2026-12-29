#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";grp="${2:?root}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$grp" in g1) keys=(r21_next355315_h1_old1 r21_next355315_h1_old2 r21_next355315_h1_old3 r21_next355315_h1_old4); plans=(p1 p2 p3 p4);; g2) keys=(r21_next355315_h2_old1 r21_next355315_h2_old2 r21_next355315_h2_old3 r21_next355315_h2_old4); plans=(p5 p6 p7 p8);; g3) keys=(r21_next401670_h2_old1 r21_next401670_h2_old2 r21_next401670_h2_old3 r21_next401670_h2_old4); plans=(p9 p10 p11 p12);; *) exit 64;; esac
for p in "${plans[@]}"; do bash "$pkg/run-r21-next378497-last3-inherited-next.sh" --plan "$p"; done
if [[ "$mode" == --plan ]]; then exit 0; fi
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "${keys[0]}" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.loads((p/'cases.json').read_bytes());P=json.loads((p/'PARENTS.json').read_bytes());L=json.loads((p/'SOURCE-LINT.json').read_bytes());A=json.loads((p/'ACCEPTED-ANCESTORS-REF.json').read_bytes());c=C[key];sha=lambda b:hashlib.sha256(b).hexdigest()
assert key in ['r21_next355315_h1_old1', 'r21_next355315_h1_old2', 'r21_next355315_h1_old3', 'r21_next355315_h1_old4', 'r21_next355315_h2_old1', 'r21_next355315_h2_old2', 'r21_next355315_h2_old3', 'r21_next355315_h2_old4', 'r21_next401670_h2_old1', 'r21_next401670_h2_old2', 'r21_next401670_h2_old3', 'r21_next401670_h2_old4'] and len(c['inputs'])==13 and c['subgoals'] in (0,4) and c['sha256']=={'r21_next355315_h1_old1': 'f1e4ea83611f236fa68cfa9fc501a9fdf05c336ce44a9b379339a1f0666ae5de', 'r21_next355315_h1_old2': '9fe5f199aff932a0a966aef1f6bfbb6e48e133a4c3367c927b9e935b38e2f749', 'r21_next355315_h1_old3': '1463272fc044bf40ec8d9394b708779be72e907831bdff30f397b2db34b03bb2', 'r21_next355315_h1_old4': '8028b95e2f7de5601300574a5c8e003bb9d550736c2bd1a132b00d05815e8077', 'r21_next355315_h2_old1': '2ac12c80c14dcb6b4076dfe6028abb262199b3ef548bcf59ed387b1df3b9df00', 'r21_next355315_h2_old2': '7712d81792155f54e095355d8f324a871dde94b16bcfcc03d0b00986199410a1', 'r21_next355315_h2_old3': '75c1a00b285a0dcae31251f070deba09580cee12acab7c101d9d61f867dd43c9', 'r21_next355315_h2_old4': '76654dfc91a8460be141f8184858f511eb8b04f413c968bdd492ce48a113102e', 'r21_next401670_h2_old1': 'ca1361888f3b4793aaa05c372aab60401f936e6da1929e50fcfa6373ab4276f7', 'r21_next401670_h2_old2': 'a442c03e3b6a9418bc585d081c7644a7e883b17259d34dbfd8c1977171e0c1cc', 'r21_next401670_h2_old3': '0d394f02dc05e2a43d5c2c87488166f561de28625876b809dffaa57f0cc9ddbb', 'r21_next401670_h2_old4': '3dba1dd7181f9bd9454802b572c697f767de2caec89c5fc293b9344117f7a4eb'}[key]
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
  z=json.loads((p/'accepted-ancestors/root/ACTUAL-ACCEPTED.json').read_bytes());assert z['source_sha256']==P[x] and z['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]];rawcheck(p/'accepted-ancestors/root',P[x],'d1318d11fe4874c8c1ddb97de536fa2515469196dcfb2a0f028a5fa146900fe2',3)
 if 4<=i<8:
  k=f'r21_complementary_ancestor_{i-3:02d}';q=p/'accepted-ancestors'/k;z=A['records'][k];assert A['immutable_ref']=='5a92c5197f7237b4da465408efaf724aec7c98a3' and z['source_sha256']==P[x] and sha((q/'ACTUAL-RESULT.json').read_bytes())==z['actual_sha256']
  a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],z['verdict_sha256'],2)
 if i==8:
  q=p/'accepted-ancestors/r21_next332138_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x]=='f2bd691123d38ff8de87c1b48a59d383a874b729221775292615722015df417d' and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'5b545e43323050c0ea83f2aa343c042bb3b886e04716c765b84780cabded51f4',2)
 if i==9:
  pk={'r21_next355315_root': 'r21_next378497_root', 'r21_next401670_root': 'r21_next378497_root'}[key.rsplit('_h',1)[0]+'_root'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r21_next378497_root': '0ff15f029a1543d773e37c3a76f2e32f68378d845bba9c8e4be360d08c72fe46'}[pk],2)
 if i==10:
  pk={'r21_next355315_h1_root': 'r21_next355315_root', 'r21_next355315_h2_root': 'r21_next355315_root', 'r21_next401670_h1_root': 'r21_next401670_root', 'r21_next401670_h2_root': 'r21_next401670_root'}[key.rsplit('_',1)[0]+'_root'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r21_next355315_root': 'd1c40b071d3da190471d044b45a25eb4df2213614215f7c29e5f35213a8b3fca', 'r21_next401670_root': 'dbcbc2b10c2e27fa8fd66e189e5875ac2c460e0f31ae5bafa9299782a50f79e3'}[pk],2)
 if i==11:
  pk={'r21_next355315_h1_inherited': 'r21_next355315_h1_root', 'r21_next355315_h1_new': 'r21_next355315_h1_root', 'r21_next355315_h2_inherited': 'r21_next355315_h2_root', 'r21_next355315_h2_new': 'r21_next355315_h2_root', 'r21_next401670_h2_inherited': 'r21_next401670_h2_root', 'r21_next401670_h2_new': 'r21_next401670_h2_root'}[key.rsplit('_',1)[0]+'_inherited'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r21_next355315_h1_root': '7634f6de6fa79765f805cd2d2d35f4ce5e3d05ee91b53fb08e0f3626accf2499', 'r21_next355315_h2_root': '45033d1bd438d721dd7a52db85cd5e18962035e5aa292a930e4bc3575f66ce8f', 'r21_next401670_h2_root': '32362ecd1f6e7cde2933a89ff224261c7b0cd1f3234f0e4a98532b217337b1ed'}[pk],2)
 if i==12:
  pk={'r21_next355315_h1_old1': 'r21_next355315_h1_inherited', 'r21_next355315_h1_old2': 'r21_next355315_h1_inherited', 'r21_next355315_h1_old3': 'r21_next355315_h1_inherited', 'r21_next355315_h1_old4': 'r21_next355315_h1_inherited', 'r21_next355315_h2_old1': 'r21_next355315_h2_inherited', 'r21_next355315_h2_old2': 'r21_next355315_h2_inherited', 'r21_next355315_h2_old3': 'r21_next355315_h2_inherited', 'r21_next355315_h2_old4': 'r21_next355315_h2_inherited', 'r21_next401670_h2_old1': 'r21_next401670_h2_inherited', 'r21_next401670_h2_old2': 'r21_next401670_h2_inherited', 'r21_next401670_h2_old3': 'r21_next401670_h2_inherited', 'r21_next401670_h2_old4': 'r21_next401670_h2_inherited'}[key];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r21_next355315_h1_inherited': '1d92ac482bd0e84ab5ccfe54162bc4b6bbd8426b76b2037168907f529b2d4b9b', 'r21_next355315_h2_inherited': '70a0edd45d4fbc4cc27b7c948f72171c922da3602cee5f1f1d442fb788542504', 'r21_next401670_h2_inherited': '19cd49fac6a9c5a4219ff3a77d6fe2f599c9a6db9cf582c7193a02cf353e0dd4'}[pk],4)
assert sha((p/c['file']).read_bytes())==c['sha256']==L[key]['sha256'];assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
v=json.loads((p/f'{key}-batch-lint-only.json').read_bytes());assert v['ok'] and len(v.get('hypotheses')or[])==c['subgoals'] and v['file']==c['file']
a=json.loads((p/'SOURCE-LINT-AUDIT.json').read_bytes())[key];assert a['target']==c['target'] and a['file']==c['file'] and a['source_sha256']==c['sha256'] and a['actual_parent_source']==P[c['inputs'][-1]] and a['zero_new_resolution_ops']
prior=json.loads((p/'PRIOR-COMPLETE-REF.json').read_bytes());assert prior['ref']=='51ea71cac4e3ac07ee30e93661be59227840d9c4' and prior['entries'][-1][1]=='8432ebbdfb7de7c07087844e111ce850f2a5540d' and prior['entries'][-1][2:]==[71,185267]
print('Q7_C6_R21_NEXT332138_ROOT_PLAN',key,c['sha256'],c['target'],*(P[x]for x in c['inputs']),flush=True)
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
