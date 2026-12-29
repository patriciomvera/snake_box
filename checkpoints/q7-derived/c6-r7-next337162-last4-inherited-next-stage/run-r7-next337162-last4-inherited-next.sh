#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";grp="${2:?root}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$grp" in p1) keys=(r7_next266344_h1_old1);; p2) keys=(r7_next266344_h1_old2);; p3) keys=(r7_next266344_h1_old3);; p4) keys=(r7_next266344_h1_old4);; p5) keys=(r7_next266344_h2_old1);; p6) keys=(r7_next266344_h2_old2);; p7) keys=(r7_next266344_h2_old3);; p8) keys=(r7_next266344_h2_old4);; p9) keys=(r7_next313577_h1_old1);; p10) keys=(r7_next313577_h1_old2);; p11) keys=(r7_next313577_h1_old3);; p12) keys=(r7_next313577_h1_old4);; p13) keys=(r7_next407923_h2_old1);; p14) keys=(r7_next407923_h2_old2);; p15) keys=(r7_next407923_h2_old3);; p16) keys=(r7_next407923_h2_old4);; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "${keys[0]}" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.loads((p/'cases.json').read_bytes());P=json.loads((p/'PARENTS.json').read_bytes());L=json.loads((p/'SOURCE-LINT.json').read_bytes());A=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());c=C[key];sha=lambda b:hashlib.sha256(b).hexdigest()
assert key in ['r7_next266344_h1_old1', 'r7_next266344_h1_old2', 'r7_next266344_h1_old3', 'r7_next266344_h1_old4', 'r7_next266344_h2_old1', 'r7_next266344_h2_old2', 'r7_next266344_h2_old3', 'r7_next266344_h2_old4', 'r7_next313577_h1_old1', 'r7_next313577_h1_old2', 'r7_next313577_h1_old3', 'r7_next313577_h1_old4', 'r7_next407923_h2_old1', 'r7_next407923_h2_old2', 'r7_next407923_h2_old3', 'r7_next407923_h2_old4'] and len(c['inputs'])==13 and c['subgoals'] in (0,4) and c['sha256']=={'r7_next266344_h1_old1': 'eedfe3dde3d2ef134b9094db919d16c84a7d967cfea81535e34a02bd84ef6b49', 'r7_next266344_h1_old2': 'c567bc9c0f696f011f67e5336518b148e9c92a8b7afa611a0c07f8b0fa411de4', 'r7_next266344_h1_old3': 'd329d682f290ba313f06383e7df3936b59b5a479587c262f8da25add29d86265', 'r7_next266344_h1_old4': 'c0e097d6dab381d331076ef4e9dbbda750b4caaa98756c49dfdc898fad5f86fc', 'r7_next266344_h2_old1': '17e3db4da18c5d42ecd8a47a26addaf79dbdbe2ae92c912f957cf409de5a18c0', 'r7_next266344_h2_old2': '6d54bfccd5237d36f575ad7bbc4ca8d4371bd1d3184bf84518249471d731dda4', 'r7_next266344_h2_old3': '0af92d21f35c751ec52e58077fac426a9d6c19202496588a7fe7c6434c72cc42', 'r7_next266344_h2_old4': 'bdabbabd140788ca3f878b82d46a8207cbd4cde84ebc30a4ef53c8225162b202', 'r7_next313577_h1_old1': '6b9578287edfa1975bcf8e1db0ebb377458bbaf48ed34d82377ecebcbed2fafa', 'r7_next313577_h1_old2': 'd689751502a822a579427e00afb24ae3d3eb10991f5748c7be8db5e50843a9d6', 'r7_next313577_h1_old3': '14f99c5a1394a3fabb68bec3601a10d23171c8d0b9be373b0faed8bb256a0f06', 'r7_next313577_h1_old4': '51db36668c0e19a00c265111964674cf1bb904426e2e3fdeb1f26aacf69fcf5b', 'r7_next407923_h2_old1': 'b2eec00ad38110e3467bf49f8e48274483d7b40c4dbb6d910a7e87196e973d4a', 'r7_next407923_h2_old2': 'e52c93ae92bc1d9c49d510c84aefee6eb18a90e1bd03acdc66fea142f22a3201', 'r7_next407923_h2_old3': 'c23be2d5ef0e59d22f90f7909fc3e77a807ac94c3f1569b4c7eddd16c6ed67cb', 'r7_next407923_h2_old4': 'ea0b9267f250c980510dcf45a258b82f353333c62bdaebab38dbcb76a0a90187'}[key]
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
 if 4<=i<8:
  k=f'r7_chronological_{i-3:02d}';q=p/'accepted-ancestors'/k;z=A['chronological'][k];assert z['commit']=='7991af97028d413e7a771d19628c2f5eb5ece1eb' and z['source']==P[x] and sha((q/'ACTUAL-RESULT.json').read_bytes())==z['actual_result_sha256']
  a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],z['verdict_sha256'],2)
 if i==8:
  q=p/'accepted-ancestors/r7_next337162_root';a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x]=='287daf305186b241539bd1d31bacbad4db733b5979819372f49685b84524a5de' and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],'462c6fdeb738a3fb194f4ef5b138f8914d2f77b9c55ae7edd2186b719401dad6',2)
 if i==9:
  pk={'r7_next266344_root': 'r7_next289968_root', 'r7_next313577_root': 'r7_next289968_root', 'r7_next360753_root': 'r7_next384335_root', 'r7_next407923_root': 'r7_next384335_root'}[key.rsplit('_h',1)[0]+'_root'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next289968_root': '53f82d22cc724fe3169b7dc01ea6959875cc47cf29206d4ed7f4c8443afaa193', 'r7_next384335_root': '479922bc271930cf7d909f462cf3462b464ff2e13330b8a300585df8a9845e63'}[pk],2)
 if i==10:
  pk={'r7_next266344_h1_root': 'r7_next266344_root', 'r7_next266344_h2_root': 'r7_next266344_root', 'r7_next313577_h1_root': 'r7_next313577_root', 'r7_next313577_h2_root': 'r7_next313577_root', 'r7_next360753_h1_root': 'r7_next360753_root', 'r7_next360753_h2_root': 'r7_next360753_root', 'r7_next407923_h1_root': 'r7_next407923_root', 'r7_next407923_h2_root': 'r7_next407923_root'}[key.rsplit('_',1)[0]+'_root'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next266344_root': 'c30a8e670b19e072426f2a2f3c364c61289e5ccb38c81b917012aa238eeb20ea', 'r7_next313577_root': '49efe279392f95407aa4932f24a4104632803d05e3d9c4dfbcd6c0f94034fc07', 'r7_next360753_root': '6769c3e44cfa24bff6fdb3900c285bbd0ea4fd98346f6660c8f536239d226518', 'r7_next407923_root': '585fea34aa917c8869253266143725ed4debec14a54238c0e664888c49f49723'}[pk],2)
 if i==11:
  pk={'r7_next266344_h1_inherited': 'r7_next266344_h1_root', 'r7_next266344_h1_new': 'r7_next266344_h1_root', 'r7_next266344_h2_inherited': 'r7_next266344_h2_root', 'r7_next266344_h2_new': 'r7_next266344_h2_root', 'r7_next313577_h1_inherited': 'r7_next313577_h1_root', 'r7_next313577_h1_new': 'r7_next313577_h1_root', 'r7_next407923_h2_inherited': 'r7_next407923_h2_root', 'r7_next407923_h2_new': 'r7_next407923_h2_root'}[key.rsplit('_',1)[0]+'_inherited'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next266344_h1_root': '6e58305c95b3e530257e3d71ee12e5e662a91ad289313866384de04cf06d2673', 'r7_next266344_h2_root': '75b23f83959af492795a58a2cd27b0141f84f79f86d42d76c8a2887bcb1c79e5', 'r7_next313577_h1_root': 'd8c87575a2b5d5be1f9a6e6dd42adf71f9f82c2eb165b569c6bf4129072e4d5c', 'r7_next407923_h2_root': '9e8fd7907f480ed0e882636858ef5508a8e8e52c353b6cd302c306b886732ae5'}[pk],2)
 if i==12:
  pk={'r7_next266344_h1_old1': 'r7_next266344_h1_inherited', 'r7_next266344_h1_old2': 'r7_next266344_h1_inherited', 'r7_next266344_h1_old3': 'r7_next266344_h1_inherited', 'r7_next266344_h1_old4': 'r7_next266344_h1_inherited', 'r7_next266344_h2_old1': 'r7_next266344_h2_inherited', 'r7_next266344_h2_old2': 'r7_next266344_h2_inherited', 'r7_next266344_h2_old3': 'r7_next266344_h2_inherited', 'r7_next266344_h2_old4': 'r7_next266344_h2_inherited', 'r7_next313577_h1_old1': 'r7_next313577_h1_inherited', 'r7_next313577_h1_old2': 'r7_next313577_h1_inherited', 'r7_next313577_h1_old3': 'r7_next313577_h1_inherited', 'r7_next313577_h1_old4': 'r7_next313577_h1_inherited', 'r7_next407923_h2_old1': 'r7_next407923_h2_inherited', 'r7_next407923_h2_old2': 'r7_next407923_h2_inherited', 'r7_next407923_h2_old3': 'r7_next407923_h2_inherited', 'r7_next407923_h2_old4': 'r7_next407923_h2_inherited'}[key];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next313577_h1_inherited': '710de1e2fcec2a821c6132bc8e7ecb8fe6180e004b3cbc843d6f24019ccd0bca', 'r7_next266344_h2_inherited': 'ec65f3d9d53f251a320a5eb3e42beb6874bbed79d95674c142f4f4bc1e89c991', 'r7_next407923_h2_inherited': '9415b57b6dd301e9a40df894904abf97c9de26519926d1aa388b9eacfb59c4cb', 'r7_next266344_h1_inherited': '409eb073505f0bdbde8fe2df9a8b8eb8b290deecad433a64f35d42e16773af43'}[pk],4)
assert sha((p/c['file']).read_bytes())==c['sha256']==L[key]['sha256'];assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
v=json.loads((p/f'{key}-batch-lint-only.json').read_bytes());assert v['ok'] and len(v.get('hypotheses')or[])==c['subgoals'] and v['file']==c['file']
a=json.loads((p/'SOURCE-LINT-AUDIT.json').read_bytes())[key];assert a['target']==c['target'] and a['file']==c['file'] and a['source_sha256']==c['sha256'] and a['actual_parent_source']==P[c['inputs'][-1]] and a['zero_new_resolution_ops']
pre=json.loads((p/'FIRST-188542-COMPLETE.json').read_bytes());assert pre['exact_nodes']==77 and pre['archive_indices']==[0,188541] and pre['exact_resolution_ops']==188542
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
