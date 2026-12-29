#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";grp="${2:?root}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$grp" in p1) keys=(r7_next313577_h2_old1);; p2) keys=(r7_next313577_h2_old2);; p3) keys=(r7_next313577_h2_old3);; p4) keys=(r7_next313577_h2_old4);; p5) keys=(r7_next360753_h1_old1);; p6) keys=(r7_next360753_h1_old2);; p7) keys=(r7_next360753_h1_old3);; p8) keys=(r7_next360753_h1_old4);; p9) keys=(r7_next360753_h2_old1);; p10) keys=(r7_next360753_h2_old2);; p11) keys=(r7_next360753_h2_old3);; p12) keys=(r7_next360753_h2_old4);; p13) keys=(r7_next407923_h1_old1);; p14) keys=(r7_next407923_h1_old2);; p15) keys=(r7_next407923_h1_old3);; p16) keys=(r7_next407923_h1_old4);; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "${keys[0]}" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.loads((p/'cases.json').read_bytes());P=json.loads((p/'PARENTS.json').read_bytes());L=json.loads((p/'SOURCE-LINT.json').read_bytes());A=json.loads((p/'ACTUAL-ANCESTOR-PINS.json').read_bytes());c=C[key];sha=lambda b:hashlib.sha256(b).hexdigest()
assert key in ['r7_next313577_h2_old1', 'r7_next313577_h2_old2', 'r7_next313577_h2_old3', 'r7_next313577_h2_old4', 'r7_next360753_h1_old1', 'r7_next360753_h1_old2', 'r7_next360753_h1_old3', 'r7_next360753_h1_old4', 'r7_next360753_h2_old1', 'r7_next360753_h2_old2', 'r7_next360753_h2_old3', 'r7_next360753_h2_old4', 'r7_next407923_h1_old1', 'r7_next407923_h1_old2', 'r7_next407923_h1_old3', 'r7_next407923_h1_old4'] and len(c['inputs'])==13 and c['subgoals'] in (0,4) and c['sha256']=={'r7_next313577_h2_old1': '80f657a920a4f99e60c5709fd5b591682383909552e741a7cb9c8d9a805eb416', 'r7_next313577_h2_old2': 'a2147e3a87edbc3a01b32a1495637c8a2202b6c36b9408d8db992ad22bd932b1', 'r7_next313577_h2_old3': '57767225030eff6982826af888c254f70042324c233c943b93c6827fbc0d67d3', 'r7_next313577_h2_old4': '0104da00109e8bc62a4a479e04fa1ee4ea7dbdda5a8195ccbdb552558cc18737', 'r7_next360753_h1_old1': 'f7bfe84894506790f042732e12d5ad21452618c5877f324297e425d2089e77d1', 'r7_next360753_h1_old2': 'b34311757769933db95873a213d396e6a81a1a1f58ae21aed93d4d537165b997', 'r7_next360753_h1_old3': 'd7c06ab92dea5fc5cd985b61b75b5f1ec54f52235b5539654a58cb1485485735', 'r7_next360753_h1_old4': 'cc38f2df69d1d1a2dc169721bac99d3995eeac9abb1ae7a6f39010e750e2cdd8', 'r7_next360753_h2_old1': '856751ebbe785c85c47f2c873a4a28c2cbe16f4de92fc768f380aa872f788aaa', 'r7_next360753_h2_old2': '737cb8ae118399e80d5294e518cbdde86efab9347cd464df96ee5c7cc9fcb557', 'r7_next360753_h2_old3': 'e06c98a39836683ce9c4fe51a224018fbe54c30fa01ece63309917d34eaee91c', 'r7_next360753_h2_old4': 'cbe8920f7cdbc4a7439d4dc221938d261f7a9a3a2b1fb9f1494c75858628e5e7', 'r7_next407923_h1_old1': '2b1ecd28f2a439375cea10a51e878bf430bc3cd26695364e6789fdbd5c42af88', 'r7_next407923_h1_old2': '66eea1e42e973b766d21fca9420e0c90fd8ba77a39335fd2543c51ef6b35a07c', 'r7_next407923_h1_old3': 'aadccbe1bafea4fb2b7b21c1fbad5c65bde79b284c719daf33dbaa8d273849bd', 'r7_next407923_h1_old4': '42e444afcc12a08e14a051ea98350dd6e2542738ff3ff70a5d0d4ed31eab7942'}[key]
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
  pk={'r7_next313577_h2_inherited': 'r7_next313577_h2_root', 'r7_next313577_h2_new': 'r7_next313577_h2_root', 'r7_next360753_h1_inherited': 'r7_next360753_h1_root', 'r7_next360753_h1_new': 'r7_next360753_h1_root', 'r7_next360753_h2_inherited': 'r7_next360753_h2_root', 'r7_next360753_h2_new': 'r7_next360753_h2_root', 'r7_next407923_h1_inherited': 'r7_next407923_h1_root', 'r7_next407923_h1_new': 'r7_next407923_h1_root'}[key.rsplit('_',1)[0]+'_inherited'];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next313577_h2_root': 'a5c8dd09084960b89ed2cad5ed519234d977a3adc61ae4ceb49ddad59d1743cb', 'r7_next360753_h1_root': '122f5ed4f3889c033cb9c42022833f3fad59865509580a1bbf35fc7c0784197b', 'r7_next360753_h2_root': '42a46f0b6fd0c165252dfe26d666c292ec7cf2a94417e21f6fe7697a0362299c', 'r7_next407923_h1_root': '8d37d07bd7e41b705d9463ffcdd6e128fd73233ecccddf0e535ae27b6b2ebc19'}[pk],2)
 if i==12:
  pk={'r7_next313577_h2_old1': 'r7_next313577_h2_inherited', 'r7_next313577_h2_old2': 'r7_next313577_h2_inherited', 'r7_next313577_h2_old3': 'r7_next313577_h2_inherited', 'r7_next313577_h2_old4': 'r7_next313577_h2_inherited', 'r7_next360753_h1_old1': 'r7_next360753_h1_inherited', 'r7_next360753_h1_old2': 'r7_next360753_h1_inherited', 'r7_next360753_h1_old3': 'r7_next360753_h1_inherited', 'r7_next360753_h1_old4': 'r7_next360753_h1_inherited', 'r7_next360753_h2_old1': 'r7_next360753_h2_inherited', 'r7_next360753_h2_old2': 'r7_next360753_h2_inherited', 'r7_next360753_h2_old3': 'r7_next360753_h2_inherited', 'r7_next360753_h2_old4': 'r7_next360753_h2_inherited', 'r7_next407923_h1_old1': 'r7_next407923_h1_inherited', 'r7_next407923_h1_old2': 'r7_next407923_h1_inherited', 'r7_next407923_h1_old3': 'r7_next407923_h1_inherited', 'r7_next407923_h1_old4': 'r7_next407923_h1_inherited'}[key];q=p/'accepted-ancestors'/pk;a=json.loads((q/'ACTUAL-RESULT.json').read_bytes());assert a['accepted'] and a['exit']==0 and a['source_sha256']==P[x] and a['ordered_ancestor_shas']==[P[y]for y in c['inputs'][:i]]
  for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
  rawcheck(q,P[x],{'r7_next313577_h2_inherited': '41579576724942aa90a4ba4db4cd63344cdeb963e674b25c0417702c87ec047c', 'r7_next360753_h1_inherited': '79721da3ed15d0fb441688d43a39ecad9d562013009ed4ac35623c3d75ebd0a4', 'r7_next360753_h2_inherited': '80a50ea60aac4741f9a314145135e39ca2d15d542a1d2fe2a3f6180db902159a', 'r7_next407923_h1_inherited': 'eb146f2d9c6a00a2fb6b465121283933e6397e819f9f138af636d2602ea9e6e2'}[pk],4)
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
