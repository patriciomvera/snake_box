#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";grp="${2:?new}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$grp" in new) keys=(r21_next169844_right_new);; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "${keys[0]}" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.loads((p/'cases.json').read_bytes());P=json.loads((p/'PARENTS.json').read_bytes());L=json.loads((p/'SOURCE-LINT.json').read_bytes());c=C[key];root=C['r21_next169844_right_root'];q=p/'accepted-root';ref=json.loads((p/'ACCEPTED-ROOT-REF.json').read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
assert key=='r21_next169844_right_new' and c['inputs']==root['inputs']+[root['file']] and len(c['inputs'])==12
assert ref['immutable_ref']=='eaf710c3bc32feed6daea5a8dfad326341510475' and root['sha256']==ref['source_sha256']=='11cda724cc7c462a61ba3df99d1c8021ba2082e64861f883ac886ac65bcae8ec'
assert sha((q/'ACTUAL-RESULT.json').read_bytes())==ref['actual_sha256']
a=json.loads((q/'ACTUAL-RESULT.json').read_bytes())
assert a['accepted'] and a['exit']==0 and a['source_ref']=='ee89334202b9684dcfee746d9df1537f79e8f32e' and a['source_sha256']==root['sha256'] and a['target']==root['target'] and a['ordered_ancestor_shas']==[P[x]for x in root['inputs']]
for f,h in a['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
for l in (q/'checked.sha256').read_text().splitlines():
 h,f=l.split(None,1);assert sha((q/f.strip()).read_bytes())==h
v=json.loads((q/'verdict.json').read_bytes());assert sha((q/'verdict.json').read_bytes())==ref['verdict_sha256']=='fe3a324c8400a9722859dfa7a382b912a94d8afd1ba42b31ab776667f791bbdd'
assert v['verdict']=='accepted' and v['ok'] and len(v['hypotheses'])==2 and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in z.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for z in axes)
assert json.loads((q/'tests/lineage.json').read_bytes())['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert c['sha256']==L[key]['sha256'] and c['sha256'] in ['32e8d687b6566c60148b0193df96d1576dfb55c2a3f41afe5e7a979982805614','189b5eedda87aaaae544ffa84857c64289d5d7e455f25a1be342d4179a9de77c'] and sha((p/c['file']).read_bytes())==c['sha256'] and (p/c['file']).stat().st_size<=524288
for i,x in enumerate(c['inputs']):
 b=(p/x).read_bytes();assert sha(b)==P[x]
 if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
l=json.loads((p/f'{key}-batch-lint-only.json').read_bytes());assert l['ok']and len(l.get('hypotheses')or[])==c['subgoals'] and l['file']==c['file']
info=json.loads((p/'SURGICAL-CORRECTION.json').read_bytes());rej=json.loads((p/'rejected-original/ACTUAL-RESULT.json').read_bytes())
assert sha((p/'rejected-original/ACTUAL-RESULT.json').read_bytes())==info['old_actual_sha256'] and not rej['accepted'] and rej['target']==c['target'] and rej['source_sha256']==info['original_source'] and rej['verdict_sha256']==info['old_verdict_sha256'] and rej['ordered_ancestor_shas']==[P[x]for x in c['inputs']]
for f,h in rej['raw_file_shas'].items():assert sha((p/'rejected-original'/f).read_bytes())==h
assert c['sha256']==info['corrected_source'] and info['exact_hex_payload_unchanged'] and info['inverse_diff_exact'] and info['only_four_bound_changes'] and info['pinned_static_lint']
print('Q7_C6_INHERITED_ROOT_ACTUAL_PIN' ,ref['immutable_ref'],ref['verdict_sha256'],flush=True)
print('Q7_C6_INHERITED_SIBLING_PLAN',key,c['sha256'],c['target'],*(P[x]for x in c['inputs']),flush=True)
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
