import pathlib,hashlib,json,subprocess,re,shutil,sys
d,s,t,p,oma=map(pathlib.Path,sys.argv[1:6]);group=sys.argv[6]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(d,'rev-parse','HEAD')=='9074afb635c8e83720146cba4f38e48f6df2183b'
assert git(s,'rev-parse','HEAD')=='65f16205b5ed77f20a148b411d39c6608fbd5122'
assert git(t,'rev-parse','HEAD')=='4e63dfb008aa036d6b8f97c0176c5453a7b826d2'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
t=t/'checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49'
h=d/'checkpoints/q7-derived/c5-triangle/zh5-h2-reserved137/EXACT-137-PREFLIGHT-HANDOFF.json';assert sha(h)=='bc513d8cc212d088ae899269d63cf9c3a6137bb4262f3c6b53413a0d0e4a6243'
j=json.loads(h.read_text());catalog=j['ancestor_catalog'];assert j['claim']['exclusive137'] and j['claim']['exclusionApplied'] and j['claim']['noCurrentLiveOverlap'] and j['claim']['acceptedCandidates']==0
p.mkdir(); (p/'reductions').mkdir()
for k,v in catalog.items():
 assert sha(s/v['path'])==v['sha256'],k
 if v.get('receiptRef'):
  rr=s/v['receiptRef'].split(':',1)[1]
  for f,hash in v['rawHashes'].items():assert sha(rr/f)==hash,(k,f)
  proof=json.loads((rr/'verdict.json').read_text());assert proof['ok'] and proof['verdict']=='accepted' and 'OMA guard: ok' in proof['log']
  a=re.search(r'depends on axioms:\s*\[([^\]]*)\]',proof['log']);assert a and set(re.split(r',\s*',a[1].strip()))<={'propext','Classical.choice','Quot.sound'}
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,h,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==h
g=next(g for g in j['groups'] if g['id']==group); cases={}; done=set()
for c in g['cases']:
 f=s/c['source_path'];assert sha(f)==c['source_sha256'] and f.stat().st_size==c['source_bytes']
 if c['key'] not in g['roots']:continue
 assert c['kind']=='reduction' and c['subgoals']>0
 assert set(c['requires'])<=done and c['file']=='reductions/'+c['target']+'.R1.lean'
 assert c['inputs']==['reductions/'+a+'.lean' for a in c['ordered_ancestors'][2:]]
 assert 'OMAReductions.R_'+c['ordered_ancestors'][-1].replace('.','_') in f.read_text().splitlines()[0]
 look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines()
 assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
 assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(f)],text=True))['ok']
 for a in c['ordered_ancestors'][2:]:
  v=catalog[a]; fp=p/v['file']
  assert v['actual'] or a in [cases[k]['problem'] for k in done],a
  shutil.copyfile(s/v['path'],fp)
 shutil.copyfile(f,p/c['file'])
 cases[c['key']]={**c,'sha256':c['source_sha256']};done.add(c['key'])
assert list(cases)==g['roots'] and len(cases)=={'reserved1':17,'reserved2':18,'reserved3':9}[group]
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
(p/'keys.txt').write_text('\n'.join(cases)+'\n')
for f in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:
 shutil.copyfile(t/f,p/f)
runner=(t/'run-first.sh').read_text()
start=runner.index('lean --version |grep');tail=runner[start:].replace('ZH5_MISMATCH49_FIRST6_ACTUAL_ACCEPTED','ZH5_RESERVED137_ROOTS_ACTUAL_ACCEPTED')
head='''#!/usr/bin/env bash
set -euo pipefail
umask 077
[[ $# = 3 ]]
pkg="$(cd "$1" && pwd)";run="$2";oma="$3"
[[ "$run" == /* && ! -e "$run" ]]
mkdir -p "$run/receipts"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
export OMA_FC="$run/FC" OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
(p/'run-roots.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_PLAN_ROOT_GROUP',group,len(cases),sha(p/'SHA256SUMS'),flush=True)
