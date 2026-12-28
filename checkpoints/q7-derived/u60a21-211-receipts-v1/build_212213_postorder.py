"""Build only after every non-bridge target has an actual audited receipt.
No dispatch. Each connecting reduction is checked only after both complete child
closures (prior immutable receipts or earlier unchanged same-job checks).
"""
import argparse,pathlib,json,re,hashlib
P=argparse.ArgumentParser();P.add_argument('--prefix',choices=['212','213'],required=True);P.add_argument('--manifest',type=pathlib.Path,required=True);P.add_argument('--light-plan',type=pathlib.Path,required=True);P.add_argument('--closure',type=pathlib.Path,required=True);P.add_argument('--template',type=pathlib.Path,required=True);P.add_argument('--output',type=pathlib.Path,required=True);a=P.parse_args()
m=json.loads(a.manifest.read_text());p=json.loads(a.light_plan.read_text());r=json.loads(a.closure.read_text());N={x['target']:x for x in m['candidates']}
accepted=set(r['accepted_ids']);assert accepted<=set(N)
bridges=set(p['bridges']);pending=set(N)-accepted
assert pending and pending<=bridges, f'Cannot assemble: {len(pending-bridges)} non-bridge targets lack actual audit receipts'
assert r.get('receipt_commits') and all(re.fullmatch('[0-9a-f]{40}',x)for x in r['receipt_commits'])
def dfs(k):
 x,b=N.get(k),N.get(k+'.R1');assert bool(x)^bool(b)
 return [x['target']]if x else dfs(k+'.R1.H1')+dfs(k+'.R1.H2')+[b['target']]
todo=[t for t in dfs(m['original_target'])if t in pending];assert len(todo)==len(set(todo))==len(pending)
keys=[f'u60_{a.prefix}_postorder_{i+1:03}'for i in range(len(todo))];kt=dict(zip(todo,keys));deps={}
for t in todo:
 k=t.rsplit('.R',1)[0];needed=(set(dfs(k+'.R1.H1'))|set(dfs(k+'.R1.H2')))-accepted
 assert needed<=set(todo[:todo.index(t)]);deps[kt[t]]=sorted(kt[x]for x in needed)
source='91407315a0b260182aa62d0692da582fa8e865b7';base=m['base_prefix'];delta=m['delta_prefix']
small=dict(source_commit=source,checker=m['checker'],manifest_sha256=hashlib.sha256(a.manifest.read_bytes()).hexdigest(),original=m['original_target'],accepted=sorted(accepted),ready_targets=todo,keys=keys,dependencies=deps,receipt_commits=r['receipt_commits'],prior_closure_sha256=hashlib.sha256(a.closure.read_bytes()).hexdigest(),old_prefix=base,delta_prefix=delta)
a.output.mkdir(parents=True,exist_ok=False)
(a.output/'plan.json').write_text(json.dumps(small,indent=2)+'\n')
newpath={x['path']for x in N.values()if x['source_origin']=='heavy-v1'};official={x['path']for x in m['ancestors']if x['provenance'].startswith('lefttosolve2/open-math-agents/')}
ps={delta+f'manifest{a.prefix}.json'}
for t in todo:
 x=N[t];ps.add((delta if x['path']in newpath else base)+x['path']);ps.update((delta if y['path']in newpath else base)+y['path']for y in x['ordered_ancestry']if y['path']not in official)
(a.output/'source-paths.txt').write_text(''.join('/'+z+'\n'for z in sorted(ps)))
s=a.template.read_text().replace('manifest211.json',f'manifest{a.prefix}.json').replace('# Exact 211 ready bridge reductions only, verified children fully accepted; one worker.','# Exact 211 remaining bridge postorder, child closure gated by prior or earlier same-job exact accepted receipt.').replace('/tmp/q7-u60-211-bridge.XXXXXXXX',f'/tmp/q7-u60-{a.prefix}-postorder.XXXXXXXX').replace('Q7_PLAN u60-211-bridge',f'Q7_PLAN u60-{a.prefix}-postorder')
for k,v in {'source_ref':repr(source),'manifest_sha':repr(small['manifest_sha256']),'prefix':repr(delta)}.items():
 s,n=re.subn(r'^'+k+r'=.*$',k+'='+v,s,count=1,flags=re.M);assert n==1
s,n=re.subn(r'^keys=\([^\n]*\)$','keys=('+' '.join(keys)+')',s,count=1,flags=re.M);assert n==1
s,n=re.subn(r'^selection=.*$',"selection=json.loads(r'''"+json.dumps(small,separators=(',',':'))+"''')",s,count=1,flags=re.M);assert n==1
i=s.index("todo=selection['ready_targets']");j=s.index('newpath={',i)
s=s[:i]+'''todo=selection['ready_targets'];accepted=set(selection['accepted'])
assert len(todo)==len(set(todo))==len(keys) and todo and not set(todo)&accepted
assert set(todo)|accepted==set(nodes)
mapkey=dict(zip(todo,keys))
def postorder(k):
 proof=nodes.get(k);red=nodes.get(k+'.R1')
 return [k] if proof else postorder(k+'.R1.H1')+postorder(k+'.R1.H2')+[red['target']]
assert todo==[t for t in postorder(m['original_target']) if t not in accepted]
for i,t in enumerate(todo):
 assert nodes[t]['kind']=='reductions'
 k=t.rsplit('.R',1)[0]
 needed=(set(dfs(k+'.R1.H1'))|set(dfs(k+'.R1.H2')))-accepted
 assert needed<=set(todo[:i])
 assert sorted(mapkey[x] for x in needed)==selection['dependencies'][mapkey[t]]
'''+s[j:]
# Preserve exact source/lineage specs for runtime acceptance and dependency gate.
marker="(pkg/'cases.json').write_text(json.dumps(cases,indent=2)+'\\n')"
assert marker in s
s=s.replace(marker,marker+"""
specs={k:{'source_sha256':nodes[t]['sha256'],'path':nodes[t]['path'],'ancestry':nodes[t]['ordered_ancestry'],'depends':selection['dependencies'][k]} for k,t in zip(keys,todo)}
(pkg/'gate-specs.json').write_text(json.dumps(specs,indent=2)+'\\n')
""")
s=s.replace(f"hs['manifest{a.prefix}.json']=manifest_sha;hs['cases.json']=getsha((pkg/'cases.json').read_bytes())",f"hs['manifest{a.prefix}.json']=manifest_sha;hs['cases.json']=getsha((pkg/'cases.json').read_bytes());hs['gate-specs.json']=getsha((pkg/'gate-specs.json').read_bytes())")
i=s.index('result=0\nfor key in');s=s[:i]+'''# A dependency only becomes usable after exact acceptance validation in THIS job.
result=0
accepted_keys="$out/accepted-bridge-keys.txt"
: > "$accepted_keys"
for key in "${keys[@]}"; do
  if ! python3 -I - "$pkg/gate-specs.json" "$accepted_keys" "$key" <<'PYGATE'
import sys,json
spec=json.load(open(sys.argv[1]))[sys.argv[3]]
ok=set(open(sys.argv[2]).read().splitlines())
missing=set(spec['depends'])-ok
if missing:
 print('Q7_POSTORDER_SKIP',sys.argv[3],sorted(missing),flush=True);raise SystemExit(1)
PYGATE
  then result=1; continue; fi
'''+s[s.index('  clean_generated',i):]
old='''  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_U60_ACCEPTED $key"
'''
new='''  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256) && python3 -I - "$pkg/gate-specs.json" "$key" "$dest" "$pkg" "$Q7_LOCAL_OMA" <<'PYRECEIPT'
import sys,json,pathlib,hashlib,re
spec=json.load(open(sys.argv[1]))[sys.argv[2]];d=pathlib.Path(sys.argv[3]);pkg=pathlib.Path(sys.argv[4]);oma=pathlib.Path(sys.argv[5])
v=json.load(open(d/'verdict.json'));l=json.load(open(d/'tests/lint.json'));lin=json.load(open(d/'tests/lineage.json'));anc=json.load(open(d/'tests/ancestors.json'))
assert v['ok'] and l['ok'] and v['verdict']=='accepted' and v['file']==spec['path'] and not v['errors']
assert all(v.get(k)==l.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
assert lin['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and lin['sha256']==spec['source_sha256'] and not lin['present']
want=['OMAReductions/R_'+a['path'].split('/')[-1][:-5].replace('.','_')+'.lean' for a in spec['ancestry']]
assert anc['ok'] and not anc['errors'] and anc['checked']==want[::-1]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(pkg/spec['path'])==spec['source_sha256']
for x in spec['ancestry']:
 p=pkg/x['path'];p=p if p.exists() else oma/x['path'];assert sha(p)==x['sha256']
ax=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert ax and 'OMA guard: ok' in v['log'] and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
print('Q7_POSTORDER_EXACT_ACCEPTED',sys.argv[2],flush=True)
PYRECEIPT
  then
    printf '%s\\n' "$key" >> "$accepted_keys"
    echo "Q7_U60_ACCEPTED $key"
'''
assert old in s;s=s.replace(old,new)
(a.output/'run-local.sh').write_bytes(s.encode())
print('exact postorder',len(todo),'prior accepted',len(accepted),'max dependency fan',max(map(len,deps.values())),'runner sha',hashlib.sha256(s.encode()).hexdigest(),flush=True)
