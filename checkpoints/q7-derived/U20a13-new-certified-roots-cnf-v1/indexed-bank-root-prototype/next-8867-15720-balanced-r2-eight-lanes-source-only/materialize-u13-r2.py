import pathlib,json,sys,hashlib,re,subprocess,shutil
d,prior,p,oma=map(pathlib.Path,sys.argv[1:])
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert git(d,'rev-parse','HEAD')=='c617ba639d3a0d37bf830bbc32c1da946b56733c'
assert git(prior,'rev-parse','HEAD')=='5f8b02855fc503ee29e8b7d7fe1e539ef45998ef'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
base=pathlib.Path('checkpoints/q7-derived/U20a13-new-certified-roots-cnf-v1/indexed-bank-root-prototype')
s=d/base/'next-8867-15720-balanced-r2-eight-lanes-source-only'
t=prior/base/'sixth-midpoint-origin-only/pkg'
h=s/'EXACT-HANDOFF.json';assert sha(h)=='45d57a3b74d3c57c89c0b86387e181d5c7480f45f704fbe5aaa09bd67dec3eab'
j=json.loads(h.read_bytes());c=j['orderedCases'][0];assert j['sourceOnly'] and len(j['orderedCases'])==7 and len(j['lanes'])==8
assert j['priorOrderedPins']==c['orderedAncestors'] and len(c['orderedAncestors'])==12
x=s/c['file'];assert sha(x)==c['sha256']=='9dd2ee988543a70eb61cdf78f67a44a6b60d946458963354cfcc2a7750a2b4d9' and x.stat().st_size==c['bytes']
assert c['file']=='reductions/'+c['target']+'.R2.lean' and c['subgoals']==2
assert 'OMAReductions.R_'+pathlib.Path(c['orderedAncestors'][-1]['path']).stem.replace('.','_') in x.read_text().splitlines()[0]
p.mkdir();(p/'reductions').mkdir()
for a in c['orderedAncestors']:
 assert sha(t/a['path'])==a['sha256'];shutil.copyfile(t/a['path'],p/a['path'])
z=json.loads((t/'ACTUAL-EIGHT-MIDPOINTS.json').read_text());a=next(x for x in z['rows'] if x['key']=='mid05')
assert z['actual']==8 and z['missing']==z['duplicates']==0 and z['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert a['sourceSHA']==j['parentSourceSHA']==c['orderedAncestors'][-1]['sha256'] and a['guard'] and a['orderedAncestors']==[[pathlib.Path(x['path']).name,x['sha256']] for x in c['orderedAncestors'][:-1]]
v=t/'mid05-actual-verdict.json';assert sha(v)==a['verdictSHA']=='98c2c389cebbc7161d0963257cf3bfd5ab3471292da557ddc766e3a8a79befa9'
r=json.loads(v.read_bytes());assert r['ok'] and r['verdict']=='accepted' and 'OMA guard: ok' in r['log']
m=re.search(r'depends on axioms:\s*\[([^\]]*)\]',r['log']);assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
l=json.loads((t/'mid05-actual-lineage.json').read_bytes());assert l['rev']==z['checker'] and l['sha256']==a['sourceSHA'] and not l['present']
for f in ['ACTUAL-EIGHT-MIDPOINTS.json','mid05-actual-verdict.json','mid05-actual-lineage.json']:shutil.copyfile(t/f,p/f)
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hsh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hsh
for f in ['check-leaves.sh','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/f,p/f)
# Local validation adapter changes only filename from R1 to exact R2, not OMA checker, guard, or Lean.
assert sha(t/'validate.py')=='df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1'
val=(t/'validate.py').read_text();assert val.count("target+'.R1.lean'")==1
(p/'validate.py').write_text(val.replace("target+'.R1.lean'","target+'.R2.lean'"))
shutil.copyfile(x,p/c['file']);cases={'u13_h2_r2_top':{**c,'inputs':[x['path'] for x in c['orderedAncestors']],'requires':[]}}
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text('u13_h2_r2_top\n')
r=(t.parent/'run-sixth-midpoint-origin-only.sh').read_text()
head=r[:r.index("echo '57a313")].replace('[[ $# = 4 ]]\n[[ "$4" =~ ^shard1$ ]]','[[ $# = 3 ]]')+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('U13_NEXT_PACKET_GROUP_ACTUAL_ACCEPTED','U13_H2_R2_TOP_ACTUAL_ACCEPTED')
(p/'run-sole.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_SOLE_R2_PLAN',sha(p/'SHA256SUMS'))
