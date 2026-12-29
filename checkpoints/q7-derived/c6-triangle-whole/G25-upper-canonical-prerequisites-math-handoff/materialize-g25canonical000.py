import pathlib,json,sys,hashlib,re,subprocess,shutil
d,actual,t,p,oma=map(pathlib.Path,sys.argv[1:])
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def shat(s):return hashlib.sha256(s.encode()).hexdigest()
assert git(d,'rev-parse','HEAD')=='d1c16a96de4212765139e3f8b75a4b59e5785362'
assert git(actual,'rev-parse','HEAD')=='f522a3b4e6da22c7da710f96a462b2fc3e9fbbbb'
assert git(t,'rev-parse','HEAD')=='4e63dfb008aa036d6b8f97c0176c5453a7b826d2'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
s=d/'checkpoints/q7-derived/c6-triangle-whole/G25-upper-canonical-prerequisites-math-handoff'
assert sha(s/'SHA256SUMS')=='9044ba2f1f550fdbe5937961e05b042e414c8a78cbf18cd815241c10ca4b4940'
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=s,check=True)
c=json.loads((s/'cases.json').read_bytes())['g25canonical_000'];m=json.loads((s/'HANDOFF-MANIFEST.json').read_bytes())
assert m['source_only'] and c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
x=s/c['file'];assert sha(x)==c['sha256']=='efeee8242050633c76291f0202048f4595e5caa5af76959f708d91df4fcd6f17' and x.stat().st_size==164070
assert len(c['inputs'])==7 and [sha(s/x) for x in c['inputs']]==c['ordered_proposed_ancestor_sha256']
q=actual/'checkpoints/q7-derived/acceptance-ledger/g25-upper-half-historic-52381496368/EXACT-ACTUAL-UPPER-HALF.json';assert sha(q)=='0ae8cbcc93f8f1b2c7c837eb9ae6dd2998fb4343d0e3d074b739d2449592bfcb'
r=json.loads(q.read_bytes());f=r['raw'];assert r['actual'] and r['guard'];assert all(shat(f[k])==h for k,h in r['rawHashes'].items())
for line in f['checked.sha256'].splitlines():
 h,k=line.split('  ');assert shat(f[k])==h
v=json.loads(f['verdict.json']);assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log']
a=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log']);assert a and set(re.split(r',\s*',a[1].strip()))<={'propext','Classical.choice','Quot.sound'}
assert r['verdictSHA']==shat(f['verdict.json'])=='0560c7e3243c775bbfecf1b847c6b9b8129a547bbea986be424197e3471aad71'
l=json.loads(f['tests/lineage.json']);assert l['rev']==r['checker'] and l['sha256']==r['sourceSHA']==c['ordered_proposed_ancestor_sha256'][-1] and not l['present']
assert r['orderedAncestors']==[[pathlib.Path(x).name,h] for x,h in zip(c['inputs'][:-1],c['ordered_proposed_ancestor_sha256'][:-1])]
assert 'OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_') in x.read_text().splitlines()[0]
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
t=t/'checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hsh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hsh
p.mkdir();(p/'parents').mkdir();(p/'reductions').mkdir()
for rel in c['inputs']+[c['file']]:shutil.copyfile(s/rel,p/rel)
shutil.copyfile(q,p/q.name)
for f in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/f,p/f)
cases={'g25canonical_000':{**c,'requires':[]}};(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text('g25canonical_000\n')
r=(t/'run-first.sh').read_text()
head=r[:r.index("echo 'e961")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('ZH5_MISMATCH49_FIRST6_ACTUAL_ACCEPTED','G25CANONICAL000_ACTUAL_ACCEPTED')
(p/'run-sole.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_ONLY_CANONICAL000_PLAN',sha(p/'SHA256SUMS'))
