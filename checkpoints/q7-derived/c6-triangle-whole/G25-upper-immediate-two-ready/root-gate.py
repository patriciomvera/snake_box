import pathlib,json,hashlib,zipfile,re,sys
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json');assert set(C)=={'g25canonical_001','g25canonical_002'} and g in ('h1','h2')
c=C['g25canonical_001' if g=='h1' else 'g25canonical_002'];S=J('SOURCE-CASES.json')
assert sha((p/'SOURCE-SHA256SUMS').read_bytes())=='9044ba2f1f550fdbe5937961e05b042e414c8a78cbf18cd815241c10ca4b4940'
d=J('ACTUAL-000.json');assert d['actual']==d['expected']==1; r=d['rows'][0];a=S['g25canonical_000']; assert r['key']=='g25canonical_000' and r['sourceSHA']==a['sha256'] and r['run']==52560655670 and r['guard'] and r['subgoals']==2
assert r['expectedChildren']==[C[k]['target']for k in ('g25canonical_001','g25canonical_002')]
prior=J('EXACT-ACTUAL-UPPER-HALF.json');assert prior['actual'] and prior['guard'] and prior['sourceSHA']==a['ordered_proposed_ancestor_sha256'][-1]
for f,h in prior['rawHashes'].items():assert sha(prior['raw'][f].encode())==h
def audit(v,l,t,aa,log,h,paths,hs):
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in ax.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for ax in axes)
 assert l['sha256']==h and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and aa['ok'] and len(aa['checked'])==len(paths)+4
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',log,re.M)==hs
 assert aa['checked'][:len(paths)]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(paths)]
 assert all(v.get(x)==t.get(x)for x in ('file','target','imports','theorem','hypotheses','prerequisite','type','polarity'))
raw=prior['raw'];audit(*(json.loads(raw[f])for f in ('verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json')),raw['lint.log'],prior['sourceSHA'],a['inputs'][:-1],a['ordered_proposed_ancestor_sha256'][:-1])
for line in raw['checked.sha256'].splitlines():
 h,f=line.split(None,1);assert sha(raw[f.strip()].encode())==h
z=p/'ACTUAL-000-RAW.zip';assert sha(z.read_bytes())==d['zipSHA']=='d4db2153134cbab4957a13ed5b4ac4133a4f46d3793307b6abee9a20aa6cdbab'
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 def read(f):
  ns=[n for n in zz.namelist()if n.endswith('/g25canonical_000/'+f)];assert len(ns)==1;return zz.read(ns[0])
 for f,h in r['raw'].items():assert sha(read(f))==h
 audit(*(json.loads(read(f))for f in ('verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json')),read('lint.log').decode(),a['sha256'],a['inputs'],a['ordered_proposed_ancestor_sha256'])
 for line in read('checked.sha256').decode().splitlines():
  h,f=line.split(None,1);assert sha(read(f.strip()))==h
assert c['requires']==[]
assert {k:v for k,v in c.items() if k!='requires'}==S['g25canonical_001' if g=='h1' else 'g25canonical_002']
ps=c['inputs'];hs=c['ordered_proposed_ancestor_sha256'];assert ps==a['inputs']+[a['file']] and hs==a['ordered_proposed_ancestor_sha256']+[a['sha256']]
for i,(f,h)in enumerate(zip(ps,hs)):
 assert sha((p/f).read_bytes())==h
 if i:assert ('import OMAReductions.R_'+pathlib.Path(ps[i-1]).stem.replace('.','_')+'\n').encode() in (p/f).read_bytes()
 if i<6:print('INHERITED_SOURCE_ONLY',i,h,flush=True)
 else:print('STRICT_ACTUAL_ANCESTOR',i,h,flush=True)
b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and ('import OMAReductions.R_'+pathlib.Path(ps[-1]).stem.replace('.','_')+'\n').encode() in b
L=J('ROOT-LINT.json')[g];t,j=c['target'].rsplit('.H',1);assert L['ok'] and L['file']==c['file'] and L['target']=='OMA.R_'+t.replace('.','_')+'.H'+j and L['prerequisite']=='reductions/'+t+'.lean' and len(L['hypotheses'])==2
print('G25_IMMEDIATE_ROOT_PLAN',g,c['sha256'],len(ps),2,flush=True)

