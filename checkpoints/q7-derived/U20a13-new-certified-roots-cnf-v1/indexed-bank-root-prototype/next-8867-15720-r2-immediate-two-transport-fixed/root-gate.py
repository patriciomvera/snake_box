import pathlib,json,hashlib,zipfile,re,sys
p=pathlib.Path(sys.argv[1]); group=sys.argv[2]
J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((p/'EXACT-HANDOFF.json').read_bytes())=='45d57a3b74d3c57c89c0b86387e181d5c7480f45f704fbe5aaa09bd67dec3eab'
assert sha((p/'STATIC-LINT.json').read_bytes())=='278386a040f19db721f2e0248f064001b3c7c698024efd1dce740aff16b82865'
a=J('EXACT-HANDOFF.json');L=J('STATIC-LINT.json');D=J('ACTUAL-R2.json');C=J('cases.json')
assert set(C)=={'u13_h2_r2_h1_root','u13_h2_r2_h2_root'} and group in ('h1','h2')
assert D['actual']==D['expected']==1 and len(D['rows'])==1 and D['status']=='ACTUAL_ACCEPTED_ONLY'
r=D['rows'][0]; top=a['orderedCases'][0]; assert r['key']=='u13_h2_r2_top' and r['run']==52559987232 and r['sourceSHA']==top['sha256'] and r['guard'] and r['subgoals']==2
z=p/'ACTUAL-R2-RAW.zip';assert sha(z.read_bytes())==D['zipSHA']=='55a4b672b9b0c7ba8be240476ae45de45dd418dba044f97f09c36a05483ff8fb'
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 def read(f):
  h=[n for n in zz.namelist()if n.endswith('/u13_h2_r2_top/'+f)];assert len(h)==1;return zz.read(h[0])
 for f,h in r['raw'].items():assert sha(read(f))==h
 v,ll,t,aa=[json.loads(read(f))for f in ('verdict.json','tests/lineage.json','tests/lint.json','tests/ancestors.json')]
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and 'Client exit 0' in read('check.log').decode()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(w.strip()for w in x.split(',')if w.strip())<={'propext','Classical.choice','Quot.sound'}for x in axes)
 assert ll['sha256']==top['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present']
 pins=[x['sha256'] for x in top['orderedAncestors']]
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',read('lint.log').decode(),re.M)==pins and aa['ok'] and len(aa['checked'])==16 
 assert aa['checked'][:12]==['OMAReductions/R_'+pathlib.Path(x['path']).stem.replace('.','_')+'.lean'for x in reversed(top['orderedAncestors'])]
 assert v['file']==top['file'] and len(t.get('hypotheses',[]))==2 and all(v.get(f)==t.get(f) for f in ('file','target','imports','theorem','hypotheses','prerequisite','type','polarity'))
 for line in read('checked.sha256').decode().splitlines():
  h,f=line.split(None,1);assert sha(read(f.strip()))==h
assert sha((p/top['file']).read_bytes())==top['sha256']
expected=[a['orderedCases'][1],a['orderedCases'][4]]
assert [d['target']for d in expected]==r['expectedChildren']
for g,d in zip(('h1','h2'),expected):
 k=f'u13_h2_r2_{g}_root'; c=C[k];assert c['target']==d['target'] and c['file']==d['file'] and c['sha256']==d['sha256'] and c['requires']==[] and c['subgoals']==d['subgoals']==2
 ps=d['orderedAncestors'];assert ps==top['orderedAncestors']+[{'path':top['file'],'sha256':top['sha256']}]
 assert c['inputs']==[x['path']for x in ps]
 for i,x in enumerate(ps):
  b=(p/x['path']).read_bytes();assert sha(b)==x['sha256']
  if i:assert ('import OMAReductions.R_'+pathlib.Path(ps[i-1]['path']).stem.replace('.','_')+'\n').encode() in b
 b=(p/c['file']).read_bytes();assert sha(b)==c['sha256']==L[c['file']]['sha256'] and len(b)<=524288
 assert ('import OMAReductions.R_'+pathlib.Path(ps[-1]['path']).stem.replace('.','_')+'\n').encode() in b
 l=L[c['file']]['lint'];t,j=c['target'].rsplit('.H',1);assert l['ok'] and l['file']==c['file'] and l['target']=='OMA.R_'+t.replace('.','_')+'.H'+j and l['prerequisite']=='reductions/'+t+'.lean' and len(l['hypotheses'])==2
 if g==group:print('U13_R2_IMMEDIATE_ROOT_PLAN',k,c['sha256'],len(ps),2,flush=True)

