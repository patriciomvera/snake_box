import pathlib,json,hashlib,re,sys,subprocess
p=pathlib.Path(sys.argv[1]);mode=sys.argv[2];sha=lambda b:hashlib.sha256(b).hexdigest()
C=json.load(open(p/'cases.json'));P=json.load(open(p/'PARENTS.json'));L=json.load(open(p/'SOURCE-LINT.json'));A=json.load(open(p/'SOURCE-LINT-AUDIT.json'));M=json.load(open(p/'CHAIN.json'));keys=M['ordered_keys'];assert keys==list(C);ac=M['anchor_case'];ar=M['anchor']
rule=[l for l in (p/'validate.py').read_text().splitlines() if "'filename')" in l];assert len(rule)==1
def exact_source(c,l):
 f=c['file'];t=c['target'];n=c['subgoals'];a,b=t.rsplit('.H',1);assert sha((p/f).read_bytes())==c['sha256']
 assert l['ok'] and l['file']==f and len(l.get('hypotheses')or[])==n and l['target']=='OMA.R_'+a.replace('.','_')+'.H'+b and l['prerequisite']=='reductions/'+a+'.lean'
 exec(rule[0],dict(fn=f,target=t,n=n,need=lambda ok,msg:None if ok else (_ for _ in ()).throw(AssertionError(msg))))
 for i,x in enumerate(c['inputs']):
  assert sha((p/x).read_bytes())==P[x]
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in (p/x).read_bytes()
 assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
def actual(q,c):
 v=json.load(open(q/'verdict.json'));assert v['ok'] and v['verdict']=='accepted' and v['file']==c['file'] and len(v.get('hypotheses')or[])==c['subgoals'] and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(x.strip()for x in z.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for z in axes)
 line=json.load(open(q/'tests/lineage.json'));assert line['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and line['sha256']==c['sha256']
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==[P[x]for x in c['inputs']]
 a=json.load(open(q/'tests/ancestors.json'));assert a['ok'] and len(a['checked'])==len(c['inputs'])+4
 assert json.load(open(q/'tests/lint.json'))['ok'] and (q/'tests/identifier').read_text().strip()==pathlib.Path(c['file']).stem
 for z in (q/'checked.sha256').read_text().splitlines():
  h,f=z.split(None,1);assert sha((q/f.strip()).read_bytes())==h
 return sha((q/'verdict.json').read_bytes())
def anchor():
 q=p/'accepted-ancestors'/ar;v=json.load(open(q/'ACTUAL-RESULT.json'));assert v['accepted'] and v['exit']==0 and v['source_sha256']==ac['sha256'] and v['ordered_ancestor_shas']==[P[x]for x in ac['inputs']]
 for f,h in v['raw_file_shas'].items():assert sha((q/f).read_bytes())==h
 assert actual(q,ac)==v['verdict_sha256']
 return v['verdict_sha256']
if mode in ['--source-plan','--plan','--run']:
 subprocess.run(['bash',str(p/'anchor-source-stage'/M['anchor_runner']),'--plan',M['anchor_scope']],check=True)
 for k in keys:
  c=C[k];exact_source(c,L[k]['lint']);assert A[k]['source_sha256']==c['sha256'] and A[k]['ordered_ancestor_shas']==[P[x]for x in c['inputs']]
  for x in c['inputs']:
   if x in M['dynamic_roots'] and M['dynamic_roots'][x]!=ar: assert keys.index(M['dynamic_roots'][x])<keys.index(k)
  print('CHAIN_SOURCE_PLAN',k,c['sha256'],c['target'],len(c['inputs']),flush=True)
 if mode=='--source-plan':print('CHAIN_DORMANT_ANCHOR_ACTUAL_REQUIRED',ar,flush=True)
 else:print('CHAIN_ACTUAL_ANCHOR',ar,anchor(),flush=True)
else:
 k=sys.argv[3];run=pathlib.Path(sys.argv[4]);assert k in keys;anchor();exact_source(C[k],L[k]['lint'])
 def at(t):
  q=list(run.glob('result.*/'+t));assert len(q)==1;return actual(q[0],C[t])
 if mode=='--before':
  for t in keys[:keys.index(k)]:at(t)
  print('CHAIN_PRIOR_ACTUAL',k,keys.index(k),flush=True)
 elif mode=='--after':print('CHAIN_ACTUAL_ACCEPTED',k,at(k),flush=True)
 else:raise SystemExit(64)
