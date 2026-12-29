def audit(raw,paths,src,pin):
 import re,hashlib,json
 assert __debug__ and len(paths)==9 and pin=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
 sha=lambda b:hashlib.sha256(b).hexdigest()
 get=lambda n:json.loads(raw[n])
 result=[];expected={}
 for i,p in enumerate(paths):
  b=src(p);h=sha(b);file=p.replace('parents/','reductions/')
  t=file.split('/')[-1][:-8]
  assert file=='reductions/'+t+'.R1.lean'
  target='OMA.R_'+t[:-3].replace('.','_')+t[-3:]
  th='OMA.R_'+t.replace('.','_')+'_R1.main'
  count=len(re.findall(r'^def H\d+ : Prop',b.decode(),re.M))
  assert 2<=count<=4
  if i==0:
   r=get('c4.status.json');v=get('c4.statement.json');log=raw['c4.check.log']
   assert r['checked_on']==pin and r['sha256']==h and r['verdict']=='accepted'
   assert r['file']==file and r['theorem']==th and r['target']==target and r['hypotheses']==count
   assert 'Client exit 0' in log and 'ACCEPTED: kernel accepted' in log
   evidence='c4.check.log';job=r['job_id'];run=r['workflow']
  elif i==1:
   r=get('rest.receipt.json');v=get('rest.verdict.json');log=v['log'];evidence='rest.verdict.json'
   g=get('rest.guard.json');lin=get('rest.lineage.json')
   assert lin['rev']==r['verified_on']==pin and g['sha256']==lin['sha256']==r['source_sha256']==h
   assert g['parent_sha256']==expected[paths[0]] and r['inputs']==paths[:1]
   assert 'Client exit 0' in raw['rest.check.log'] and log.splitlines()[-1] in raw['rest.check.log']
   job=r['job'];run=r['run']
  else:
   key=['0','4','42','424','4242','42422','424224'][i-2]
   stem='even4_delivery'+key;r=get(stem+'.receipt.json');evidence=stem+'.verdict.json';v=get(evidence);log=v['log']
   assert r['paths']==dict(expected,**{p:h}) and list(r['paths'])==[p]+paths[:i]
   run,job=map(int,re.search('/runs/([0-9]+)/job/([0-9]+)',r['url']).groups())
  if i:
   assert r['verdict_sha256']==sha(raw[evidence].encode())
   assert v['verdict']=='accepted' and 'kernel accepted' in v['reason']
  assert v['ok'] and not v.get('errors') and v['file']==file and v['target']==target and v['theorem']==th and len(v['hypotheses'])==count
  assert 'OMA guard: ok' in log and 'sorryAx' not in log
  ax=re.findall(re.escape("'"+th+"' depends on axioms:")+r'\s*\[([^\]]*)\]',log)
  assert len(ax)==1
  axes=re.split(r',\s*',ax[0].strip())
  assert set(axes)<={'propext','Classical.choice','Quot.sound'}
  if i<2:assert set(axes)==set(r['axioms'])
  expected[p]=h
  result.append(dict(file=p,source=h,target=target,theorem=th,run=run,job=job,guard='ok',axioms=axes,raw=evidence,rawSHA256=sha(raw[evidence].encode())))
 return result
