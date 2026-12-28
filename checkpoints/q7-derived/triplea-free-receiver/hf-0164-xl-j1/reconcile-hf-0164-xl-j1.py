#!/usr/bin/env python3
"""Verify exact accepted TripleA receipts emitted by the pinned free warm runner."""
import sys,re,json,hashlib,gzip,base64,pathlib
P=pathlib.Path(sys.argv[1]); plan=json.loads(P.read_bytes()); log=pathlib.Path(sys.argv[2]).read_text(); shard=sys.argv[3]; job=sys.argv[4]; out=pathlib.Path(sys.argv[5]);out.mkdir(exist_ok=True,parents=True)
assert hashlib.sha256(P.read_bytes()).hexdigest()=="c3408a722c131bac3167bc48f1a265dc96ac50a000592414df472e9c41888770"
keys=set(plan['shards'][shard]);assert len(keys)==1
for k in keys:
 c=plan['cases'][k];p=plan['pins'][c['file']];fix=plan['corrections'][k];assert c['sha256']==p['sha256']==fix['original_sha256'];c['sha256']=fix['corrected_sha256'];p['sha256']=fix['corrected_sha256']
files=['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
extra=['memory-guard.json','resource-telemetry.json','thread-invocations.log'];hashes={}; chunks={}; lineage={}; accepted=set(); rejected={}
def sha(b):return hashlib.sha256(b).hexdigest()
for line in log.splitlines():
 m=re.search(r'Q7_A_(HASH|RECEIPT|LINEAGE|ACCEPTED|UNVERIFIED) (tripa_\d{4})\b(.*)',line)
 if not m:continue
 kind,k,rest=m.groups();assert k in keys,(kind,k)
 args=rest.split()
 if kind=='HASH':
  f,n,h=args; assert f in files+extra; x=(int(n),h); assert hashes.get((k,f),x)==x;hashes[k,f]=x
 elif kind=='RECEIPT':
  f,i,n,c=args;assert f in files+extra; x=(int(n),c); assert chunks.get((k,f,int(i)),x)==x;chunks[k,f,int(i)]=x
 elif kind=='LINEAGE':
  assert lineage.get(k,args)==args;lineage[k]=args
 elif kind=='ACCEPTED':accepted.add(k)
 else: rejected[k]=rest
summary={}
for k in sorted(accepted):
 c=plan['cases'][k]; pins=plan['pins']
 assert k not in rejected
 assert lineage[k]==[c['sha256']]+[pins[f]['sha256'] for f in c['inputs']]
 raw={}
 for f in files+extra:
  n,h=hashes[k,f]; N=chunks[k,f,1][0]; codes=[]
  for i in range(1,N+1):
   cnt,s=chunks[k,f,i];assert cnt==N;codes.append(s)
  b=gzip.decompress(base64.b64decode(''.join(codes),validate=True));assert len(b)==n and sha(b)==h,(k,f)
  raw[f]=b
 checks=dict((f,h) for h,f in (r.split() for r in raw['checked.sha256'].decode().splitlines()))
 assert set(checks)==set(files)-{'checked.sha256'}
 assert all(x.startswith('Q7_STOCK_LEAN -j1 ') for x in raw['thread-invocations.log'].decode().splitlines());assert any('OMASubmission_'in x for x in raw['thread-invocations.log'].decode().splitlines());guard=json.loads(raw['memory-guard.json']);assert not guard['guard_tripped'] and guard['process_exit']==0 and guard['guard_bytes']==112742891520
 assert all(sha(raw[f])==h for f,h in checks.items())
 v,t,lin,anc=[json.loads(raw[f]) for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']]
 assert v['ok'] and v['verdict']=='accepted' and t['ok']
 assert all(v.get(f)==t.get(f) for f in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
 parent,h=c['target'].rsplit('.H',1)
 assert v['file']==c['file'] and v['target']=='OMA.R_'+parent.replace('.','_')+'.H'+h and len(v.get('hypotheses',[]))==c['subgoals'] and v['problem']==c['target']+('.R1' if c['subgoals'] else '') and v['prerequisite']=='reductions/'+parent+'.lean'
 if c['subgoals']:
  assert v['type']=='reduction' and v['theorem']=='OMA.R_'+(c['target']+'.R1').replace('.','_')+'.main'
 else:assert v['type']=='step' and v['polarity']=='proof' and v['theorem']=='OMA.solution'
 assert raw['tests/identifier'].decode().strip()==pathlib.Path(c['file']).stem
 assert lin['rev']==plan['checker'] and lin['sha256']==c['sha256'] and not lin['present'] and c['file'] in lin['queried']
 base='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1'
 base_names=[]
 for _ in range(4):
  base_names.append('OMAReductions/R_'+base.replace('.','_')+'.lean')
  base=base.rsplit('.',2)[0]
 assert anc['ok'] and not anc['errors'] and anc['checked']==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean' for f in reversed(c['inputs'])]+base_names
 # The pinned validator includes the candidate source SHA and proposed ancestor hashes independently in lint.log.
 ll=raw['lint.log'].decode()
 actual=re.findall(r'Proposed ancestor ([^\s]+) ([0-9a-f]{64})',ll)
 assert actual==[(pathlib.Path(f).name,pins[f]['sha256']) for f in c['inputs']]
 m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']); assert m and 'OMA guard: ok' in v['log']
 axes=[x.strip() for x in m[1].split(',') if x.strip()];assert set(axes)<={'propext','Classical.choice','Quot.sound'}
 entry={'job':job,'shard':shard,'target':c['target'],'sha256':c['sha256'],'ordered_inputs':[{'file':f,'sha256':pins[f]['sha256']} for f in c['inputs']],'axioms':axes,'receipt_sha256':sha(raw['checked.sha256']),'files':{f:base64.b64encode(gzip.compress(b,mtime=0)).decode() for f,b in raw.items()}}
 (out/(k+'.json')).write_text(json.dumps(entry,separators=(',',':'))+'\n')
 summary[k]={f:entry[f] for f in ['target','sha256','axioms','receipt_sha256']}
print(json.dumps({'job':job,'shard':shard,'accepted':summary,'failed':rejected,'unsettled':sorted(keys-accepted-set(rejected))},indent=2))

