from pathlib import Path
import json,hashlib
sha=lambda x:hashlib.sha256(x).hexdigest()
k='424224423143121'
r=Path('bank3');kit=r/'kit'
v=json.load(open(kit/'scope.json'))['rows'][k]
key='even4_delivery'+k
c=json.load(open(kit/'cases.json'))[key]
assert c['sha256']==v['source']==sha((kit/c['file']).read_bytes())
assert c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0
lint=json.load(open(r/(k+'.lint.json')))
assert lint['ok'] and lint['file']==c['file'] and lint['target']=='OMA.R_'+c['target'][:-3].replace('.','_')+c['target'][-3:]
assert v['lint']==sha((r/(k+'.lint.json')).read_bytes())
a=[sha((kit/p).read_bytes())for p in c['inputs']]
assert a==v['ancestors']
chain=a[0]
for h in a[1:]:chain=sha(bytes.fromhex(chain+h))
assert chain==json.load(open('rows.json'))[k[:-1]][1]
assert sha(bytes.fromhex(chain+v['source']))==v['ordered_chain']
q=json.load(open('original-route/route.json'))
reg=json.load(open(q['baseline_overlay']))['evidence']
sealed={}
for x,p in q['recursive_seals'].items():
 if x.startswith('424224423'):sealed.update(json.load(open(p))['receipts'])
assert not any(x.startswith(k) for x in list(sealed)+list(reg))
ids=['0']+[k[:n]for n in range(1,len(k))]
assert len(a)==len(ids)+2
plan=(r/(k+'.plan')).read_text()
assert plan.splitlines()==[' '.join(['Q7_LINEAGE',key,v['source']]+a),'Q7_PLAN '+k+' '+key,'PLAN_ONLY_OK '+k]
out=dict(status='HOLD_MISSING_RAW',stage='9a09444ff075b067a91b1c8fc452f9f9431dbdd5',selector=k,script=sha((r/'held.sh').read_bytes()),physicalPlan=sha(plan.encode()),scope=v,filenameDigest=sha(c['file'].encode()),targetDigest=sha(c['target'].encode()),parentChain=chain,guard=None,axioms=None,orderedInputs=[dict(path=p,sha256=h,id=i,evidence=reg.get(i,'no standalone verdict in overlay') if i else 'external ancestor')for p,h,i in zip(c['inputs'],a,[None,None]+ids,strict=True)])
assert not (set(ids[7:])&set(reg)) and not (set(ids)&set(sealed))
print(json.dumps(out,indent=2))
