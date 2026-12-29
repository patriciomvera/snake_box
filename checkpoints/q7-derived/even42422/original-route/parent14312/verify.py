"""Reconcile provider verdict digests with the frozen ledger. No Lean or workflow invocation."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
route=root.parent
e=route.parent
read=lambda p:json.loads(p.read_bytes())
sha=lambda x:hashlib.sha256(x).hexdigest()
assert __debug__
k='42422442314312';name='even4_delivery'+k
kit=root/'kit'
c=read(kit/'cases.json')[name];v=read(kit/'scope.json')['rows'][k]
a=[sha((kit/x).read_bytes())for x in c['inputs']]
assert a==v['ancestors'] and len(a)==16
b=(kit/c['file']).read_bytes()
assert sha(b)==c['sha256']==v['source'] and c['file']=='reductions/'+v['target']+'.R1.lean'
assert len(b)==5413
lint=read(root/'lint.json')
assert sha((root/'lint.json').read_bytes())==v['lint'] and lint['ok'] and len(lint['hypotheses'])==4
assert lint['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
assert (root/'public.plan').read_text().splitlines()==[' '.join(['Q7_LINEAGE',name,v['source']]+a),'Q7_PLAN '+k+' '+name,'PLAN_ONLY_OK '+k]
r=read(route/'route.json')
registry=read(e/r['baseline_overlay'])['evidence']
sealed={}
for key,p in r['recursive_seals'].items():
 if key.startswith('424224423'):
  t=read(e/p)
  assert t['complete'] and not t['remaining']
  sealed.update(t['receipts'])
provider={}
for j in read(root/'provider.json'):
 if j['conclusion']=='skipped':assert not j['verified'];continue
 assert j['parentHashPresent']==False and not j['prefix1Hits']
 for line in j['verified']:
  key,h=line.split()
  assert key not in provider and str(j['job'])==str(sealed[key]['job']) and h==sealed[key]['verdict']
  provider[key]=h
assert set(sealed)==set(provider) and len(provider)==1046
graph={}
for p in (route/'batch012347').glob('graph.*.json'):graph.update(read(p))
def prefixes(key):return ['0']+[key[:j]for j in range(1,len(key))]
def gaps(key):return [x for x in prefixes(key) if x not in sealed and x not in registry]
keys=read(route/'batch012347/kit/scope.json')['rows']
groups={}
for key,row in keys.items():
 assert graph[key][1:]==[row['source'],row['ordered_chain'],[]]
 missing=gaps(key)
 assert missing[:4]==['4242244','42422442','424224423','4242244231']
 groups.setdefault(key[:11],[]).append([key,missing])
assert sum(map(len,groups.values()))==27
ordered=[];rolling=None
for x,p,h in zip([None,None]+prefixes(k)+[k],c['inputs']+[c['file']],a+[v['source']],strict=True):
 rolling=h if rolling is None else sha(bytes.fromhex(rolling+h))
 if x in graph:assert graph[x][1:3]==[h,rolling]
 ordered.append(dict(id=x,file=p,source=h,chain=rolling,evidence=registry.get(x,'unverified') if x else 'external input'))
assert rolling==v['ordered_chain']
post=[]
def visit(x):
 for kid in graph[x][3]:visit(kid)
 post.append([x,*graph[x]])
visit(k)
assert len(post)==13
print(json.dumps(dict(state='HOLD',standaloneParentVerdict=None,guard=None,axioms=None,ordered=ordered,missingAncestors=gaps(k),parentPostorder=post,heldDirectGroups=groups),indent=2))
