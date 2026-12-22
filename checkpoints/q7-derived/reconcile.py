"""Reconcile the 43 actual definitions with their checker records. No network, solver or search."""
from pathlib import Path
import hashlib,json,collections,subprocess,sys
root=Path(__file__).resolve().parent
kit=root.parent/'q7-twenty'
prior=root.parent/'q7-twenty-ledger'
def read(p):return json.loads(p.read_text())
def sha(b):return hashlib.sha256(b).hexdigest()
def need(c,msg):
 if not c:raise SystemExit(msg)
def emit(name,value):
 f=root/name
 if '--write' in sys.argv:f.write_text(value)
 else:need(f.read_text()==value,'Mismatch in '+name)
db=read(prior/'ledger.json')
logged={r['proposed_id']:r for r in read(prior/'subgoals.json')}
proofs={r['target']:r for r in db['descendants']}
need(len(logged)==43 and len(proofs)==2,'baseline')
defs=['import Lean','']
checks=[]
rows=[]
bytext={}
pin='96f3984c6f29315d685b85b17b41e3e50313b993'
for r in db['leaves']:
 c=r['candidate']
 need(c['official']=='accepted',r['key'])
 if not c['subgoals']:continue
 file=kit/c['file']
 need(sha(file.read_bytes())==c['sha256'],r['key'])
 parent=file.stem
 src=file.read_text()
 ns='OMA.R_'+parent.replace('.','_')
 defs.append('namespace '+ns)
 verdict=read(prior/c['verdict'])
 need(verdict['verdict']=='accepted' and verdict['theorem']==ns+'.main',parent)
 for i in range(1,c['subgoals']+1):
  suffix='H'+str(i)
  tag=r['key']+'.'+suffix
  public=parent+'.'+suffix
  lean=ns+'.'+suffix
  raw=logged[public]
  need(raw['parent']==r['key'] and raw['statement']==verdict['hypotheses'][i-1],public)
  need(raw['sha256']==sha(raw['statement'].encode()),public)
  head='def '+suffix+' : Prop :='
  need(src.count(head)==1,public)
  after=src.split(head,1)[1]
  h=after.split('\n\n',1)[0].strip()
  need(raw['statement'].split('\n\n',1)[0]==h,public)
  defs.extend([head+'\n  '+h,''])
  name='check_'+tag.replace('.','_')
  checks.extend(['theorem '+name+' : '+lean+' = (','    '+h.replace('\n','\n  ')+') := rfl',''])
  key=sha(h.encode())
  anchor=bytext.setdefault(key,(tag,lean))
  if anchor[0]!=tag:
   checks.extend(['theorem same_'+name+' : '+lean+' = '+anchor[1]+' := rfl','#print axioms same_'+name,''])
  proof=proofs.get(public)
  if proof:
   res=read(prior/proof['verdict'])
   need(proof['official']=='accepted' and res['verdict']=='accepted' and res['type']=='step' and res['polarity']=='proof' and not res.get('hypotheses') and res['target']==lean and res['theorem']=='OMA.solution' and res['prerequisite']==c['file'] and proof['sha256']==sha((kit/proof['file']).read_bytes()),public)
  rows.append(dict(key=tag,id=public,lean_target=lean,parent_key=c['key'],parent_file=c['file'],parent_sha256=c['sha256'],expression=h,sha256=key,reported_sha256=raw['sha256'],representative=anchor[0],ancestor_proof=proof and proof['key'],line=src[:src.index(head)].count('\n')+1))
 defs.extend(['end '+ns,''])
need(len(rows)==43 and len(bytext)==40 and sum(bool(r['ancestor_proof']) for r in rows)==2,'reconcile')
need(sum(r['reported_sha256']!=r['sha256'] for r in rows)==5,'raw boundaries')
emit('Definitions.lean','\n'.join(defs))
emit('Matches.lean','import Definitions\n\n'+'\n'.join(checks))
emit('obligations.json',json.dumps(dict(base=pin,rows=rows),ensure_ascii=False,indent=2)+'\n')
print('43 definitions, 2 accepted IDs, 41 open IDs, 38 distinct open expressions')
