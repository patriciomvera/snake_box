"""Verify staged identities offline. This checks records without running Lean or posting anything."""
from pathlib import Path as P
import re,collections,hashlib,json,subprocess
out=P(__file__).resolve().parent
kit=out.parent/'q7-twenty'
def read(p):return json.loads(p.read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(flag,name):
 if not flag:raise ValueError(name)
for root in (kit,out):
 subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=root,check=True)
db=read(out/'ledger.json')
need(db['base']=='30c05d263aeac19423177c0c8b37696f1847a625','checkpoint')
need(db['upstream']==(kit/'oma-main.txt').read_text().strip(),'revision')
tasks=read(kit/'cases.json')
allowed={'propext','Classical.choice','Quot.sound'}
seen=set()
checked=set()
nested=collections.defaultdict(list)
def confirm(item):
 k=item['key']
 need(k not in checked,k)
 checked.add(k)
 t=tasks[k]
 need(all(item[v]==t[v] for v in t),k)
 src=kit/t['file']
 need(sha(src)==t['sha256'] and src.stat().st_size<=524288,k)
 anc,idx=t['target'].rsplit('.H',1)
 need(P(t['inputs'][-1]).stem==anc,k)
 target='OMA.R_'+anc.replace('.','_')+'.H'+idx
 d=out/'evidence'/k
 lint=read(d/'lint.json')
 need(read(d/'ancestors.json')['ok'] and not read(d/'lineage.json')['present'],k)
 need(lint['ok'] and lint['file']==t['file'] and lint['target']==item['lean_target']==target,k)
 n=t['subgoals']
 need(n==len(lint.get('hypotheses',[])),k)
 need(lint['type']==('step' if not n else 'reduction'),k)
 need(lint['theorem']==item['theorem'],k)
 record=read(d/'guard.json')
 need(record['sha256']==t['sha256'] and set(record['axioms'].split(', '))<=allowed,k)
 cmd=record['guard'].split()
 need(cmd[:3]==['reduction' if n else 'proof',lint['theorem'],target],k)
 need(cmd[3:]==[lint['theorem'][:-4]+'H'+str(i) for i in range(1,n+1)],k)
 for i,h in enumerate(lint.get('hypotheses',[]),1):
  nested[hashlib.sha256(h.encode()).hexdigest()].append(src.stem+'.H'+str(i))
 if item['official']=='accepted':
  v=read(d/'verdict.json')
  need(v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'],k)
  need(all(v.get(a)==lint.get(a) for a in ('target','type','file','polarity','hypotheses','prerequisite','imports','theorem')),k)
  receipt=read(d/'receipt.json')
  need(receipt['source_sha256']==sha(src) and receipt['key']==k and receipt['inputs']==t['inputs'],k+' source')
  need(receipt['verified_on']==db['upstream'] and receipt['verdict_sha256']==sha(d/'verdict.json'),k+' lineage')
  need(v['reason'].startswith('kernel accepted') and 'sorryAx' not in v['log'],k+' kernel')
  report=' '.join(v['log'].split())
  audit=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
  need(audit and audit[1].split(', ')==item['official_axioms']==receipt['axioms'],k+' audit')
  need(set(item['official_axioms'])<=allowed,k+' unexpected axiom')
  log=(d/'check.log').read_text().splitlines()
  need(all(s in log for s in ('Client exit 0','OMA guard: ok',audit[0],'Verified '+src.stem,'Official repository base '+db['upstream'])),k+' client')
  for path in t['inputs']:
   need('Proposed ancestor '+P(path).name+' '+sha(kit/path) in log,k+' ancestor')
  need(receipt['timing'] in log,k+' times')
  need(receipt['source_commit']==item['source_commit'] and receipt['run']==item['workflow_run'] and receipt['job']==item['job'],k+' job')
  need(receipt['evidence'] in ('verified artifact','Actions job log'),k+' evidence type')
  if receipt['evidence']=='verified artifact':
   need(re.fullmatch('sha256:[a-f0-9]{64}',receipt['artifact_digest']),k+' artifact')
  if n==0:
   need(v['theorem']=='OMA.solution' and v['polarity']=='proof' and v['type']=='step',k+' proof')
 else:need(item['official']=='pending' and not (d/'verdict.json').exists(),k)
for r in db['leaves']:
 name=r['key']
 need(r['id'] not in seen,name)
 seen.add(r['id'])
 base=kit/r['parent_file']
 need(sha(base)==r['parent_sha256'],name)
 a,j=name.split('.H')
 record=out/'parents'/a.lower()
 l=read(record/'statement.json')
 meta=read(record/'status.json')
 need(meta['verdict']=='accepted' and meta['kind']=='reduction' and meta['sha256']==sha(base),name)
 need('Client exit 0' in (record/'check.log').read_text(),name)
 need(l['hypotheses'][int(j)-1]==r['statement'],name)
 need(r['id']==base.stem+'.H'+j and r['target']==l['theorem'][:-4]+'H'+j,name)
 actual=base.read_text().split('def H'+j+' : Prop :=',1)[1].split('\n\n',1)[0].strip()
 need(actual==r['statement'] and hashlib.sha256(actual.encode()).hexdigest()==r['statement_sha256'],name)
 if r['candidate']:
  need(r['candidate']['target']==r['id'],name)
  confirm(r['candidate'])
for sub in db['descendants']:
 need(sub['target'].rsplit('.R1.H',1)[0] in seen,'descendant')
 confirm(sub)
need(checked==set(tasks) and len(seen)==20,'inventory')
print(len(seen),'public statements reconciled')
print('Local preflight',db['preflight'])
print('Official verdicts',db['official'])
print('Separate staged descendants',len(db['descendants']))
print('Text-identical secondary obligations', {k:v for k,v in nested.items() if len(v)>1})

groups=re.findall(r'^  (four|profiles|lower|wedge)\) keys=\((.*?)\);;', (kit/'check-leaves.sh').read_text(), re.M)
allkeys=[k for g,keys in groups for k in keys.split()]
need(len(allkeys)==len(tasks) and set(allkeys)==set(tasks),'runner assignment')
need((out/'local-statement-check.log').read_text().count(' : Prop')==20,'targets')
for r in db['leaves']:
 need(r['target']+' : Prop' in (out/'local-statement-check.log').read_text(),r['key'])
def category(r,official):
 t=r['candidate']
 if not t or (official and t['official']!='accepted'):return 'Pending'
 return 'Reduction' if t['subgoals'] else 'Proof'
for official in [False,True]:
 counts=collections.Counter(category(r,official) for r in db['leaves'])
 need(dict(counts)==db['official' if official else 'preflight'],'count mismatch')
print(len(tasks),'distinct files in',len(groups),'groups')
