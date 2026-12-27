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
terminal=root.parent/'q7-terminal'
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=terminal,check=True)
candidates=read(terminal/'cases.json')
accepted={r['key'] for r in rows if r['ancestor_proof']}
for path in sorted((root/'accepted').glob('*/receipt.json')):
 tag=path.parent.name
 r,=[r for r in rows if r['key']==tag]
 receipt=read(path)
 lane=receipt['lane']
 candidate=candidates[lane]
 v=read(path.parent/'verdict.json')
 need(receipt['conclusion']=='success' and receipt['public_key']==tag and tag not in accepted,tag)
 need(sha((path.parent/'verdict.json').read_bytes())==receipt['verdict_sha256'],tag)
 need(v['ok'] and v['verdict']=='accepted' and v['type']=='step' and v['polarity']=='proof' and not v.get('hypotheses') and not v.get('errors'),tag)
 need(v['theorem']=='OMA.solution' and v['target']==r['lean_target'] and v['problem']==r['id']==candidate['target'],tag)
 need(v['file']==receipt['file']==candidate['file'] and candidate['subgoals']==0,tag)
 need(sha((terminal/v['file']).read_bytes())==candidate['sha256']==receipt['file_sha256'],tag)
 need(v['prerequisite']==r['parent_file']==receipt['parent'] and r['parent_sha256']==receipt['parent_sha256'],tag)
 need(receipt['base']==(terminal/'oma-main.txt').read_text().strip(),tag)
 log=(path.parent/'check.log').read_text().splitlines()
 need('Starting '+lane in log and 'Official repository base '+receipt['base'] in log,tag)
 need('Verified '+r['id'] in log and 'Client exit 0' in log,tag)
 need('OMA guard: ok' in v['log'] and 'sorryAx' not in v['log'] and "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in v['log'],tag)
 need(all(x in log for x in v['log'].splitlines()),tag)
 need('parents/'+Path(v['prerequisite']).name in candidate['inputs'],tag)
 for f in candidate['inputs']:
  digest=sha((terminal/f).read_bytes())
  need('Proposed ancestor '+Path(f).name+' '+digest in log,tag)
  need(digest==sha((kit/'reductions'/Path(f).name).read_bytes()) if (kit/'reductions'/Path(f).name).exists() else digest==sha((kit/f).read_bytes()),tag)
 accepted.add(tag)
 print('Verified terminal receipt',tag,receipt['url'])
pending=[r for r in rows if r['key'] not in accepted]
distinct={r['sha256'] for r in pending}
print(f"{len(rows)} definitions, {len(accepted)} accepted IDs, {len(pending)} open IDs, {len(distinct)} distinct open expressions")
for c in (5,6):
 fork,=[r for r in rows if r['key']==f'C{c}.H2.H2']
 need((root/'fork'/f'H2-C{c}.txt').read_text().strip()==fork['expression'],fork['key'])
two,=[r for r in rows if r['key']=='C2.H1.H2']
name,short=two['lean_target'].rsplit('.',1)
decl='namespace '+name+'\ndef '+short+' : Prop :=\n  '+two['expression']+'\nend '+name
need(decl in (root/'two-axis'/'Q6TwoAxis.lean').read_text(),two['key'])

# Full parent proofs replace a potential subtree. Count them separately.
top='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1'
expected={'pairroot':(top+'.H4','PAIR.'),'c2_all':(top+'.H1.R1.H1','C2.H1.')}
for path in sorted((root/'direct').glob('*/receipt.json')):
 tag=path.parent.name
 receipt=read(path)
 target,prefix=expected[tag]
 p,j=target.rsplit('.',1)
 candidate=candidates[tag]
 v=read(path.parent/'verdict.json')
 need(receipt['lane']==receipt['public_key']==tag and receipt['conclusion']=='success',tag)
 need(sha((path.parent/'verdict.json').read_bytes())==receipt['verdict_sha256'],tag)
 need(v['ok'] and v['verdict']=='accepted' and v['type']=='step' and v['polarity']=='proof' and not v.get('hypotheses') and not v.get('errors'),tag)
 need(v['theorem']=='OMA.solution' and v['target']=='OMA.R_'+p.replace('.','_')+'.'+j and v['problem']==target==candidate['target'],tag)
 need(v['file']==receipt['file']==candidate['file'] and candidate['subgoals']==0,tag)
 need(sha((terminal/v['file']).read_bytes())==candidate['sha256']==receipt['file_sha256'],tag)
 need(v['prerequisite']=='reductions/'+p+'.lean'==receipt['parent'],tag)
 need(receipt['base']==(terminal/'oma-main.txt').read_text().strip(),tag)
 log=(path.parent/'check.log').read_text().splitlines()
 need('Starting '+tag in log and 'Official repository base '+receipt['base'] in log,tag)
 need('Verified '+target in log and 'Client exit 0' in log,tag)
 need('OMA guard: ok' in v['log'] and 'sorryAx' not in v['log'] and "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in v['log'],tag)
 need(all(x in log for x in v['log'].splitlines()),tag)
 if tag=='pairroot':
  need(not candidate['inputs'],tag)
  need(any(line.split()[1:]==[receipt['parent_sha256'],receipt['parent']] for line in (terminal/'oma-objects.txt').read_text().splitlines()),tag)
 else:
  source='parents/'+p+'.lean'
  need(candidate['inputs']==[source],tag)
  need(sha((terminal/source).read_bytes())==receipt['parent_sha256']==sha((kit/source).read_bytes()),tag)
  need('Proposed ancestor '+p+'.lean '+receipt['parent_sha256'] in log,tag)
 covered=[r for r in rows if r['key'].startswith(prefix)]
 need(len(covered)==(8 if tag=='pairroot' else 4) and all(r['key'] in accepted and r['id'].startswith(target+'.R1.') for r in covered),tag)
 print('Verified complete parent',target,receipt['url'])

# Freeze the public universe at d121e4410d. Direct proofs do not add units.
need(sha((root/'obligations.json').read_bytes())=='324559d1cdd47c4a4dd58b937aae2213fae31d0f63fc985374e999616dfe2146','fixed declaration set changed')
groups=collections.defaultdict(list)
for row in rows:
 groups[row['representative']].append(row)
need(len(groups)==40 and len({r['sha256'] for r in rows})==40,'fixed denominator')
complete=0
lines=[]
for key,bucket in groups.items():
 need(len({r['sha256'] for r in bucket})==1 and bucket[0]['key']==key,key)
 ids=[r['key'] for r in bucket]
 checked=[k for k in ids if k in accepted]
 complete+=bool(checked)
 parent='pairroot' if key.startswith('PAIR.') else 'c2_all' if key.startswith('C2.H1.') else ''
 alt=f'[Direct proof](direct/{parent}/verdict.json)' if parent and (root/'direct'/parent/'receipt.json').is_file() else ''
 links=', '.join(f'[{k}](README.md#ledger)' for k in ids)
 lines.append(f"| {key} | {links} | {'Complete' if checked else 'Pending'} | {', '.join(checked)} | {alt} |")
title=['# Fixed Q7 ledger','',f'**{complete}/40 complete · {40-complete} pending**','',
 'Each row is one distinct proposition from d121e4410d. An accepted proof of an identical statement counts once. The [ID ledger](README.md#ledger) tracks each filing separately. The direct parent proofs replace the listed children without adding credit. Only accepted source proofs count.','',
 '| Representative | Original IDs | Status | Accepted IDs | Parent replacement |','|---|---|---|---|---|']
emit('FIXED.md','\n'.join(title+lines)+'\n')
print(f'{complete}/40 complete, {40-complete} pending across {len(pending)} outstanding IDs')
