"""Verify H4 as two ordered batches. Refuse export until every receipt passes."""
from pathlib import Path
import sys,json,re,hashlib,ast
D=Path(__file__).resolve().parent
T=D.parent.parent/'q7-terminal'
def sha(b):return hashlib.sha256(b).hexdigest()
cfg=json.loads((T/'cases.json').read_text())
blocks=json.loads((D/'distribution.json').read_text())['4']
assert sorted(i for b in blocks for i in b['indices'])==list(range(348))
assert len(set(d for b in blocks for d in b['donors']))==sum(len(b['donors']) for b in blocks)==264
plan=json.loads((D/'split4.json').read_text())
def body(key):
 c=cfg[key];b=(T/c['file']).read_bytes()
 assert sha(b)==c['sha256'] and len(b)<=524288
 return b.decode()
def rows(s):return {int(i):x for i,x in re.findall(r'^def e(\d+) : Row := (.*)$',s,re.M)}
def donors(s):return set(re.findall(r'theorem donorAt\d+ : goodPair (.*?) = true :=',s))
def imgs(s):return [p for line in re.findall(r'^def images\d+ .* := (.*)$',s,re.M) for p in ast.literal_eval(line)]
original=body('c3_block4_1')
halves=[body('c3_split4_'+str(i)) for i in (1,2)]
assert sorted(i for t in halves for i in rows(t))==sorted(blocks[0]['indices'])==sorted(rows(original))
for t,p in zip(halves,plan['groups']):
 assert sorted(rows(t))==p['ids'] and rows(t).items()<=rows(original).items() and len(donors(t))==p['donors']
assert donors(halves[0])|donors(halves[1])==donors(original)
assert {ast.literal_eval(x)[0] for x in donors(original)}==set(blocks[0]['donors'])
assert sorted(imgs(halves[0])+imgs(halves[1]))==sorted(imgs(original))
assert len(donors(halves[0])&donors(halves[1]))==73
batches=[{},{}]
for phase,ids,prefix,n in [(0,[0,2,3,4],'c3_block4_',4),(1,[0,1,2],'c3_split4_',2)]:
 parent=cfg['c3_edge24_4' if phase==0 else 'c3_block4_1']
 for i in ids:
  key=prefix+str(i);c=cfg[key];txt=body(key)
  expected=parent['target']+(f'.R1.H{i}' if i else '')
  assert c['target']==expected
  assert c['inputs']==parent['inputs']+([cfg[prefix+'0']['file']] if i else [])
  path=('proofs/'+expected+'.lean') if i else ('reductions/'+expected+'.R1.lean')
  assert path==c['file']
  f=D/(key+'.json')
  if not f.exists():continue
  a=json.loads(f.read_text());v=a['verdict']
  assert a['sha256']==c['sha256'] and 0<a['peak_bytes']<=12*2**30
  assert {p:sha((T/p).read_bytes()) for p in c['inputs']}==a['inputs']
  assert v['ok'] and v['verdict']=='accepted' and v['file']==path
  assert v['prerequisite']=='reductions/'+Path(c['inputs'][-1]).name
  assert v['target']=='OMA.R_'+expected.rsplit('.H',1)[0].replace('.','_')+'.H'+expected.rsplit('.H',1)[1]
  assert txt.splitlines()[:2]==['import '+v['imports'],'import Mathlib']
  assert len(v.get('hypotheses') or [])==c['subgoals']==(0 if i else n)
  assert 'OMA guard: ok' in v['log']
  ax=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
  assert ax and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
  batches[phase][path]=txt.encode()
print('H4 accepted receipts by phase',list(map(len,batches)))
if len(sys.argv)>1:
 assert list(map(len,batches))==[4,3]
 out=Path(sys.argv[1]);out.mkdir()
 for i,batch in enumerate(batches):
  for f,b in batch.items():
   p=out/str(i+1)/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
   print(sha(b),' ',p)
