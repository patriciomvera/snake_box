"""Run from the repository root with sparse paths checkpoints/q7-{terminal,derived/center-split}."""
from pathlib import Path
import json,hashlib,sys,base64,gzip,re
root=Path('checkpoints/q7-terminal')
ev=Path('checkpoints/q7-derived/center-split')
cfg=json.loads((root/'cases.json').read_bytes())
dist=json.loads((ev/'distribution.json').read_bytes())['blocks']
assert sorted(i for g in dist for i in g['indices'])==list(range(116))
assert sum(g['pairs'] for g in dist)==1228 and sum(g['live'] for g in dist)==768
assert len(set(i for g in dist for i in g['arm_ids']))==sum(len(g['arm_ids']) for g in dist)==18
sha=lambda b:hashlib.sha256(b).hexdigest()
cs=[cfg['center_split'+str(i)] for i in range(5)]
assert cs[0]['target']==cfg['c2_center24']['target'] and cs[0]['subgoals']==4
files={}
for i,c in enumerate(cs):
 f=c['file']
 if i:
  assert c['inputs']==cs[0]['inputs']+[cs[0]['file']]
  assert c['target']==cs[0]['target']+'.R1.H'+str(i) and c['subgoals']==0
 b=(root/f).read_bytes()
 assert sha(b)==c['sha256'] and len(b)<=524288
 assert all(l=='import Mathlib' or l=='import OMAReductions.R_'+Path(c['inputs'][-1]).stem.replace('.','_') for l in b.decode().splitlines() if l.startswith('import '))
 if i:
  assert sorted(map(int,re.findall(rb'^theorem node(\d+) ',b,re.M)))==dist[i-1]['indices']
  assert sorted(map(int,re.findall(rb'^theorem pair(\d+) ',b,re.M)))==dist[i-1]['arm_ids']
 v=json.loads((ev/f'verdict{i}.json').read_bytes())
 t=json.loads((ev/f'lint{i}.json').read_bytes())
 receipt=json.loads((ev/f'job{i}.json').read_bytes())
 assert receipt['sha256']==sha(b) and receipt['verdict_sha256']==sha((ev/f'verdict{i}.json').read_bytes())
 assert t['ok'] and v['verdict']=='accepted' and v['ok'] and v['file']==f
 assert v['prerequisite']=='reductions/'+Path(c['inputs'][-1]).name
 assert v['target']=='OMA.R_'+c['target'].rsplit('.H',1)[0].replace('.','_')+'.H'+c['target'].rsplit('.H',1)[1]
 assert all(v.get(k)==t.get(k) for k in ('file','type','theorem','target','hypotheses','imports','polarity','prerequisite'))
 assert 'OMA guard: ok' in v['log']
 m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
 assert m and set(re.split(r',\s*',m[1]))<={'propext','Classical.choice','Quot.sound'}
 files[f]=b
 print(sha(b),f)
if len(sys.argv)>1:
 dest=Path(sys.argv[1])
 dest.mkdir(parents=True,exist_ok=False)
 for f,b in files.items():
  (dest/f).parent.mkdir(exist_ok=True)
  (dest/f).write_bytes(b)
