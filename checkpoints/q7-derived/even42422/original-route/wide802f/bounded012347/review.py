"""Static consistency check only. No checker jobs or proof credit."""
from pathlib import Path
import json,hashlib,sys,subprocess
assert __debug__
d=Path(__file__).resolve().parent
p=d.parent/'actual-52602606599'
lane=sys.argv[1]
j=json.loads((p/(lane+'.json')).read_bytes())
assert json.loads(subprocess.check_output([sys.executable,'-I','-B',str(p/'verify.py'),lane]))==j
def sha(b):return hashlib.sha256(b).hexdigest()
m=json.loads((d/'scope.json').read_bytes())
r=m['cases'];key=j['failed'];root=key.split('delivery')[-1]
assert r[key]['ordered_sha256']==j['failure']['inputs']
assert j['failure']['source']==m['rejected'] and not j['completeTerminal']
assert m['rejected'] not in [a['sha256'] for a in r.values()]
assert set(r)=={key}|{key+str(i+1)for i in range(r[key]['subgoals'])}
covered={}
for s,a in r.items():
 k=s.split('delivery')[-1]
 b=(d/(k+'.lean')).read_bytes()
 assert sha(b)==a['sha256'] and len(b)==a['size']<= (524288 if s==key else 1894400)
 assert not covered.keys()&a['consumed'].keys()
 covered.update(a['consumed'])
 assert a['ordered_sha256']==r[key]['ordered_sha256']+([] if s==key else [r[key]['sha256']])
 for suffix in ['lint','merged']:
  u=(d/'audit'/(k+'.'+suffix+'.json')).read_bytes()
  assert sha(u)==a[suffix+'_sha256'] and json.loads(u)['ok']
 t=json.loads((d/'audit'/(k+'.lint.json')).read_bytes())
 assert t['file']==a['file']
 if s==key:assert t['target']==j['failure']['target'] and len(t['hypotheses'])==a['subgoals']
 else:
  assert a['target']==r[key]['target']+'.R1.H'+s[-1] and t['theorem']=='OMA.solution'
  assert t['target']=='OMA.R_'+a['target'][:-3].replace('.','_')+a['target'][-3:]
assert covered==json.loads((d/'original.json').read_bytes())['consumed']
print('STATIC ONLY. Complete archive partition. No Lean claim.')

