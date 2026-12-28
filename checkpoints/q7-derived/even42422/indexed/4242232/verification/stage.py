from pathlib import Path
import hashlib,json,sys,subprocess
from splice import cut
pkg,d=map(Path,sys.argv[1:])
def sha(b):return hashlib.sha256(b).hexdigest()
base='4242232'
def stage():
 subprocess.run([sys.executable,'-I',str(Path(__file__).with_name('emit.py')),str(pkg),str(d),base],check=True)
 assert sha((d/'index.json').read_bytes())=='fb98d39c9010502fa1afe8912a4a3c9a19bad8cc3e789134d7370f536db22ada'
 m=json.loads((pkg/'manifest.json').read_bytes());tree=json.loads((d/'index.json').read_bytes())['nodes']
 cases=json.loads((pkg/'cases.json').read_bytes())
 pins={p:h for h,p in (l.split() for l in (pkg/'SHA256SUMS').read_text().splitlines())}
 for k,v in tree.items():
  f=d/(k+'.lean');p=v['file'];c=cases['even4_delivery'+k]
  assert v['target']==c['target'] and v['subgoals']==c['subgoals'] and p==c['file']
  b=(f if f.exists() else pkg/p).read_bytes()
  assert sha(b)==v['source'] and v['ancestors']==[pins[q] for q in c['inputs']]
  ops=m[k]['resolutions'] or 0
  if ops>=30000:
   new=cut(b.decode()).encode()
   assert not v['subgoals'] and new.split(b'theorem OMA.solution :')[1].split(b' := by')[0]==b.split(b'theorem OMA.solution :')[1].split(b' := by')[0]
   f.write_bytes(new);b=new
  assert len(b)<=524288
  pins[p]=v['source']=sha(b);v['bytes']=len(b);v['resolutions']=ops
 def post(k):
  return [t for i in range(1,tree[k]['subgoals']+1) for t in post(k+str(i))]+[k]
 plan={'left':post(base+'1'),'right':post(base+'2')+[base]}
 assert plan['left']+plan['right']==post(base) and len(post(base))==len(tree)==40
 (d/'scope.json').write_text(json.dumps(dict(tree=tree,plan=plan),sort_keys=True,separators=(',',':'))+'\n')
stage()

