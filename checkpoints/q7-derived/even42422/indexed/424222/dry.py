"""Exercise the same selector for each contiguous group. No Lean calls or dispatch."""
from pathlib import Path
import sys,subprocess,json,hashlib,tempfile
home=Path(__file__).resolve().parent
plan=json.loads((home/'plan.json').read_bytes())
seen=set(plan['accepted']);out={}
for group,keys in plan['groups'].items():
 with tempfile.TemporaryDirectory(dir=home) as t:
  d=Path(t)/'pkg'
  subprocess.run([sys.executable,home/'select_scope.py',group,*sys.argv[1:],d],check=True)
  order=json.loads((d/'order.json').read_bytes());cases=json.loads((d/'cases.json').read_bytes())
  assert order==['even4_delivery'+k for k in keys] and set(cases)==set(order)
  for g in order:
   k=g[14:];v=plan['nodes'][k];c=cases[g]
   assert k not in seen and all(k+str(i+1) in seen for i in range(c['subgoals']))
   assert [hashlib.sha256((d/q).read_bytes()).hexdigest()for q in c['inputs']+[c['file']]]==v['ancestors']+[v['source']]
   seen.add(k)
  out[group]={p:hashlib.sha256((d/p).read_bytes()).hexdigest()for p in ['cases.json','order.json','nodes.json']}
assert seen==set(plan['nodes'])|set(plan['accepted'])
(home/'dry.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
