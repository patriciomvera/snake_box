from pathlib import Path
import json,hashlib,subprocess,os
d=Path('parent14312');out=d/'held';out.mkdir(exist_ok=True)
oma=d/'oma'
sha=lambda b:hashlib.sha256(b).hexdigest()
pin=(d/'kit/oma-main.txt').read_text().strip()
assert subprocess.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
for l in (d/'kit/oma-objects.txt').read_text().splitlines():
 _,h,f=l.split();assert sha((oma/f).read_bytes())==h
order=json.load(open(d/'status.json'))['parentPostorder']
parent='42422442314312'
pc=json.load(open(d/'kit/cases.json'))['even4_delivery'+parent]
paths=pc['inputs']+[pc['file']]
sources={p:(d/'kit'/p) for p in paths}
cases=json.load(open('build/42422442/package/cases.json'))
rows=json.load(open('rows.json'))
for k,kind,h,ch,kids in order:
 if kind=='joint' and k!=parent:
  q=Path('ready'+k[9:len(parent)+1])/(k+'.lean')
  assert sha(q.read_bytes())==h==rows[k][0]
  p=cases['even4_delivery'+k]['file']
  sources[p]=q
  loc=oma/p
  loc.parent.mkdir(parents=True,exist_ok=True)
  if loc.exists():assert loc.read_bytes()==q.read_bytes()
  else:os.link(q,loc)
  (out/(k+'.lean')).write_bytes(q.read_bytes())
held={}
for k,kind,h,ch,kids in order:
 if kind!='joint' or k==parent:continue
 c=cases['even4_delivery'+k];f=c['file']
 assert c['inputs'][:len(paths)]==paths and len(kids)==c['subgoals']
 anc=[sha(sources[p].read_bytes()) for p in c['inputs']]
 digest=anc[0]
 for x in anc[1:]+[h]:digest=sha(bytes.fromhex(digest+x))
 assert digest==ch
 z=subprocess.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
 v=json.loads(z);t=c['target']
 assert v['ok'] and v['file']==f and v['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and len(v.get('hypotheses') or [])==len(kids)
 (out/(k+'.lint.json')).write_bytes(z)
 held[k]=dict(file=f,target=t,orderedInputs=c['inputs'],ancestors=anc,source=h,chain=ch,children=kids,lint=sha(z))
assert len(held)==10
(out/'bindings.json').write_text(json.dumps(held,indent=2)+'\n')
