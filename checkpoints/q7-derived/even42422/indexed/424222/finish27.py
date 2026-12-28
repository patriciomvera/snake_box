import sys,hashlib,json,subprocess,os
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
d=Path(sys.argv[1])
m=json.load(open(d/'bounded.json'))
n=json.load(open("plan.json"))["nodes"]
a=json.load(open(Path(sys.argv[3])/"cases.json"));oma=Path(sys.argv[2]);pin=json.load(open('plan.json'))['checker']
manifest={}
for k in ["42422221113","42422221114","42422221121","42422221122","42422221123","42422221211","42422221212","4242222122","42422222111","42422222112","42422222113","4242222212","424222222","424222311124","424222311131","424222311132","42422231114","42422231121","42422231122","42422231123","42422231211","42422231212","42422231213","4242223122","4242223211","4242223212","424222322"]:
 v=n[k];c=a["even4_delivery"+k];f=c["file"]
 assert not c['subgoals'] and v['file']==f and v['target']==c['target']
 src=(Path(sys.argv[3])/f).read_bytes()
 assert sha(src)==v['source']==c['sha256']
 if k not in m:
  p=oma/f
  with p.open('xb') as w:w.write(src)
  try:
   report=json.loads(subprocess.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin)))
   assert report['ok'] and report==json.load(open('lint.json'))[k]
  finally:p.unlink()
  (d/(k+'.lean')).write_bytes(src)
 b=(d/(k+'.lean')).read_bytes()
 assert sha(b)==m.get(k,v)['source'] and len(b)<=524288 and b'm.poolC' not in b
 parents=[[p,sha((Path(sys.argv[3])/p).read_bytes())]for p in c['inputs']]
 assert [h for p,h in parents]==v['ancestors']
 ch=v['ancestors'][0]
 for h in v['ancestors'][1:]+[sha(b)]:ch=sha(bytes.fromhex(ch+h))
 assert ch==m.get(k,v)['ordered_chain']
 manifest[k]=dict(target=c['target'],file=f,parents=parents,ordered_chain=ch,source=sha(b),prior=v['source'],bytes=len(b),operations=v['resolutions'],repacked=k in m,git=subprocess.check_output(['git','hash-object',d/(k+'.lean')],text=True).strip())
(d/'manifest.json').write_text(json.dumps(manifest,sort_keys=True,separators=(',',':'))+'\n')
print(len(manifest),sum(v['operations'] for v in manifest.values()))