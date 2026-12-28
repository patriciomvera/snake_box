import json,hashlib,urllib.request,subprocess,tempfile,sys,shutil,glob
from pathlib import Path
P=json.load(open('h4-activation-plan.json'));A=json.load(open('activation-plan.json'))
base=Path.cwd();lint=base/'oma-pinned-lint.py';catalog=base.parent/'lintbase/data/catalog.json'
for m in [Path('sole'+k+'-bounded.json') for k in ['0201','0205','1001','0215','0219','0222','0223','0228']]:
 r=json.load(open(m));key=r['original'];p=A if key.startswith('tripa_') else P; c=p['cases'][key];d=m.parent/m.stem
 if (d/'static-lint-corrected.json').exists():continue
 out=[]
 with tempfile.TemporaryDirectory(prefix='h4-lint-') as tmp:
  stage=Path(tmp);(stage/'reductions').mkdir()
  for f in (base.parent/'lintbase/reductions').glob('SnakeInBox.snake_small_dimensions*.lean'):
   shutil.copyfile(f,stage/'reductions'/f.name)
  for f in c['inputs']:
   pin=p['pins'][f];blob=None
   for z in glob.glob('/tmp/q7-tripa-warm.*/pkg/'+f):
    v=Path(z).read_bytes()
    if hashlib.sha256(v).hexdigest()==pin['sha256']:blob=v;break
   if blob is None:blob=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=90).read()
   assert hashlib.sha256(blob).hexdigest()==pin['sha256'];t=stage/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(blob)
  for n in r['nodes']:
   f=('reductions/'+n['target']+'.R1.lean') if n['kind']=='reduction' else ('proofs/'+n['target']+'.lean');b=(d/f).read_bytes();assert hashlib.sha256(b).hexdigest()==n['sha256'];t=stage/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
  for n in r['nodes']:
   f=('reductions/'+n['target']+'.R1.lean') if n['kind']=='reduction' else ('proofs/'+n['target']+'.lean');res=subprocess.run(['python','-I',str(lint),f,str(catalog)],cwd=stage,capture_output=True,text=True);x=json.loads(res.stdout);out.append({'file':f,'sha256':n['sha256'],'lint':x,'code':res.returncode});print(key,n['kind'],n.get('steps'),x['ok'],x.get('errors'),flush=True)
 (d/'static-lint-corrected.json').write_text(json.dumps(out,indent=2)+'\n')
