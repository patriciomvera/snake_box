from pathlib import Path
import json,hashlib,urllib.request,subprocess,tempfile,shutil,glob
A=json.load(open('activation-plan.json'));p=json.load(open('sole0076-bounded-repair.json'));assert p['complete'];c=A['cases']['tripa_0076'];sha=lambda b:hashlib.sha256(b).hexdigest();base=Path.cwd();lint=base/'oma-pinned-lint.py';catalog=base.parent/'lintbase/data/catalog.json'
with tempfile.TemporaryDirectory(prefix='q7-0076-lint-')as tmp:
 d=Path(tmp);(d/'reductions').mkdir()
 for f in (base.parent/'lintbase/reductions').glob('SnakeInBox.snake_small_dimensions*.lean'):shutil.copyfile(f,d/'reductions'/f.name)
 for f in c['inputs']:
  pin=A['pins'][f];b=None
  for z in glob.glob('/tmp/q7-tripa-warm.*/pkg/'+f):
   x=Path(z).read_bytes()
   if sha(x)==pin['sha256']:b=x;break
  if b is None:b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=90).read()
  assert sha(b)==pin['sha256'];q=d/f;q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes(b)
 root=p['accepted_root'];f='reductions/'+root['target']+'.R1.lean';b=(Path('next-major-candidates/tripa_0076')/f).read_bytes();assert sha(b)==root['sha256'];(d/f).write_bytes(b)
 out=[]
 for n in p['nodes']:
  f=('reductions/'+n['target']+'.R1.lean')if n['kind']=='reduction'else 'proofs/'+n['target']+'.lean';b=(Path('sole0076-bounded')/f).read_bytes();assert sha(b)==n['sha256'];q=d/f;q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes(b)
 for n in p['nodes']:
  f=('reductions/'+n['target']+'.R1.lean')if n['kind']=='reduction'else 'proofs/'+n['target']+'.lean';z=subprocess.run(['python','-I',str(lint),f,str(catalog)],cwd=d,capture_output=True,text=True);j=json.loads(z.stdout);assert j['ok']and z.returncode==0,(f,j.get('errors'));out.append({'file':f,'sha256':n['sha256'],'lint':j});print(n['kind'],n.get('steps'),j['ok'],flush=True)
(Path('sole0076-bounded')/'static-lint.json').write_text(json.dumps(out,indent=2)+'\n')
