import json,hashlib,pathlib,urllib.request,subprocess,concurrent.futures,glob,shutil,tempfile
from pathlib import Path
p=json.load(open('hf-kai5-plan.json'));base=Path.cwd();cache=base/'kai5-source-cache';allfiles=set(p['pins']);sha=lambda b:hashlib.sha256(b).hexdigest()
def get(f):
 x=p['pins'][f];path=cache/f
 if path.exists():b=path.read_bytes()
 else:
  b=None
  for a in glob.glob('/tmp/q7-tripa-warm.*/pkg/'+f)+glob.glob('/tmp/q7-tripa-hf32.*/pkg/'+f):
   q=Path(a).read_bytes()
   if sha(q)==x['sha256']:b=q;break
  if b is None:b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path'],timeout=90).read()
 assert sha(b)==x['sha256'] and len(b)==x['bytes']
 if 'git_blob'in x:assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==x['git_blob']
 path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b);return f
with concurrent.futures.ThreadPoolExecutor(8)as e:list(e.map(get,sorted(allfiles)))
print('Exact source and ancestor pins',len(allfiles),flush=True)
lint=base/'oma-pinned-lint.py';cat=base.parent/'lintbase/data/catalog.json';out=[]
with tempfile.TemporaryDirectory(prefix='kai5-static-lint-')as tmp:
 t=Path(tmp);(t/'reductions').mkdir();(t/'proofs').mkdir()
 for f in (base.parent/'lintbase/reductions').glob('SnakeInBox.snake_small_dimensions*.lean'):shutil.copyfile(f,t/'reductions'/f.name)
 for f in allfiles:
  if '/'in f:shutil.copyfile(cache/f,t/f)
 for k,c in p['cases'].items():
  r=subprocess.run(['python','-I',str(lint),c['file'],str(cat)],cwd=t,capture_output=True,text=True);v=json.loads(r.stdout);assert v['ok'],(k,v['errors']);out.append({'key':k,'source_sha256':c['sha256'],'lint':v,'exit':r.returncode});print(k,'lint OK',flush=True)
Path('hf-kai5-static.json').write_text(json.dumps(out,indent=2)+'\n')
