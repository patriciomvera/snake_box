import json,hashlib,urllib.request,subprocess,tempfile,shutil,glob,concurrent.futures
from pathlib import Path
base=Path.cwd();P=json.load(open('activation-plan.json'));keys=['tripa_0052','tripa_0164','tripa_0063','tripa_0101','tripa_0059','tripa_0121','tripa_0125','tripa_0127'];lint=base/'oma-pinned-lint.py';cat=base.parent/'lintbase/data/catalog.json';needed=sorted({f for k in keys for f in P['cases'][k]['inputs']});cache=Path('hf-priority8-pins');cache.mkdir(exist_ok=True)
def fetch(f):
 pin=P['pins'][f];d=cache/pin['sha256'];blob=None
 for x in glob.glob('/tmp/q7-tripa-warm.*/pkg/'+f)+glob.glob('/tmp/q7-tripa-hf32.*/pkg/'+f):
  v=Path(x).read_bytes()
  if hashlib.sha256(v).hexdigest()==pin['sha256']:blob=v;break
 if blob is None:blob=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+pin['ref']+'/'+pin['path'],timeout=90).read()
 assert hashlib.sha256(blob).hexdigest()==pin['sha256'];d.write_bytes(blob);return f
with concurrent.futures.ThreadPoolExecutor(6)as e:list(e.map(fetch,needed))
print('Exact pinned ancestors verified',len(needed),flush=True)
for k in keys:
 c=P['cases'][k];d=Path('hf-priority8-fixed');meta=json.load(open(d/(k+'.json')));b=(d/(k+'.lean')).read_bytes();assert hashlib.sha256(b).hexdigest()==meta['corrected_sha256']
 with tempfile.TemporaryDirectory(prefix='tripa-layer-lint-')as tmp:
  t=Path(tmp);(t/'reductions').mkdir();(t/'proofs').mkdir()
  for f in (base.parent/'lintbase/reductions').glob('SnakeInBox.snake_small_dimensions*.lean'):shutil.copyfile(f,t/'reductions'/f.name)
  for f in c['inputs']:shutil.copyfile(cache/P['pins'][f]['sha256'],t/f)
  (t/c['file']).write_bytes(b);r=subprocess.run(['python','-I',str(lint),c['file'],str(cat)],cwd=t,capture_output=True,text=True);v=json.loads(r.stdout);assert v['ok'],(k,v['errors']);meta['static_lint']=v;meta['static_lint_code']=r.returncode;(d/(k+'.json')).write_text(json.dumps(meta,indent=2)+'\n');print(k,'ok',flush=True)
