from pathlib import Path
import json,hashlib,urllib.request,concurrent.futures,tempfile,subprocess
P=Path('hf-H3H1-plan.json');p=json.load(open(P));cache=Path('H3H1-source-cache');cache.mkdir(exist_ok=True);sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def get(ref,path):return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=90).read()
def fetch(row):
 f,x=row
 opts=[Path(x['path'].split('/H3H1-bounded/',1)[1])]if '/H3H1-bounded/'in x['path'] else []
 opts += [Path('H3-offer-cache')/f]+[d/f for d in Path('.').glob('*source-cache')]
 b=None
 for a in opts:
  if a.is_file():
   v=a.read_bytes()
   if sha(v)==x['sha256']:b=v;break
 if b is None:b=get(x['ref'],x['path'])
 assert sha(b)==x['sha256']and len(b)==x['bytes'];assert 'git_blob'not in x or blob(b)==x['git_blob']
 q=cache/f;q.parent.mkdir(exist_ok=True,parents=True);q.write_bytes(b)
with concurrent.futures.ThreadPoolExecutor(6)as e:list(e.map(fetch,p['pins'].items()))
b=get(p['claims_ref'],p['claims_path']);assert sha(b)==p['claims_sha256'];(cache/'source-claims.json').write_bytes(b);b=get(p['offer_ref'],p['release_manifest_path']);assert sha(b)==p['release_manifest_sha256'];(cache/'release-manifest.json').write_bytes(b)
s=Path('run-triplea-hf-H3H1.sh').read_text().split("<<'PY'\n",1)[1].split('\nPY\n',1)[0]
Path('hf-H3H1-static-selector.py').write_text(s)
s=s.replace("subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(dest)],check=True)","dest.write_bytes((pathlib.Path('H3H1-source-cache')/f).read_bytes())").replace("subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',claims_url,'-o',str(claims_file)],check=True)","claims_file.write_bytes((pathlib.Path('H3H1-source-cache')/'source-claims.json').read_bytes())")
s=s.replace("subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['offer_ref']+'/'+p['release_manifest_path'],'-o',str(mf)],check=True)","mf.write_bytes((pathlib.Path('H3H1-source-cache')/'release-manifest.json').read_bytes())")
Path('hf-H3H1-stage-local.py').write_text(s)
ph=sha(P.read_bytes())
for shard in p['shards']:
 subprocess.run(['python','hf-H3H1-static-selector.py',str(P),ph,'--plan',shard,''],check=True)
 with tempfile.TemporaryDirectory(prefix='H3H1-staging-')as d:
  pkg=Path(d)/'pkg';pkg.mkdir();subprocess.run(['python','hf-H3H1-stage-local.py',str(P),ph,'--verify-only',shard,str(pkg)],check=True)
print('EXACT UNION',len(p['pins']),'all stage OK',len(p['shards']))
