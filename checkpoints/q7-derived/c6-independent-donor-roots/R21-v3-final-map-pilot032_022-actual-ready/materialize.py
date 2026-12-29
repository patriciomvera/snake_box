import pathlib,json,sys,hashlib,urllib.request,concurrent.futures,time,subprocess
p=pathlib.Path(sys.argv[1]);P=json.loads((p/'COHORT.json').read_bytes());L=P['sources'];
def get(k):
 x=L[k];d=p/k;d.parent.mkdir(parents=True,exist_ok=True)
 if not d.exists():
  for i in range(4):
   try:b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path'],timeout=90).read();break
   except Exception:
    if i==3:raise
    time.sleep(i+1)
  assert hashlib.sha256(b).hexdigest()==x['sha256'];d.write_bytes(b)
 assert hashlib.sha256(d.read_bytes()).hexdigest()==x['sha256']
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:list(ex.map(get,L))
c=json.loads((p/'cases.json').read_bytes())[P['cohort']];f=p/c['file'];f.parent.mkdir(exist_ok=True);subprocess.run([sys.executable,'-I',str(p/'emit-final-map-overlay.py'),str(p/'ORIGINAL.lean'),str(f),P['oldSHA'],P['newSHA']],check=True)
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=p,check=True);print('FINAL_MAP_MATERIALIZED',len(L)+1)
