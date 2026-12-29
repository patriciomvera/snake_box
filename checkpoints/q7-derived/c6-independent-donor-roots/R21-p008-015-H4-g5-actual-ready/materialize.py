import pathlib,json,sys,hashlib,urllib.request,concurrent.futures,time,subprocess
p=pathlib.Path(sys.argv[1]);P=json.loads((p/'COHORT.json').read_bytes());L={f:dict(ref=x['ref'],path=x['base']+'/'+f,sha256=x['sha256'])for f,x in P['sourceFiles'].items()};L['ACTUAL-PARENT.json']=dict(ref=P['ledgerRef'],path=P['ledgerPath'],sha256=P['ledgerSHA']);L['provider-18174600205.zip']=dict(ref=P['ledgerRef'],path=P['ledgerPath'].rsplit('/',1)[0]+'/raw-18174600205.zip',sha256=P['rawSHA']);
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
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=p,check=True);print('H4_MATERIALIZED',len(L))
