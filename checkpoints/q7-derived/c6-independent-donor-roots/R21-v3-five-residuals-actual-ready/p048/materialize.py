import pathlib,json,sys,hashlib,urllib.request,concurrent.futures,time,subprocess,base64,io,zipfile,importlib.util
p=pathlib.Path(sys.argv[1]);P=json.loads((p/'COHORT.json').read_bytes());L=P['pins'];sha=lambda b:hashlib.sha256(b).hexdigest();gh=lambda b:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest();base='https://raw.githubusercontent.com/patriciomvera/snake_box/'
def get(ref,path,h):
 for i in range(4):
  try:b=urllib.request.urlopen(base+ref+'/'+path,timeout=90).read();break
  except Exception:
   if i==3:raise
   time.sleep(i+1)
 assert sha(b)==h;return b
def pin(k):
 x=L[k];d=p/k;d.parent.mkdir(parents=True,exist_ok=True)
 if not d.exists():d.write_bytes(get(x['ref'],x['path'],x['sha256']))
 assert sha(d.read_bytes())==x['sha256']
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:list(ex.map(pin,L))
M=None;Z=None
if P['sourceKind']=='zip':
 M=json.loads((p/'PARTS-MANIFEST.json').read_bytes());
 def part(x):
  b=get(P['sourceRef'],P['sourceBase']+'/'+x['path'],x['textSHA256']);assert len(b)==x['textBytes'] and gh(b)==x['gitBlobSHA1'];d=base64.b64decode(b,validate=True);assert len(d)==x['decodedBytes'] and sha(d)==x['decodedSHA256'];return d
 with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:b=b''.join(ex.map(part,M['parts']))
 assert sha(b)==M['zipSHA256'] and len(b)==M['zipBytes'];Z=zipfile.ZipFile(io.BytesIO(b));assert Z.testzip()is None;members={r['path']:r for r in M['members']};assert set(Z.namelist())==set(members)
spec=importlib.util.spec_from_file_location('fix',p/'emit-final-map-overlay.py');V=importlib.util.module_from_spec(spec);spec.loader.exec_module(V)
def source(f):
 x=P['sourceFiles'][f];d=p/f;d.parent.mkdir(parents=True,exist_ok=True)
 if d.exists():assert sha(d.read_bytes())==x['sha256'];return
 b=Z.read(f)if Z is not None else get(P['sourceRef'],P['sourceBase']+'/'+f,x['oldSHA']);assert sha(b)==x['oldSHA'] and (M is None or members[f]['sha256']==sha(b))
 if x['patch']=='v3':b,n=V.fix(b)
 else:assert x['patch']=='none'
 assert sha(b)==x['sha256'];d.write_bytes(b)
if Z is None:
 with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:list(ex.map(source,P['sourceFiles']))
else:
 for f in P['sourceFiles']:source(f)
if (p/'SHA256SUMS').exists():subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=p,check=True)
print('V3_RESIDUAL_MATERIALIZED',P['cohort'],len(P['sourceFiles']))
