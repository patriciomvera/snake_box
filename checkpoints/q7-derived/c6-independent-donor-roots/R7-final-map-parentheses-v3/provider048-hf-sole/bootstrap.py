import hashlib,io,json,pathlib,subprocess,sys,tempfile,zipfile,concurrent.futures,re,shutil,base64
assert len(sys.argv)==3
ref,mode=sys.argv[1:];assert re.fullmatch(r'[a-f0-9]{40}',ref) and mode in ('--plan','--run')
root=pathlib.Path(tempfile.mkdtemp(prefix='r7-hf-p048-sole-'))
base=f'https://raw.githubusercontent.com/patriciomvera/snake_box/{ref}/checkpoints/q7-derived/c6-independent-donor-roots/R7-final-map-parentheses-v3/provider048-hf-sole/'
H=lambda b:hashlib.sha256(b).hexdigest()
def fetch(name,h):
 assert '/' not in name and '..' not in name
 f=root/name
 subprocess.run(['curl','-q','--proto','=https','--retry','4','--retry-all-errors','--max-time','90','-fsSL',base+name,'-o',str(f)],check=True)
 b=f.read_bytes();assert H(b)==h,name;return b
m=json.loads(fetch('PARTS.json','6238799458da28c4af4878648a091c69d232937fa62500d2e73bff6773b6e3a1'))
def part(x):
 b=base64.b64decode(fetch(x['path'],x['base64SHA256']),validate=True);assert H(b)==x['sha256'] and len(b)==x['bytes'];return b
with concurrent.futures.ThreadPoolExecutor(6) as e:chunks=list(e.map(part,m['parts']))
raw=b''.join(chunks);assert len(raw)==m['zipBytes']==1958778 and H(raw)==m['zipSHA256']
p=root/'package';p.mkdir()
with zipfile.ZipFile(io.BytesIO(raw))as z:
 assert z.testzip()is None
 pins=json.loads(z.read('PUBLIC-SHA256.json'));assert len(pins)==m['fileCount']==111 and set(z.namelist())==set(pins)|{'PUBLIC-SHA256.json'}
 for name,h in pins.items():
  dest=p/name;assert dest.resolve().is_relative_to(p.resolve()) and '..' not in pathlib.PurePosixPath(name).parts
  b=z.read(name);assert H(b)==h;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
c=json.loads((p/'cases.json').read_bytes());assert set(c)=={'r7_p048_37'} and c['r7_p048_37']['sha256']==m['sourceSHA256']
assert len(json.loads((p/'EXTERNAL-CASES.json').read_bytes()))==38
assert m['hardTimeoutSeconds']==2700 and m['maximumCostUSD']==0.0225
if mode=='--run':assert shutil.disk_usage(p).free>40*2**30
print('R7_HF_P048_EXACT_PUBLIC_PACKAGE',ref,'sole',m['sourceSHA256'],'bytes',m['zipBytes'],flush=True)
subprocess.run(['bash','run-hf-p048-sole.sh','--plan','r7_p048_37'],cwd=p,check=True)
if mode=='--run':subprocess.run(['bash','run-hf-p048-sole.sh','--run','r7_p048_37'],cwd=p,check=True)
