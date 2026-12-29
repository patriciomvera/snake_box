import hashlib,io,json,pathlib,subprocess,sys,tempfile,zipfile,concurrent.futures,re,shutil
assert len(sys.argv)==4
ref,label,mode=sys.argv[1:]
assert re.fullmatch(r'[a-f0-9]{40}',ref) and label in ('128','144','160','176','192','208','224','240') and mode in ('--plan','--run')
base=f'https://raw.githubusercontent.com/patriciomvera/snake_box/{ref}/checkpoints/q7-derived/c6-independent-donor-roots/R7-HF8-sole-transport/'
H=lambda b:hashlib.sha256(b).hexdigest()
root=pathlib.Path(tempfile.mkdtemp(prefix='r7-hf-sole-'))
def fetch(name,h):
 assert '/' not in name and '..' not in name
 f=root/name
 subprocess.run(['curl','-q','--proto','=https','--retry','4','--retry-all-errors','--max-time','90','-fsSL',base+name,'-o',str(f)],check=True)
 b=f.read_bytes();assert H(b)==h,name;return b
m=json.loads(fetch('PARTS.json','389443f3d87ff71433c7349621badc698c6c9283bb11ce15f8a7947fee5163bd'))
with concurrent.futures.ThreadPoolExecutor(4) as e:
 chunks=list(e.map(lambda x:fetch(x['path'],x['sha256']),m['parts']))
assert all(len(b)==a['bytes']for a,b in zip(m['parts'],chunks))
raw=b''.join(chunks);assert len(raw)==m['zipBytes']==2188138 and H(raw)==m['zipSHA256']=='b9da01c82fbe2e287f9da1d5d164704e30643476c91a5067e5ca4a64c5e0be7e'
p=root/'package';p.mkdir()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.testzip() is None
 pins=json.loads(z.read('PUBLIC-SHA256.json'));assert len(pins)==61 and set(z.namelist())==set(pins)|{'PUBLIC-SHA256.json'}
 for name,h in pins.items():
  dst=p/name;assert dst.resolve().is_relative_to(p.resolve()) and not pathlib.PurePosixPath(name).is_absolute() and '..' not in pathlib.PurePosixPath(name).parts
  b=z.read(name);assert H(b)==h;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
 for f in ('cases.json','PARENT-CASES.json','ROOT-READINESS.json'):shutil.copyfile(p/'selectors'/label/f,p/f)
# Selected package remains exact SHA-pinned, one candidate, no repeated accepted roots.
subprocess.run(['bash','-c','find . -type f ! -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS'],cwd=p,check=True)
assert shutil.disk_usage(p).free>40*2**30
print('R7_HF_EXACT_PUBLIC_PACKAGE',label,ref,flush=True)
subprocess.run(['bash','run-hf-sole.sh','--plan',f'r7_p{label}_shared_depth4'],cwd=p,check=True)
if mode=='--run':subprocess.run(['bash','run-hf-sole.sh','--run',f'r7_p{label}_shared_depth4'],cwd=p,check=True)
