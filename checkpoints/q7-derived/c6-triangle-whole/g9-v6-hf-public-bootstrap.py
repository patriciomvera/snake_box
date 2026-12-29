"""Fetch the immutable exact public stage as individually SHA-verified blobs; no repository credentials."""
import concurrent.futures,hashlib,pathlib,subprocess,sys,tempfile
ref='8cf9034eac3fb64c657c636fc86356722044d22b'
base=f'https://raw.githubusercontent.com/patriciomvera/snake_box/{ref}/checkpoints/q7-derived/c6-triangle-whole/G9-upper-v6-first-coherent-groups-ready/'
manifest='28aa6391e2360f1588fc37082d1a072757fd0c671de56115c6a66ebf7d307e4f'
assert len(sys.argv)==2 and sys.argv[1] in ('g9v6_hf_p96','g9v6_hf_p98_99')
root=pathlib.Path(tempfile.mkdtemp(prefix='q7-g9-v6-public-'))
sha=lambda b:hashlib.sha256(b).hexdigest()
def fetch(f,digest):
 q=root/f;assert q.resolve().is_relative_to(root.resolve());q.parent.mkdir(parents=True,exist_ok=True)
 subprocess.run(['curl','-q','--proto','=https','--retry','4','--retry-all-errors','--max-time','90','-fsSL',base+f,'-o',str(q)],check=True)
 assert sha(q.read_bytes())==digest,f
 return q
f=fetch('SHA256SUMS',manifest);items=[line.split('  ',1)[::-1] for line in f.read_text().splitlines()];assert len(items)==162
with concurrent.futures.ThreadPoolExecutor(8) as ex:
 list(ex.map(lambda x:fetch(*x),items))
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=root,check=True)
print('Q7_V6_PUBLIC_STAGE_VERIFIED',ref,len(items)+1,flush=True)
subprocess.run(['python3','-I','verify-actual.py','.'],cwd=root,check=True)
group=sys.argv[1]
subprocess.run(['bash','run-coherent-hf.sh','--plan',group],cwd=root,check=True)
subprocess.run(['bash','run-coherent-hf.sh','--run',group],cwd=root,check=True)
