"""Source-only package preparation: exact 23-node subtree. No checker execution."""
import hashlib,json,pathlib,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
m=json.loads((here/'COMPLETE-MANIFEST.json').read_text())
repo=pathlib.Path(sys.argv[1]).resolve(); dest=pathlib.Path(sys.argv[2]).resolve()
base='checkpoints/q7-sq3-direct/'; pin=m['source_commit']
def gitfile(p): return subprocess.check_output(['git','-C',str(repo),'show',pin+':'+base+p])
def sha(b):return hashlib.sha256(b).hexdigest()
manifest=dict((r[66:],r[:64]) for r in gitfile('SHA256SUMS').decode().splitlines() if len(r)>66)
def checked(p):
    data=gitfile(p)
    assert sha(data)==manifest[p],p
    return data
def write(p,b):
    path=dest/p;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
cases=json.loads(checked('cases.json'))
assert len(m['cases'])==23 and sum(x['subgoals']==0 for x in m['cases'].values())==12
assert sum(x['subgoals']>0 for x in m['cases'].values())==11
dest.mkdir(parents=True,exist_ok=False)
for p in ['check-leaves.sh','pins.py','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']:
    write(p,checked(p))
for entry in m['immutable_source_files']:
    p=entry['path'];data=checked(p);assert sha(data)==entry['sha'];write(p,data)
out={}
for g,c in m['cases'].items():
    spec=cases[g]
    assert all(spec[k]==c[k] for k in ['target','file','sha256','subgoals','inputs'])
    assert c['original_sha256']==spec['sha256']
    if c['source_override'] is not None:
        data=(here/c['source_override']).read_bytes()
        assert sha(data)==c['actual_sha256']
        write(spec['file'],data)
    else: assert sha((dest/spec['file']).read_bytes())==spec['sha256']==c['actual_sha256']
    spec['sha256']=c['actual_sha256'];out[g]=spec
write('cases.json',(json.dumps(out,indent=2)+'\n').encode())
write('candidates.sha256',(''.join(s['sha256']+'  '+s['file']+'\n' for s in out.values())).encode())
rows=[sha(p.read_bytes())+'  '+p.relative_to(dest).as_posix() for p in sorted(dest.rglob('*')) if p.is_file()]
write('SHA256SUMS',(''.join(row+'\n' for row in rows)).encode())
print('Exact full 23-node source package prepared; select GROUP explicitly, skip accepted or active groups.')
