"""Prepare one isolated candidate package from exact public immutable V4 bytes. No network, checker, or proof changes."""
import pathlib,hashlib,json,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
repo=pathlib.Path(sys.argv[1]).resolve(); dest=pathlib.Path(sys.argv[2]).resolve()
pin='dc91bafac59e23dd16c4b63dc756612edd34c31c'
key='square5_delivery313111111121'
base='checkpoints/q7-sq3-direct/'
def gitfile(p):
    return subprocess.check_output(['git','-C',str(repo),'show',pin+':'+base+p])
def sha(b):return hashlib.sha256(b).hexdigest()
manifest=dict((r[66:],r[:64]) for r in gitfile('SHA256SUMS').decode().splitlines() if len(r)>66)
def checked(p):
    data=gitfile(p)
    assert sha(data)==manifest[p],p
    return data
def write(p,b):
    path=dest/p;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
case=json.loads(checked('cases.json'))[key]
assert case['sha256']=='2b2e8d203d3136c60326de9998087eb67dd37d440df5f4a5e8beba361c938152'
assert sha(checked(case['file']))==case['sha256']
m=json.loads((here/'input-manifest.json').read_bytes())
assert m['group']==key and m['checker_commit']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert [z['source'] for z in m['inputs']]==case['inputs']+[case['file']]
dest.mkdir(parents=True,exist_ok=False)
for p in ['check-leaves.sh','pins.py','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']:
    write(p,checked(p))
for z in m['inputs'][:-1]:
    p=z['source'];data=checked(p);assert sha(data)==z['original_sha256']==z['actual_sha256'];write(p,data)
candidate=(here/'candidate-fixed.lean').read_bytes()
assert sha(candidate)==m['inputs'][-1]['actual_sha256']=='92019fd8625991cad2c1ab89a9f524d5d652b08f2907ad7c763051a6be017ea5'
case['sha256']=sha(candidate);write(case['file'],candidate);write('cases.json',(json.dumps({key:case},indent=2)+'\n').encode())
write('candidates.sha256',(case['sha256']+'  '+case['file']+'\n').encode())
rows=[sha(p.read_bytes())+'  '+p.relative_to(dest).as_posix() for p in sorted(dest.rglob('*')) if p.is_file()]
write('SHA256SUMS',(''.join(row+'\n' for row in rows)).encode())
print('Exact standalone package ready. Use unchanged check-leaves.sh and dedicated pinned prewarmed FC.')
