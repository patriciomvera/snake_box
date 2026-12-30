"""Run the single outstanding FRONTIER-8 child with the original pinned runner and an external cgroup monitor."""
import base64,gzip,hashlib,os,sys,time,json,subprocess,runpy,contextlib
from pathlib import Path
D=Path('checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-R7-R21-integral/').resolve()
support=D.parent/'R7-p056-whole-H3-v6c-provider-stage'
work=Path(os.environ['RUNNER_TEMP'])/'donor'
work.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_bytes())
group=sys.argv[2]
assert group in ['R7p48','R21p32']
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()=='4a83a351fb08dfe4a8b2a11711a08abc000ff1ae'
p=J(D/f'sets/{group}-sources.json')
rec=J(D/f'sets/{group}-PARTIAL.json')
os.environ.update(EXPECTED=p['digest'],LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',GIT_TERMINAL_PROMPT='0')
cmd=['python3','-I',str(D/'split-set.py'),group]
log=work/'static.log'
with log.open('w') as f,contextlib.redirect_stdout(f):
    audit=runpy.run_path(str(D/'verify-sets.py'))
    subprocess.run(cmd+['prepare'],stdout=f,check=True)
q=J(work/'queue.json')
assert q==[x for m in p['maps'] for x in m['queue']] and H((work/'queue.json').read_bytes())==p['digest']
t=q[-1]
assert t==rec['failure']['target']
assert t['sha256']=={'R7p48':'bda71f6a9e241d1804f56133001a92f5467c91498d4b7f791401de1f7f03065b','R21p32':'074cc7b190be30facede679816073afb4c11936c35f6eed7f774a080ac4d89e2'}[group]
assert t['key']==group+'_H4_H2' and t['arity']==0
assert gzip.decompress(base64.b64decode(p['sources'][-1][1]))==(work/'archive'/t['file']).read_bytes()
known=audit['known']
for x in q[:-1]:assert known[audit['target'](x['file'])]==x['sha256']
for path,h in t['inputs']:assert known[audit['target'](path)]==h
seen=[];holes=[]
audit['visit'](rec['root'],seen,holes)
assert len(seen)==len(rec['nodes']) and holes==[audit['target'](t['file'])]
assert holes[0] in J(D/'sets/FRONTIER-8.json')['remaining'][group.split('p')[0]]
print('EXACT_SINGLE',t['key'],t['sha256'],len(t['inputs']),holes,flush=True)
if sys.argv[1]=='preflight':sys.exit(0)
assert sys.argv[1]=='check'
cg=Path('/sys/fs/cgroup')
assert os.getpid() in list(map(int,(cg/'cgroup.procs').read_text().split()))
assert 29*2**30<=int((cg/'memory.max').read_text())<=34*2**30
def profile():
    return {k:(cg/k).read_text().strip() for k in ('memory.max','memory.current','memory.peak','memory.events','memory.swap.max') if (cg/k).is_file()}
print('GROUP',profile(),flush=True)
mod=runpy.run_path(str(support/'provider.py'))
with (work/'warm.log').open('w') as f:
    saved=os.dup(1);err=os.dup(2)
    try:
        os.dup2(f.fileno(),1);os.dup2(f.fileno(),2)
        mod['warm'](work)
    except Exception:
        os.dup2(err,2)
        print((work/'warm.log').read_text()[-1200:],file=sys.stderr)
        raise
    finally:
        os.dup2(saved,1);os.dup2(err,2)
os.environ.update(mod['ENV'])
before=profile()
print('BEFORE_CHECK',before,flush=True)
start=time.time()
proc=subprocess.Popen(cmd+[str(len(q)-1)])
peak=0
while True:
    now=profile()
    peak=max(peak,int(now['memory.current']))
    print('SAMPLE',round(time.time()-start),now['memory.current'],now.get('memory.peak'),now['memory.events'].replace('\n',','),flush=True)
    try:proc.wait(timeout=12);break
    except subprocess.TimeoutExpired:pass
out=work/'receipts'/t['key']
meta=dict(before=before,after=profile(),elapsed=time.time()-start,sampledPeak=peak,code=proc.returncode,sha256=t['sha256'])
print('END_PROFILE',json.dumps(meta),flush=True)
if proc.returncode:
    for k in ['metrics.txt','check.log','verdict.json']:
        if (out/k).exists():print(k,(out/k).read_text()[-1500:])
    sys.exit(1)
files={x.name:x.read_text() for x in out.iterdir() if x.name in ['lineage.json','verdict.json','checked.sha256','lint.json','metrics.txt']}
assert json.loads(files['lineage.json'])==t
audit['verify'](json.loads(files['verdict.json']))
b=gzip.compress(json.dumps(files).encode(),mtime=0)
z=base64.b64encode(b).decode()
print('RAW_HEADER',t['key'],H(b),len(z))
for i in range(0,len(z),1600):print('RAW_PART',i,z[i:i+1600])
