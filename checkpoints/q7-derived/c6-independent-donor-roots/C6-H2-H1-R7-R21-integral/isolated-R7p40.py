"""Run the single outstanding R7p40 child with the original pinned runner and an external cgroup monitor."""
import base64,gzip,hashlib,os,sys,time,json,subprocess,runpy,contextlib
from pathlib import Path
D=Path('checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-R7-R21-integral/').resolve()
support=D.parent/'R7-p056-whole-H3-v6c-provider-stage'
work=Path(os.environ['RUNNER_TEMP'])/'donor'
work.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_bytes())
os.environ.update(EXPECTED='47e0efe94fa488824e31c074e3d3ab2632a1768a333d7cae6ddce6870ad4dae9',LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',GIT_TERMINAL_PROMPT='0')
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()=='46ff5b7ff19d1126cb9bd8a1d857b449cb7f17a4'
cmd=['python3','-I',str(D/'split-final.py'),'R7p40']
log=work/'static.log'
with log.open('w') as f,contextlib.redirect_stdout(f):
    audit=runpy.run_path(str(D/'verify-split.py'))
    subprocess.run(cmd+['prepare'],stdout=f,check=True)
q=J(work/'queue.json')
p=J(D/'split/R7p40-sources.json')
assert q==p['queue'] and H((work/'queue.json').read_bytes())==os.environ['EXPECTED']
t=q[2]
assert t==J(D/'split/EXACT-STOP.json')['failure']['target']
assert t['sha256']=='15c72a881a841cbe3f29a303f3f96511d99f3043a35431e6e4bd13f923d25e70'
assert t['key']=='R7p40_H4_H2' and t['arity']==0
assert gzip.decompress(base64.b64decode(p['sources'][2][1]))==(work/'archive'/t['file']).read_bytes()
known=audit['known']
for x in q[:2]:assert known[audit['target'](x['file'])]==x['sha256']
for path,h in t['inputs']:assert known[audit['target'](path)]==h
seen=[];holes=[]
audit['visit'](p['root'],seen,holes)
assert len(seen)==41 and holes==[audit['target'](t['file'])]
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
proc=subprocess.Popen(cmd+['2'])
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
