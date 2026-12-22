"""Check the exact derived reduction in a disposable clean pinned OMA working tree."""
import hashlib,json,os,subprocess as sp,sys
from pathlib import Path
root=Path(__file__).resolve().parent
oma=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
def need(condition,label):
    if not condition:raise SystemExit(label)
def cmd(*args,cwd=oma):
    p=sp.run(args,cwd=cwd,capture_output=True,text=True)
    if p.stderr:print(p.stderr.rstrip(),flush=True)
    if p.returncode or 'were skipped' in p.stderr:raise SystemExit(str(args)+' '+p.stdout[-600:])
    return p.stdout
def git(*args):return cmd('git',*args).strip()
tip=git('rev-parse','HEAD')
need(tip==(root/'oma-main.txt').read_text().strip(),'Checkout does not match the audited upstream pin')
need(not git('status','--porcelain'),'Use a clean checkout')
x='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2'
for key in ['OMA_LINT_BASE_FILES','OMA_CHECK','OMA_CHECK_GIT_SOURCE','OMA_FC_TEMPLATE','LEAN_PATH','LEAN_SRC_PATH']:
    os.environ.pop(key,None)
os.environ.update(OMA_LINT_BASE=tip,OMA_LINT_MERGED='1')
for row in (root/'oma-objects.txt').read_text().splitlines():
    blob,sha,f=row.split()
    need(git('rev-parse',tip+':'+f)==blob and hashlib.sha256((oma/f).read_bytes()).hexdigest()==sha, 'Upstream input changed '+f)
print('Official repository base',tip)
key=sys.argv[3]
i,j,k={'c2':(1,1,3),'c3':(1,2,3),'c4':(1,3,2),'pair':(1,4,4),'c5':(2,1,3),'c6':(2,2,3),'c7':(2,3,2)}[key]
p=f'{x}.H{i}.R1'
target=f'{p}.H{j}'
fn='reductions/'+target+'.R1.lean'
digest={r.split()[1]:r.split()[0] for r in (root/'reductions.sha256').read_text().splitlines()}[fn]
content=(root/fn).read_bytes()
need(hashlib.sha256(content).hexdigest()==digest,'child checksum')
look=cmd('python3','-I','tools/lint.py','--base-paths',fn).splitlines()
need(fn in look and 'proofs/'+target+'.lean' in look,'missing lineage checks')
present=git('--literal-pathspecs','ls-tree','--name-only',tip,'--',*look)
(out/'lineage.json').write_text(json.dumps(dict(rev=tip,sha256=digest,queried=look,present=present.splitlines()),indent=2)+'\n')
need(not present,'Conflict with an existing proof or reduction '+present)
with (oma/fn).open('xb') as h:h.write(content)
dest=out/'lint.json'
cmd('bash','tools/check.sh',fn,str(dest),'--batch-lint-only')
data=json.loads(dest.read_text())
need(data['ok'] and data['file']==fn and data['type']=='reduction','lint '+fn)
need(data['target']=='OMA.R_'+p.replace('.','_')+'.H'+str(j) and len(data['hypotheses'])==k,'target '+fn)
need(data['prerequisite']=='reductions/'+p+'.lean','direct parent')
parent=data['imports']
d=out/'imports'
for name in ['OMAReductions','OMAStatements']:(d/name).mkdir(parents=True)
cmd('lean','--run',oma/'tools/oma_stage.lean',oma,parent,cwd=d)
report=cmd('python3','-I','tools/lint.py','--merged',d,parent)
(out/'ancestors.json').write_text(report)
need(json.loads(report)['ok'] and len(json.loads(report)['checked'])==4,'ancestry')
print('Verified the four pinned ancestors with the official stager and merged-file lint. No proof verdict.')
(out/'identifier').write_text(target+'.R1\n')
