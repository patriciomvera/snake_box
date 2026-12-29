"""Verify one public candidate in a clean checkout with pinned proposed ancestors."""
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
spec=json.loads((root/'cases.json').read_text())[key]
target=spec['target']
fn=spec['file']
digest=spec['sha256']
n=spec['subgoals']
need(key in ('g9_v5_p64_range1', 'g9_v5_p64_range2', 'g9_v5_p64_range3', 'g9_v5_p64_range4', 'g9_v5_p65_range1', 'g9_v5_p65_range2', 'g9_v5_p65_range3', 'g9_v5_p65_range4', 'g9_v5_p66_range1', 'g9_v5_p66_range2', 'g9_v5_p66_range3', 'g9_v5_p66_range4', 'g9_v5_p67_range1', 'g9_v5_p67_range2', 'g9_v5_p67_range3', 'g9_v5_p67_range4', 'g9_v5_p68_range1', 'g9_v5_p68_range2', 'g9_v5_p68_range3', 'g9_v5_p68_range4', 'g9_v5_p69_range1', 'g9_v5_p69_range2', 'g9_v5_p69_range3', 'g9_v5_p69_range4', 'g9_v5_p70_range1', 'g9_v5_p70_range2', 'g9_v5_p70_range3', 'g9_v5_p70_range4', 'g9_v5_p71_range1', 'g9_v5_p71_range2', 'g9_v5_p71_range3', 'g9_v5_p71_range4', 'g9_v5_p72_range1', 'g9_v5_p72_range2', 'g9_v5_p72_range3', 'g9_v5_p72_range4', 'g9_v5_p73_range1', 'g9_v5_p73_range2', 'g9_v5_p73_range3', 'g9_v5_p73_range4', 'g9_v5_p74_range1', 'g9_v5_p74_range2', 'g9_v5_p74_range3', 'g9_v5_p74_range4', 'g9_v5_p75_range1', 'g9_v5_p75_range2', 'g9_v5_p75_range3', 'g9_v5_p75_range4', 'g9_v5_p76_range1', 'g9_v5_p76_range2', 'g9_v5_p76_range3', 'g9_v5_p76_range4', 'g9_v5_p77_range1', 'g9_v5_p77_range2', 'g9_v5_p77_range3', 'g9_v5_p77_range4', 'g9_v5_p78_range1', 'g9_v5_p78_range2', 'g9_v5_p78_range3', 'g9_v5_p78_range4', 'g9_v5_p79_range1', 'g9_v5_p79_range2', 'g9_v5_p79_range3', 'g9_v5_p79_range4') and n==0 and fn=='proofs/'+target+'.lean','exact inherited terminal target filename')
p,j=target.rsplit('.H',1)
for rel in spec['inputs']:
    f=root/rel
    with (oma/'reductions'/f.name).open('xb') as h:h.write(f.read_bytes())
    print('Proposed ancestor',f.name,hashlib.sha256(f.read_bytes()).hexdigest())
content=(root/fn).read_bytes()
need(hashlib.sha256(content).hexdigest()==digest,'source checksum')
look=cmd('python3','-I','tools/lint.py','--base-paths',fn).splitlines()
need(fn in look and 'proofs/'+target+'.lean' in look,'lineage checks')
present=git('--literal-pathspecs','ls-tree','--name-only',tip,'--',*look)
(out/'lineage.json').write_text(json.dumps(dict(rev=tip,sha256=digest,queried=look,present=present.splitlines()),indent=2)+'\n')
need(not present,'Conflict with an existing proof or reduction '+present)
(oma/fn).parent.mkdir(exist_ok=True)
with (oma/fn).open('xb') as h:h.write(content)
dest=out/'lint.json'
cmd('bash','tools/check.sh',fn,str(dest),'--batch-lint-only')
data=json.loads(dest.read_text())
need(data['ok'] and data['file']==fn and data['type']==('reduction' if n else 'step'),'lint '+fn)
need(data['target']=='OMA.R_'+p.replace('.','_')+'.H'+j and len(data.get('hypotheses',[]))==n,'target '+fn)
need(data['prerequisite']=='reductions/'+p+'.lean','direct parent')
if not n:need(data['theorem']=='OMA.solution' and data['polarity']=='proof','step')
parent=data['imports']
d=out/'imports'
for name in ['OMAReductions','OMAStatements']:(d/name).mkdir(parents=True)
cmd('lean','--run',oma/'tools/oma_stage.lean',oma,parent,cwd=d)
report=cmd('python3','-I','tools/lint.py','--merged',d,parent)
(out/'ancestors.json').write_text(report)
need(json.loads(report)['ok'] and len(json.loads(report)['checked'])==4+len(spec['inputs']),'ancestry')
print('Official lint and staged ancestry passed',fn,flush=True)
(out/'identifier').write_text(Path(fn).stem+'\n')
(out/'candidate').write_text(fn+'\n')
