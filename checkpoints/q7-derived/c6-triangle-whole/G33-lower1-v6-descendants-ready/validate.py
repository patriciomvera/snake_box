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
need(key in ('g33v6_lower1_02', 'g33v6_lower1_03', 'g33v6_lower1_04', 'g33v6_lower1_05', 'g33v6_lower1_06', 'g33v6_lower1_07', 'g33v6_lower1_08', 'g33v6_lower1_09', 'g33v6_lower1_10', 'g33v6_lower1_11', 'g33v6_lower1_12', 'g33v6_lower1_13', 'g33v6_lower1_14', 'g33v6_lower1_15', 'g33v6_lower1_16', 'g33v6_lower1_17', 'g33v6_lower1_18', 'g33v6_lower1_19', 'g33v6_lower1_20', 'g33v6_lower1_21', 'g33v6_lower1_22', 'g33v6_lower1_23', 'g33v6_lower1_24', 'g33v6_lower1_25', 'g33v6_lower1_26', 'g33v6_lower1_27', 'g33v6_lower1_28', 'g33v6_lower1_29', 'g33v6_lower1_30', 'g33v6_lower1_31', 'g33v6_lower1_32', 'g33v6_lower1_33', 'g33v6_lower1_34', 'g33v6_lower1_35', 'g33v6_lower1_36', 'g33v6_lower1_37', 'g33v6_lower1_38', 'g33v6_lower1_39', 'g33v6_lower1_40', 'g33v6_lower1_41', 'g33v6_lower1_42', 'g33v6_lower1_43', 'g33v6_lower1_44', 'g33v6_lower1_45', 'g33v6_lower1_46', 'g33v6_lower1_47', 'g33v6_lower1_48', 'g33v6_lower1_49', 'g33v6_lower1_50', 'g33v6_lower1_51', 'g33v6_lower1_52', 'g33v6_lower1_53', 'g33v6_lower1_54', 'g33v6_lower1_55', 'g33v6_lower1_56', 'g33v6_lower1_57', 'g33v6_lower1_58', 'g33v6_lower1_59', 'g33v6_lower1_60', 'g33v6_lower1_61', 'g33v6_lower1_62', 'g33v6_lower1_63', 'g33v6_lower1_64', 'g33v6_lower1_65', 'g33v6_lower1_66', 'g33v6_lower1_67', 'g33v6_lower1_68', 'g33v6_lower1_69', 'g33v6_lower1_70', 'g33v6_lower1_71', 'g33v6_lower1_72', 'g33v6_lower1_73', 'g33v6_lower1_74', 'g33v6_lower1_75', 'g33v6_lower1_76', 'g33v6_lower1_77') and n in (0,2,4) and fn==('reductions/'+target+'.R1.lean' if n else 'proofs/'+target+'.lean'),'exact coherent target filename')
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
