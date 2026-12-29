from pathlib import Path
import json,hashlib,shutil,subprocess,os,sys,concurrent.futures
p=Path.cwd();m=p/'R7-lint';b=p.parent/'c6-r7-restored-2355/verify/lintbase';hand=p.parent/'c6triangle-recovery-0000/R7-global-independent-eighth-roots-math-handoff'
for sub in ('reductions','proofs'):(m/sub).mkdir(parents=True,exist_ok=True)
for src in [b/'reductions',hand/'parents',hand/'reductions']:
 for f in src.glob('*.lean'):
  d=m/'reductions'/f.name
  if d.exists():assert d.read_bytes()==f.read_bytes(),f
  else:shutil.copyfile(f,d)
(m/'base-paths').write_bytes((b/'base-paths').read_bytes())
env=dict(os.environ,OMA_LINT_BASE_FILES=str(m/'base-paths'),OMA_LINT_MERGED='1')
for i in map(int,sys.argv[1:]):
 d=p/f'R7-shared-balanced-p{i:03d}-{i+7:03d}-source-only';d=d if (d/'SOURCE-AUDIT.json').exists()else p/f'R7-shared-balanced-p{i:03d}-{i+3:03d}-source-only';j=json.load(open(d/'SOURCE-AUDIT.json'));rows={}
 for f,a in j['sourceFiles'].items():
  dst=m/f
  if dst.exists():assert dst.read_bytes()==(d/f).read_bytes(),f
  else:shutil.copyfile(d/f,dst)
 def lint(z):
  f,a=z;r=subprocess.run(['python','-I',str(b/'tools/lint.py'),f,str(b/'data/catalog.json')],cwd=m,env=env,capture_output=True,text=True)
  assert r.returncode==0,(f,r.stdout,r.stderr)
  return f,dict(sha256=a['sha256'],lint=json.loads(r.stdout))
 with concurrent.futures.ThreadPoolExecutor(max_workers=3)as ex:rows=dict(ex.map(lint,j['sourceFiles'].items()))
 (d/'STATIC-LINT.json').write_text(json.dumps(rows,indent=2)+'\n');print('static',i,len(rows),flush=True)
