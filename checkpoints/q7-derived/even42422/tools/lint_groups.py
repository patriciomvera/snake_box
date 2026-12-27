import os,json,sys,gzip,hashlib,time,subprocess
from pathlib import Path
from convert import cases,root
oma=root/'oma'
repo=root/'public.git'
pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert subprocess.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
def sha(b):return hashlib.sha256(b).hexdigest()
def readrows(g):
 p=root/'build'/g/'verified.jsonl'
 return {v['key']:v for v in map(json.loads,p.open())} if p.exists() else {}
def lint(g):
 base=root/'build'/g
 records=readrows(g)
 parent=cases[g[:-1]]['target']
 for l in (base/'done.log').read_text().splitlines(keepends=True):
  if not l.endswith('\n'):break
  k,name,n,h,ops,cl=l.split()
  if k in records:
   assert records[k]['sha256']==h
   continue
  target=parent+''.join('.R1.H'+x for x in k[len(g)-1:])
  assert name=='OMA.R_'+target[:-3].replace('.','_')+target[-3:]
  path=('proofs/'+target if ops!='None' else 'reductions/'+target+'.R1')+'.lean'
  raw=gzip.decompress((base/'out'/(k+'.lean.gz')).read_bytes())
  assert sha(raw)==h and len(raw)==int(n)<=524288
  f=oma/path
  if f.exists():assert f.read_bytes()==raw
  else:
   with f.open('xb') as fp:fp.write(raw)
  r=subprocess.run(['python3','-I','tools/lint.py',path,'data/catalog.json'],cwd=oma,capture_output=True,env=dict(os.environ,OMA_LINT_BASE=pin))
  assert r.returncode==0 and json.loads(r.stdout)['ok'],(k,r.stderr[:200],json.loads(r.stdout).get('errors',[])[:2] if r.stdout else None)
  v=json.loads(r.stdout)
  assert v['target']==name
  blob=subprocess.check_output(['git','-C',repo,'hash-object','-w','--stdin'],input=raw).decode().strip()
  if ops!='None':f.unlink()
  row=dict(key=k,file=path,target=target,sha256=h,blob=blob,bytes=len(raw),resolutions=int(ops) if ops!='None' else None,ancestors=[records[k[:i]]['sha256'] for i in range(len(g),len(k))],lint='pass',subgoals=len(v.get('hypotheses') or []))
  with (base/'verified.jsonl').open('a') as ledger:print(json.dumps(row,separators=(',',':')),file=ledger)
  records[k]=row
 if (base/'out/manifest.json').exists() and set(records)==json.loads((base/'out/manifest.json').read_text()).keys():
  for k,v in records.items():assert sorted(t for t in records if t[:-1]==k)==[k+str(j+1) for j in range(v['subgoals'])]
  (base/'checked').touch();print('checked',g,flush=True)
if __name__=='__main__':
 todo=set(sys.argv[1:])
 while todo:
  for g in sorted(todo):
   if (root/'build'/g/'done.log').exists():lint(g)
   if (root/'build'/g/'checked').exists():todo.remove(g)
  if todo:time.sleep(5)

