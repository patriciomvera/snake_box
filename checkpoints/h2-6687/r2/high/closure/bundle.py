import sys, zipfile,hashlib
from pathlib import Path as P
digest=lambda b:hashlib.sha256(b).hexdigest()
def bundle(dest):
 files={}
 def add(path,dst=''):
  path=P(path)
  files[dst or str(path)]=path
 for p in P('../portable').rglob('*'):
  rel=p.relative_to('../portable')
  if p.is_file() and rel.parts[0]!='closure' and p.name!='SHA256SUMS':add(p,'source/'+str(rel))
 for p in ['makeAssembly.py','stock.sh','verify.sh','replay.sh','Inspect.lean','README.md']:add(p)
 add('Inspect.lean','applications/Inspect.lean')
 modules=[]
 for k in ['Six','Seven']:
  d=P('result'+k+'-v5')
  if (d/'opened.txt').exists():
   modules.append('Api'+k)
   for f in ('audit.log','opened.txt'):add(d/f,'evidence/'+k+'-'+f)
   add('six4.log' if k=='Six' else 'seven1.log','evidence/Api'+k+'.log')
 for mod in sorted(P('saved').glob('Batch*.zip')):
  modules.append(mod.stem)
  add(mod)
  f=P('Audit'+mod.stem+'.lean')
  if f.exists():add(f,'applications/'+str(f))
 if any(m.startswith('Batch') for m in modules):modules.append('BatchBase')
 for obj in modules:
  add(obj+'.lean','producers/'+obj+'.lean')
  for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):add(obj+ext,'objects/'+obj+ext)
 for k in ['Five','Seven']:
  if P('assembled/Api'+k+'.olean').exists() and 'Api'+k not in modules:
   add('JoinedFiveSplit.lean' if k=='Five' else 'JoinedSeven.lean','applications/Joined'+k+'.lean')
 for p in P('assembled').glob('*.log'):
  if p.stem.startswith(('Api','Audit','High')):add(p,'evidence/'+p.name)
 for p in P('lower').iterdir():
  if p.name in ('downstream.sh','stream-lower.py','draft-piece.sh','three-run.log','lower-run.log','shadowed-three.log','ApiLower.log','ApiLower.lean','produce-old.sh'):continue
  if p.is_file() and (not p.name.startswith('Api') or p.suffix=='.lean' or P('lower/'+p.name.split('.')[0]+'.sha256').exists()):add(p)
 for name in ('ApiParent','ApiFour','ApiThree'):
  for e in ('.olean','.olean.server','.olean.private','.sha256','.log'):
   assert 'lower/'+name+e in files
 add('bound.ok','evidence/bound.ok')
 add('upper.ok','evidence/upper.ok')
 add('pinned-target.log','evidence/pinned-target.log')
 hashes={}
 with zipfile.ZipFile(dest,'x',zipfile.ZIP_DEFLATED) as z:
  for k,p in sorted(files.items()):
   raw=p.read_bytes()
   hashes[k]=digest(raw)
   z.writestr(k,raw)
  inner=''.join(f'{h}  ./{k[7:]}\n' for k,h in hashes.items() if k.startswith('source/')).encode()
  z.writestr('source/SHA256SUMS',inner)
  hashes['source/SHA256SUMS']=digest(inner)
  z.writestr('SHA256SUMS',''.join(f'{h}  {k}\n' for k,h in hashes.items()))
 with zipfile.ZipFile(dest) as z:
  assert z.testzip()==None
  assert all(digest(z.read(k))==h for k,h in hashes.items())
 h=digest(P(dest).read_bytes())
 print(h,dest,P(dest).stat().st_size)
 P(dest+'.sha256').write_text(h+'  '+P(dest).name+'\n')
if __name__=='__main__':bundle(sys.argv[1])
