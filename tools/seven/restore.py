"""Unpack the complete seven-crossing set into a new directory. No search."""
from pathlib import Path as P
import subprocess as sp,sys,zipfile,hashlib,os,shutil,json
z=P(sys.argv[1]).resolve()
out=P(sys.argv[2]).resolve()
def check(d,*manifest):
 sp.run(['sha256sum','--quiet','-c',*manifest],cwd=d,check=True)
def sha(f):
 with f.open('rb') as g:return hashlib.file_digest(g,'sha256').hexdigest()
check(z,'SHA256SUMS')
out.mkdir(exist_ok=False)
def cat(inputs,d):
 with d.open('xb') as g:
  for f in inputs:
   with f.open('rb') as a:shutil.copyfileobj(a,g)
base=out/'Higher-base.zip'
if len(sys.argv)>3:shutil.copyfile(sys.argv[3],base)
else:cat(sorted(z.glob('Higher-base.zip.00?')),base)
assert sha(base)=='5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1'
for line in (z/'SHA256SUMS').read_text().splitlines():
 n=line.split()[1]
 if not n.endswith('.zip'):continue
 with zipfile.ZipFile(z/n) as q:
  for f in q.namelist():
   assert f.startswith(('next/','resume/')) and '..' not in P(f).parts
   dest=out if f.startswith('resume/') else out/'resume'
   if (dest/f).exists():assert (dest/f).read_bytes()==q.read(f)
   else:q.extract(f,dest)
w=out/'resume/next/Seven'
check(w,'Core.sha256','SevenParents.ok')
for row in (w/'foundation.index').read_text().splitlines():
 h,num,ah,sh,rel=row.split()
 assert sha(out/P(rel).parent/(P(rel).name.split('.')[0]+'.lean'))==sh
for k in json.loads((w/'routes.json').read_text()):
 d=w/(('V' if k=='36a33' else 'U')+k)
 cat(sorted(z.glob(d.name+'.lrat.gz.???')),d/'p.lrat.gz')
 check(d,'SEALED','solved')
 print(d.name,'verified',flush=True)
if (w/'FinalSeven.ok').exists():check(w,'FinalSeven.ok')
print('Restored',w)
