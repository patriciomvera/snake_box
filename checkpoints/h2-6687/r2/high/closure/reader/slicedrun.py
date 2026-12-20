import sys, subprocess as sp, os, time, hashlib, resource, re
from pathlib import Path as P
import streambank as sb
from concurrent.futures import ThreadPoolExecutor
def pipeline(iterator):
 with ThreadPoolExecutor(max_workers=1) as pool:
  pending=pool.submit(next,iterator,None)
  while True:
   v=pending.result()
   if v is None:break
   pending=pool.submit(next,iterator,None)
   yield v
from tempfile import TemporaryDirectory
home=P(__file__).resolve().parent
D=home.parent
L=D.parents[1]
case=sys.argv[1]
assert case in list('ABCDEFG')+'B1 B2 E1 E2 F1 F2'.split()+['Join','Y1','Y2','Y3','Y4','YJoin']
src='Batch'+case
tick=time.monotonic()
def report(*args):print(round(time.monotonic()-tick,2),*args,flush=True)
def verify(path,b):
 with path.open('xb') as f:f.write(b)
 with path.open('rb') as f: assert hashlib.file_digest(f,'sha256').digest()==hashlib.sha256(b).digest()
def mem():
 stat=dict(t.split() for t in P('/sys/fs/cgroup/memory.stat').read_text().splitlines())
 return sum(int(stat[k]) for k in ['anon','shmem','kernel'])
def run(d):
 bank=d/'bank';bank.mkdir()
 for name,raw in sb.base():verify(bank/(name+'.olean'),raw)
 seq=(home/(src+'.names')).read_text().splitlines()
 idx={m:int(n) for m,n,*_ in (l.split() for l in (home/'higher.tsv').read_text().splitlines())}
 report('Verified shared input objects',len(list(bank.iterdir())),len(seq),mem())
 path=[bank,home,D/'join56',D/'pin',L/'units/diag',L/'verified',L/'../shared-counts/diagnostic',L/'local-base/bobjs',L/'../shared-counts/private-defs']
 env=dict(os.environ,LEAN_SYSROOT=sp.check_output(['lean','--print-prefix'],text=True).strip(),Q7_STAGE=str(bank),LEAN_PATH=os.pathsep.join(map(str,path)),MALLOC_ARENA_MAX='2',LEAN_NUM_THREADS='1')
 dst=P(os.environ.get('RESULT',str(home)))/(src+'.olean')
 assert not dst.exists()
 proc=sp.Popen([str(home/'read-public'),src+'.lean',str(dst)],env=env,stdin=sp.PIPE,stdout=sp.PIPE,text=True,bufsize=1)
 try:
  for i,(name,raw) in enumerate(pipeline(sb.objects(d,seq))):
   while mem()>11600000000 and os.getenv("OTHER_JOB") and P("/proc/"+os.environ["OTHER_JOB"]).exists(): time.sleep(2)
   if mem()>14500000000:raise MemoryError('guard before '+name)
   path=bank/(name+'.olean')
   verify(path,raw)
   # Keep almost all ordinary mappings on tmpfs. Only park large objects
   # when necessary for this batch. Never modify the pinned source.
   import shutil
   park=len(raw)>=1000000 and shutil.disk_usage(d).free<650000000
   proc.stdin.write(name+(' '+str(path) if park else '')+'\n');proc.stdin.flush()
   msg=proc.stdout.readline().strip()
   if msg!='read '+name:raise RuntimeError((name,msg,proc.poll()))
   if park:(bank/name).mkdir() # keep module prefix available for the subsequent .ir.sig probe
   if park:path.unlink() # only the just-created verified scratch copy. original and its loaded mapping stay live
   if i%30==0 or i+1==len(seq):report('Imported',i+1,name,'memory',mem())
  proc.stdin.write('end\n');proc.stdin.flush()
  text=''
  for line in proc.stdout:
   print(line,end='',flush=True);text+=line
  code=proc.wait()
  report('Lean exit',code,'rssKiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
  assert code==0 and 'COMPLETE' in text and dst.stat().st_size>0
  assert not re.search('sorryAx|error:|uses .sorry.',text)
  axs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)
  expected={"B1":2,"B2":2,"E1":2,"E2":1,"F1":1,"F2":1,"A":4,"B":4,"C":1,"D":1,"E":3,"F":2,"G":1,"Join":2,"Y1":3,"Y2":3,"Y3":4,"Y4":2,"YJoin":2}[case]
  assert len(axs)==expected and all(set(a.replace(',',' ').split())<={'propext','Classical.choice','Quot.sound'} for _,a in axs)
  report('CHECKED',src,hashlib.sha256(dst.read_bytes()).hexdigest())
 finally:
  proc.stdin.close()
  if proc.poll() is None:
   tail=proc.stdout.read()
   if tail:print(tail[-1200:])
   proc.wait()
with TemporaryDirectory(dir=os.environ['TMPDIR'],prefix='sole-') as temp:
 run(P(temp))
