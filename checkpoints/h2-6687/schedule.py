import os,sys,re,subprocess,time,graphlib,concurrent.futures as cf
from pathlib import Path as P
roots=list((P(os.environ['BOARD_TMP'])/'bmath').iterdir())
roots.append(P(os.environ["F"]))
out=P(os.environ['BOARD_TMP'])/'bobjs'
out.mkdir(exist_ok=True)
os.environ['LEAN_PATH']=str(out)
parser=subprocess.Popen(["lean","--run",str(P(__file__).with_name("Imports.lean"))],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
src={}; dag={}
def visit(m):
 if m in dag:return
 path=P(m.replace('.','/')+'.lean')
 for root in roots:
  if (root/path).exists(): break
 else:return
 src[m]=root,path
 print(root/path,file=parser.stdin,flush=True)
 line=parser.stdout.readline()
 assert line
 imports=line.split()
 dag[m]=[]
 for i in imports:
  visit(i)
  if i in dag:dag[m].append(i)
for m in sys.argv[1:] or ['Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph','Mathlib.Data.Finset.SymmDiff','Mathlib.Order.ConditionallyCompleteLattice.Basic','Mathlib.Tactic.Tauto','Mathlib.Data.Nat.Lattice']:visit(m)
parser.stdin.close();assert parser.wait()==0
def check(m):
 root,path=src[m]
 o=(out/path).with_suffix('.olean')
 if o.exists() and (out/(m+'.ok')).exists():return
 o.parent.mkdir(parents=True,exist_ok=True)
 import shutil
 mem={k:int(v) for k,v in (x.split() for x in P('/sys/fs/cgroup/memory.stat').read_text().splitlines())}
 while int(P("/sys/fs/cgroup/memory.max").read_text())-sum(mem[k] for k in ("anon","kernel","shmem"))<2600000000:
  time.sleep(20)
  mem={k:int(v) for k,v in (x.split() for x in P("/sys/fs/cgroup/memory.stat").read_text().splitlines())}
 if shutil.disk_usage(out).free < 512*1024**2 or mem['shmem']+mem['kernel']>int(P('/sys/fs/cgroup/memory.max').read_text())-2300*1024**2: raise RuntimeError('Not enough space to compile '+m)
 args=['-DautoImplicit=false','-DmaxSynthPendingDepth=3'] if m.startswith('Mathlib.') else (['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if m.startswith('FormalConjectures') else [])
 import tempfile
 with tempfile.TemporaryDirectory(dir=out.parent) as scratch:
  local=P(scratch)/path
  local.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(root/path,local)
  with tempfile.TemporaryFile() as log:
   proc=subprocess.Popen(['lean','-j1','-Dpp.unicode.fun=true',*args,'-o',str(o),'-R',scratch,str(local)],stdout=log,stderr=subprocess.STDOUT)
   while proc.poll() is None:
    try:proc.wait(timeout=1)
    except subprocess.TimeoutExpired:
     mem={k:int(v) for k,v in map(str.split,P('/sys/fs/cgroup/memory.stat').read_text().splitlines())}
     if sum(mem[k] for k in ('shmem','kernel','anon'))>int(P('/sys/fs/cgroup/memory.max').read_text())-650000000:
      proc.terminate();proc.wait()
      print('memory deferral',m,flush=True);return False
   if proc.returncode:
    log.seek(0);print(m,proc.returncode,log.read(1800).decode(),flush=True)
    return False
 (out/(m+'.ok')).touch()
 return True
order=list(graphlib.TopologicalSorter(dag).static_order())
heavy='Mathlib.Algebra.Homology.LocalCohomology'
failed=set(); skipped=set()
def good(m):
 return (out/(m+'.ok')).exists() and (out/src[m][1]).with_suffix('.olean').is_file()
done=sum(good(m) for m in order)
print(time.ctime(),done,'already checked of',len(order),flush=True)
for m in order:
 if good(m):continue
 if (m==heavy and not os.getenv('HEAVY')) or any(x in skipped for x in dag[m]):
  skipped.add(m);continue
 if not check(m):
  failed.add(m);skipped.add(m)
  if len(failed)>=30:raise RuntimeError(failed)
  continue
 done+=1
 if done%10==0 or done==len(order): print(time.ctime(),done,m,flush=True)
print('pending',len(skipped),'failed',sorted(failed),flush=True)
P('pending-upstream.txt').write_text(''.join(m+'\n' for m in order if not good(m)))
