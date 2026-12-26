import os,sys,hashlib,subprocess as sp,shutil,tempfile
from pathlib import Path as P
def sha(f):
 with open(f,'rb') as b:return hashlib.file_digest(b,'sha256').hexdigest()
def manifest(f):return {k:h for h,k in (line.split() for line in f.read_text().splitlines())}
def headroom():
 d={k:int(v) for k,v in (l.split() for l in P('/sys/fs/cgroup/memory.stat').read_text().splitlines())}
 return int(P('/sys/fs/cgroup/memory.max').read_text())-sum(d[k] for k in ['anon','shmem','kernel'])
fds=[]
def hold(w,f,h):
 assert headroom()>1300000000
 assert sha(f)==h
 fd=os.memfd_create(f.name,0);fds.append(fd)
 with f.open('rb') as s,os.fdopen(os.dup(fd),'wb') as b:shutil.copyfileobj(s,b)
 os.lseek(fd,0,0)
 t=P('/proc/self/fd')/str(fd);assert sha(t)==h
 l=w/(f.name+'.link');l.symlink_to(t);l.replace(f)
def audit(w,source,paths):
 assert headroom()>950000000
 print(len(fds),headroom(),flush=True)
 sp.run(['lean','-j1','-s65536',str(source)],env=dict(os.environ,LEAN_PATH=':'.join(map(str,[w]+paths))),pass_fds=fds,check=True)
def run(family,bank,output):
 root=P(bank).resolve()
 checks=__import__('json').loads(P('private-hashes.json').read_text())[family]
 with tempfile.TemporaryDirectory(dir='/dev/shm') as tmp:
  w=P(tmp)
  for rel,pin in checks.items():
   f=root/rel
   assert sha(f)==pin[0],f
   sp.run(['leantar','-x',f],cwd=w,check=True)
   u=w/(f.stem+'.olean')
   hold(w,u,pin[1])
  audit(w,output,[os.environ['LEAN_PATH']])
if __name__=='__main__':
 run(sys.argv[1],sys.argv[2],P(sys.argv[3]).resolve())
