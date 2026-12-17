import subprocess,sys,os,ast
from pathlib import Path
c=sys.argv[1];os.chdir(c)
cycles=ast.literal_eval(Path('cycles.txt').read_text())
for step in range(300):
 subprocess.run(['python','physical.py'],check=True)
 lrat='/dev/shm/'+c+'.lrat'
 r=subprocess.run(['cadical','--lrat','--no-binary','p.cnf',lrat],stdout=open('s.log','w'))
 if r.returncode==20:
  print(c,'unsat',len(cycles),os.stat(lrat).st_size,flush=True)
  subprocess.run(['xz','-3c',lrat],stdout=open('p.lrat.xz','wb'),check=True)
  break
 assert r.returncode==10
 U=[i-1 for l in open('s.log') if l.startswith('v ') for i in map(int,l.split()[1:]) if 1<=i<=128]
 n=len(cycles)
 print(c,step,len(U),sum(i>=64 for i in U),flush=True)
 while U:
  Q=[U.pop()]
  for x in Q:
   for y in [y for y in U if (x^y).bit_count()==1]:U.remove(y);Q.append(y)
  if all(sum((x^y).bit_count()==1 for x in Q)==2 for y in Q):
   cycles.append([-1-x for x in sorted(Q)])
 if len(cycles)==n:print(c,'stuck');break
 Path('cycles.txt').write_text(str(cycles))
