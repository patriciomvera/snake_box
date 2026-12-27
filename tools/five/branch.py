import subprocess,sys,time,itertools
n=sys.argv[1]; C=open('P'+n+'/p.cnf').readlines()[1:]+[str(281+int(sys.argv[3]))+' 0\n']
C=[c for c in C if max(abs(int(x)) for x in c.split())<=int(sys.argv[2])]
for k in range(1):
 p=subprocess.run(['cadical','-c','250000','--lrat','--no-binary','-','/dev/null'],input=f'p cnf {sys.argv[2]} {len(C)}\n'+''.join(C),text=True,capture_output=True)
 print(p.returncode,[z for z in p.stdout.splitlines() if 'conflicts:' in z],flush=True)
 if p.returncode!=10:break
 S={int(x) for z in p.stdout.splitlines() if z.startswith('v ') for x in z.split()[1:] if 1<=int(x)<=128}
 A={x: [1+((x-1)^1<<j) for j in range(7) if 1+((x-1)^1<<j) in S] for x in S}
 L=[]
 for x in A:
  if x not in S:continue
  t=[x]
  for y in t:
   S.remove(y)
   for z in A[y]:
    if z not in t:t.append(z)
  L.append(len(t))
  if all(len(A[y])>=2 for y in t):C.append(' '.join(str(-v) for v in t)+' 0\n')
 print(L,flush=True)
