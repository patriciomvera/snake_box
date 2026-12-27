"""Diagnostic prefixes only. No OMA verdict is generated."""
import json,hashlib,sys,os,re,subprocess as sp,time,pathlib
P=pathlib.Path
k,lane=sys.argv[1:]
case=json.loads(P('cases.json').read_text())[f'c3_block{k}_3']
src=P(case['file']).read_bytes()
assert hashlib.sha256(src).hexdigest()==case['sha256']
s=src.decode().split('\n',1)[1]
assert s.startswith('import Mathlib')
cov=s.index('theorem coverAtStep')
bank=s.index('def originals :')
end=s.index('def donors := originals')
pre=s[:cov]
if lane.startswith('rows'):
 body=s[cov:bank]
 z=int(lane[4:])
 pattern=r'set_option maxHeartbeats 800000000 in\nset_option maxRecDepth 50000 in\ntheorem coverAt(\d+) .*\n'
 assert len(re.findall(pattern,body))==348
 body=re.sub(pattern,lambda m:m[0] if int(m[1])%4==z else '',body)
else:
 assert lane=='bank'
 body=s[bank:end]
# Emit an explicit boundary after kernel audit of each opaque proof.
def mark(name):
 return f'\n#print axioms {name}\nrun_cmd do IO.FS.withFile "pulse" .append fun out => out.putStrLn "{name}"\n'
body=re.sub(r'^theorem ((?:b\d+_\d+|coverAt\d+|donorAt\d+)) .*$',lambda m:m[0]+mark(m[1]),body,flags=re.M)
work=P(os.environ['WORK'])/'FC'
os.chdir(work)
P('pulse').write_text('')
P('Profile.lean').write_text(pre+mark('selected')+body+'\nend Dispatch3\nend\n')
cg=P('/sys/fs/cgroup')/next(x.split(':')[2].lstrip('/') for x in P('/proc/self/cgroup').read_text().splitlines() if x.startswith('0:'))
assert int((cg/'memory.max').read_text())==12*1024**3 and int((cg/'memory.swap.max').read_text())==0
print('PROFILE',k,lane,case['sha256'],flush=True)
t=time.monotonic()
with open('../lean-profile.log','w') as f:
 p=sp.Popen(['lake','env','lean','-Dprofiler=true','-Dprofiler.threshold=100','Profile.lean'],stdout=f,stderr=sp.STDOUT)
 n=0;last=0;mx=0
 while True:
  ret=p.poll()
  lines=P('pulse').read_text().splitlines()
  sec=int(10*(time.monotonic()-t))
  mem=int((cg/'memory.current').read_text())//1048576
  mx=max(mx,mem)
  if len(lines)>n or sec-last>=100 or ret!=None:
   anon=int(re.search(r'^anon (\d+)',(cg/'memory.stat').read_text(),re.M)[1])//1048576
   print('SAMPLE',sec,mem,mx,anon,int((cg/'memory.peak').read_text())//1048576,','.join(lines[n:]) or '-',flush=True)
   n=len(lines);last=sec;mx=0
  if ret!=None:break
  time.sleep(.2)
log=P('../lean-profile.log').read_text()
print('ENDPROFILE',ret,n,'sorryAx' in log,flush=True)
for x in [x for x in log.splitlines() if 'error:' in x][:5]:print(x[:200])
assert ret==0 and 'sorryAx' not in log
