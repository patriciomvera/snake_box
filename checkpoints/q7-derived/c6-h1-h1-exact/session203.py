"""Bounded G7-D6-200 reductions only. Run in an isolated Actions checkout."""
import sys,os,json,subprocess,hashlib,shutil,re,gzip,base64,time
from pathlib import Path
D=Path(__file__).resolve().parent
W=Path(os.environ['RUNNER_TEMP'])/'donor'
R=W/'receipts'
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_bytes())
c={x['code']:x for x in J(D/'G7-D6-200.json')['claims']}
selected=[c[k] for k in ('','L','R')]
assert [x['sha'] for x in selected]==["052e3fc1da1d412ddcc05ace145589ad35ba9a11d1604214a7de7c075382b470","a26a4436142bdd8589ba5e0b6c22a3eb60077ced4e97a075309ca52f3dc5d7e9","5c461b06c00a3a1c4a684262a5c93211b9e7d19b66a0c06ae79d8a1482d3cdf8"]
assert c['']['cut']==c['L']['hi']==c['R']['lo']==22938
mode=sys.argv[1]
def verify_queue():
 q=J(W/'queue.json')
 assert len(q)==3 and H((W/'queue.json').read_bytes())==(W/'digest').read_text()
 for t,x in zip(q,selected):
  assert t['file']=='reductions/'+x['file']+'.lean' and t['sha256']==x['sha'] and t['arity']==x['arity']==2
  assert [p[1] for p in t['inputs']]==x['inputs'] and t['bytes']==x['bytes']
  assert x['file'] not in [r[0] for r in J(D/'FRONTIER-187.json')['additionalReceipts']]
 return q
if mode=='prepare':
 z=W.parent/'derived200'
 subprocess.run([sys.executable,'-I',D/'verify200.py',z],check=True)
 cs=J(D/'derived.json')
 root=c['']['file'][:-3]
 assert root in J(D/'FRONTIER-187.json')['root']['holes']
 for x in selected:
  t=x['file'][:-3]
  assert t not in cs
  k='g7d6200'+x['code']
  b=(z/'reductions'/(x['file']+'.lean')).read_bytes()
  assert H(b)==x['sha'] and len(b)==x['bytes']<=524288
  with (D/'derived'/(k+'.lean')).open('xb') as f:f.write(b)
  cs[t]=['derived',k,x['sha'],x['file'],2,x['inputs'],len(b)]
 (D/'derived.json').write_text(json.dumps(cs))
 (D/'lanes.json').write_text(json.dumps({'g7d6200':[[root,3]]}))
 subprocess.run([sys.executable,'-I',D/'warm.py','g7d6200','prepare'],check=True)
 verify_queue()
 print('STATIC200', (W/'digest').read_text())
 sys.exit()
sys.path.insert(0,str(D))
import warm as w
q=verify_queue()
fc=W/'FC'
def verify(i):
 t=q[i];d=R/t['key']
 subprocess.run(['sha256sum','--quiet','-c','checked.sha256'],cwd=d,check=True)
 assert J(d/'lineage.json')==t
 v=J(d/'verdict.json')
 w.verify(v)
 assert v['problem']==w.goal(t['file']) and v['file']==t['file'] and len(v['hypotheses'])==2
 peak=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',(d/'metrics.txt').read_text())[1])
 return peak
def module(t):
 return 'R_'+w.goal(t['file']).replace('.','_')
def stamp(t):
 p=fc/'.lake/build/lib/lean/OMAReductions'/(module(t)+'.olean')
 return H(p.read_bytes()),p.stat().st_mtime_ns
def warmup(i):
 if i:
  verify(0)
  w.known[c['']['file']]=c['']['sha']
  for k in ['OMAStatements','OMAReductions']:
   (W/('warmed-'+k)).rename(W/('first-'+k))
 start=time.monotonic()
 w.warm_prerequisites(q[i])
 print('WARM200',i,round(time.monotonic()-start,3),flush=True)
 if i:
  dest=R/'cache200';dest.mkdir()
  mod=module(q[0]);saved={}
  for folder in ('lib/lean','ir'):
   for p in (fc/'.lake/build'/folder/'OMAReductions').glob(mod+'.*'):
    if not p.is_file():continue
    key=str(p.relative_to(fc/'.lake/build'))
    out=dest/key;out.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(p,out);saved[key]=H(out.read_bytes())
  h,ns=stamp(q[0])
  assert saved['lib/lean/OMAReductions/'+mod+'.olean']==h
  m=dict(lineage=q[0],module=mod,sha256=h,mtime=ns,lean=os.environ['ELAN_TOOLCHAIN'],formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',files=saved)
  (dest/'manifest.json').write_text(json.dumps(m,sort_keys=True))
  print('CACHE200',h,H((dest/'manifest.json').read_bytes()),flush=True)
if mode=='warm':
 warmup(0)
elif mode=='compile':
 warmup(1)
else:
 i=int(mode)
 assert i in (0,1,2)
 for j in range(i):
  peak=verify(j)
  assert peak<11776*1024,('memory review',j,peak)
 if i:
  m=J(R/'cache200/manifest.json')
  assert stamp(q[0])==(m['sha256'],m['mtime'])
 t=q[i];out=R/t['key']
 assert not out.exists()
 print('START200',i,t['sha256'],time.time(),flush=True)
 start=time.monotonic()
 cmd=['sudo','-n','--preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT','systemd-run','--quiet','--scope','-p','MemoryMax=12G','-p','MemorySwapMax=0','-p','OOMPolicy=kill','--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--','env','HOME='+os.environ['HOME'],'PATH='+os.environ['PATH'],'RUNNER_TEMP='+os.environ['RUNNER_TEMP'],'python3','-I',str(D/'warm.py'),'g7d6200',str(i)]
 rc=subprocess.run(cmd).returncode
 print('END200',i,rc,round(time.monotonic()-start,3),flush=True)
 if rc:
  for n in ('check.log','metrics.txt','verdict.json'):
   if (out/n).exists():print(n,(out/n).read_text()[-1200:])
  sys.exit(rc)
 peak=verify(i)
 files={x.name:x.read_text() for x in out.iterdir() if x.name in ['lineage.json','verdict.json','checked.sha256','lint.json','metrics.txt','check.log','lint.log']}
 data=gzip.compress(json.dumps(files).encode(),mtime=0)
 print('RAW200',i,H(data),peak,flush=True)
 encoded=base64.b64encode(data).decode()
 for k in range(0,len(encoded),1400):print('PART200',i,k,encoded[k:k+1400],flush=True)
 if i:
  assert stamp(q[0])==(m['sha256'],m['mtime'])
  print('UNCHANGED200',i,m['sha256'],flush=True)
 shutil.rmtree(W/'oma')
 subprocess.run(['git','restore','--source=HEAD','--','lakefile.toml'],cwd=fc,check=True)
 for name in ['OMAReductions','OMAStatements']:
  if (fc/name).exists():shutil.move(fc/name,W/(name+'-'+str(i)))
 assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
