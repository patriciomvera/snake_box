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

todo=['LL','LR','RL','RR']
selected+=[c[k] for k in todo]
F=J(D/'FRONTIER-207.json')
assert F['d6Open200']==[[x['code'],x['lo'],x['hi'],x['sha']] for x in selected[3:]]
old=J(D/'G7-D6-203-RECEIPTS.json')['raw']+J(D/'G7-D6-206-RECEIPTS.json')['raw']
assert [p['code'] for p in old]==['','L','R']
proven=[]
for item in old:
 blob=base64.b64decode(item['gzip'],validate=True)
 assert H(blob)==item['sha256']
 files=json.loads(gzip.decompress(blob))
 t=json.loads(files['lineage.json'])
 assert any(r[0]==c[item['code']]['file'] and r[1]==t['sha256'] and r[2]==H(files['verdict.json'].encode()) and r[-1]==item['sha256'] for r in F['additionalReceipts'])
 proven.append(t)
 if mode=='prepare':
  d=R/t['key']
  d.mkdir(parents=True)
  for f,b in files.items():
   assert Path(f).name==f
   (d/f).write_text(b)
parent=proven[0]
def verify_queue():
 q=J(W/'queue.json')
 assert len(q)==4 and H((W/'queue.json').read_bytes())==(W/'digest').read_text()
 q=proven+q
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
 (D/'lanes.json').write_text(json.dumps({'g7d6200':[[c[k]['file'][:-3],1] for k in todo]}))

 (D/'accepted'/'restored207.json').write_text(json.dumps({'raw':[[t['key'],v['sha256'],v['gzip']] for t,v in zip(proven,old)]}))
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
def build(i0):
    verify(i0)
    z=q[i0]
    t=dict(inputs=z["inputs"]+[[z["file"],z["sha256"]]])
    w.known[w.goal(z["file"])]=z["sha256"]
    work,receipts,known,put,goal=w.work,w.receipts,w.known,w.put,w.goal
    # Only merged, already accepted imports. No submitted proof or pending reduction.
    fc=work/'FC'
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=fc).strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
    config=fc/'lakefile.toml'
    baseline_cfg=config.read_bytes()
    assert H(baseline_cfg)=='738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c'
    base=work/'base'
    for src in (base/'reductions').glob('*.lean'):
        put(fc,'OMAReductions/R_'+src.stem.replace('.','_')+'.lean',src.read_bytes())
    modules=[]
    for path,pin in t['inputs']:
        p=goal(path)
        data=(work/'archive'/path).read_bytes()
        assert known[p]==pin==H(data)
        name='R_'+p.replace('.','_')
        put(fc,'OMAReductions/'+name+'.lean',data)
        modules.append('OMAReductions.'+name)
    assert len(modules) in (14,15) and modules[-1]=='OMAReductions.'+module(z)
    (fc/'OMAStatements').mkdir()
    lint=json.loads(subprocess.check_output(['python3','-I','tools/lint.py','--merged',str(fc),modules[-1]],cwd=base,env=dict(os.environ,OMA_LINT_BASE_FILES=str(base/'BASE-PATHS.txt'),OMA_LINT_MERGED='1')))
    assert lint['ok'] and len(lint['checked'])==len(modules)+4
    with config.open('a') as f:
        for lib in ['OMAReductions','OMAStatements']:
            f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
    # The artifact records source lineage and object hashes. Derive the config from the pinned base and original recipe.
    assert config.read_bytes()==baseline_cfg+"\n[[lean_lib]]\nname = \"OMAReductions\"\nglobs = [\"OMAReductions.+\"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n\n[[lean_lib]]\nname = \"OMAStatements\"\nglobs = [\"OMAStatements.+\"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n".encode()
    assert H(config.read_bytes())=='94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c'
    print('CONFIG200',H(config.read_bytes()),flush=True)
    for i in (range(8,14) if i0==1 else [len(modules)-1]):
        log=receipts/f'build-{i0}-{i}.log'
        start=time.monotonic()
        with log.open('w') as out:
            cmd=['timeout','1200','lake','build']+(['--no-build'] if i==12 else [])+[modules[i]]
            run=subprocess.run(cmd,cwd=fc,stdout=out,stderr=subprocess.STDOUT)
        print('IMPORT_PROFILE',i0,i,t['inputs'][i][1],run.returncode,round(time.monotonic()-start,2),flush=True)
        if run.returncode:
            print(log.read_text()[-900:]);raise SystemExit(run.returncode)
    config.write_bytes(baseline_cfg)
    for lib in ['OMAReductions','OMAStatements']:
        shutil.move(fc/lib,work/(f'warmed-{i0}-'+lib))
    assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
    save(z,t['inputs'])
def save(z,chain):
 dest=R/'cache208'
 files={}
 for path,pin in chain:
  mod='R_'+w.goal(path).replace('.','_')
  for loc in ['lib/lean','ir']:
   folder=fc/'.lake/build'/loc/'OMAReductions'
   for p in folder.glob(mod+'.*'):
    if not p.is_file():continue
    key=str(p.relative_to(fc/'.lake/build'))
    other=dest/key
    other.parent.mkdir(exist_ok=True,parents=True)
    if not other.exists():shutil.copyfile(p,other)
    assert H(p.read_bytes())==H(other.read_bytes())
    files[key]=H(other.read_bytes())
  assert 'lib/lean/OMAReductions/'+mod+'.olean' in files
 h,ns=stamp(z)
 m=dict(lineage=z,inputs=chain,files=files,olean=h,mtime=ns,lean=os.environ['ELAN_TOOLCHAIN'],formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53')
 m['baseConfig']=H((fc/'lakefile.toml').read_bytes())
 m['buildConfig']='94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c'
 path=dest/(z['key']+'.json')
 path.write_text(json.dumps(m,sort_keys=True))
 print('MODULE208',z['sha256'],h,H(path.read_bytes()),len(files),flush=True)
def restored():
 cache=W.parent/'cache200'
 p=cache/'manifest.json'
 assert H(p.read_bytes())=='af87944eb79aa8c29c7249732a755020bf5689f2149a7f527e0f1e983540618a'
 m=J(p)
 assert m['lineage']==parent and m['module']==module(parent)
 assert m['lean']==os.environ['ELAN_TOOLCHAIN'] and m['formal']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
 assert m['sha256']=='db4c9d106751827d558f96a98e2c622b4f0e949c68a05c6e341983bbc16eb547'
 return m
if mode=='validate':
 m=restored()
 for j in range(3):verify(j)
 assert q[1]['inputs']==q[2]['inputs']==parent['inputs']+[[parent['file'],parent['sha256']]]
 for key,pin in m['files'].items():assert H((W.parent/'cache200'/key).read_bytes())==pin
 print('CACHE_VERIFIED',m['sha256'])
elif mode=='warm':
 m=restored()
 for j in range(3):verify(j)
 assert w.known[c['']['file']]==parent['sha256']
 assert q[1]['inputs']==q[2]['inputs']==parent['inputs']+[[parent['file'],parent['sha256']]]
 for key,pin in m['files'].items():
  p=Path(key)
  assert str(p.parent) in ('lib/lean/OMAReductions','ir/OMAReductions') and p.name.startswith(m['module']+'.')
  b=(W.parent/'cache200'/key).read_bytes()
  assert H(b)==pin
  w.put(fc/'.lake/build',key,b)
 start=time.monotonic()
 build(1)
 build(2)
 h,ns=stamp(parent)
 assert h==m['sha256']
 (R/'restored.json').write_text(json.dumps([h,ns]))
 print('RESTORED',h,ns,round(time.monotonic()-start,3),flush=True)
elif mode=='archive':
 for i in range(3,7):
  if (R/q[i]['key']/'checked.sha256').exists():build(i)
 assert stamp(parent)==tuple(J(R/'restored.json'))
else:
 i=int(mode)
 assert i in (3,4,5,6)
 branch=q[1 if i<=4 else 2]
 meta=J(R/'cache208'/(branch['key']+'.json'))
 assert stamp(branch)==(meta['olean'],meta['mtime'])
 assert q[i]['inputs']==meta['inputs']
 for j in range(i):
  peak=verify(j)
  if j:assert peak<11776*1024,('memory review',j,peak)
 m=restored()
 m['mtime']=J(R/'restored.json')[1]
 assert stamp(parent)==(m['sha256'],m['mtime'])
 t=q[i];out=R/t['key']
 assert not out.exists()
 print('START200',i,t['sha256'],time.time(),flush=True)
 start=time.monotonic()
 cmd=['sudo','-n','--preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT','systemd-run','--quiet','--scope','-p','MemoryMax=12G','-p','MemorySwapMax=0','-p','OOMPolicy=kill','--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--','env','HOME='+os.environ['HOME'],'PATH='+os.environ['PATH'],'RUNNER_TEMP='+os.environ['RUNNER_TEMP'],'python3','-I',str(D/'warm.py'),'g7d6200',str(i-3)]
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
  assert stamp(branch)==(meta['olean'],meta['mtime'])
  print('UNCHANGED200',i,m['sha256'],flush=True)
 shutil.rmtree(W/'oma')
 subprocess.run(['git','restore','--source=HEAD','--','lakefile.toml'],cwd=fc,check=True)
 for name in ['OMAReductions','OMAStatements']:
  if (fc/name).exists():shutil.move(fc/name,W/(name+'-'+str(i)))
 assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
