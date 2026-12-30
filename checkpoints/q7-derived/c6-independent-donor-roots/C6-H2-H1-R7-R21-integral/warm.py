"""Materialize one disjoint archived set, preflight ancestry, and check sequentially."""
from pathlib import Path
import json,os,sys,hashlib,subprocess,concurrent.futures,io,zipfile,base64,gzip,re,shutil,time
D=Path(__file__).resolve().parent
support=D.parent/'R7-p056-whole-H3-v6c-provider-stage'
work=Path(os.environ['RUNNER_TEMP'])/'donor'
work.mkdir(exist_ok=True)
receipts=work/'receipts'
receipts.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_bytes())
def raw(ref,path,sha=None):
    b=subprocess.check_output(['curl','-q','--proto','=https','--retry','4','--retry-all-errors','--max-time','100','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path])
    if sha:assert H(b)==sha,(path,H(b),sha)
    return b
def put(root,path,b):
    p=root/path
    assert p.resolve().is_relative_to(root.resolve()) and not p.exists()
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_bytes(b)
def readpart(x):
    b=raw(plan['ref'],plan['src']+'/'+x['path'],x['textSHA256'])
    t=base64.b64decode(b,validate=True)
    assert H(t)==x['decodedSHA256']
    return t
def verify(v):
    assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
    match=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
    assert match and not set(re.split(r',\s*',match[1].strip()))-{'','propext','Classical.choice','Quot.sound'}
def clean(p):
    return 'reductions/'+p[8:] if p.startswith('parents/') else p
def goal(p):
    return p.split('/')[-1][:-5]
def prepare():
    import importlib.util
    spec=importlib.util.spec_from_file_location('provider',support/'provider.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.gate()
    base=work/'base'
    sm=mod.unpack((support/'SUPPORT-PARTS-MANIFEST.json').read_bytes(),lambda p:(support/p).read_bytes(),base)
    keep=J(support/'PHYSICAL-PLAN-IMPORTS.json')['importClosurePhysicalRootFirst'][-4:]
    for x in sm['members']:
        if x['path'].startswith('reductions/') and x['path'] not in [a['path'] for a in keep]:
            (base/x['path']).unlink()
    assert H((base/'tools/check.sh').read_bytes())=='abdf1a2f5d7f981c146e1ac3b7576aaccc53c746022b068c4ee096ae6cb8e7b1'
    assert H((base/'tools/lint.py').read_bytes())=='a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65'
    assert (base/'BASE-PATHS.txt').read_bytes()==b''
    pins=J(support/'ANCESTOR-GATE.json')['rows']
    seen={x['sourceSHA256'] for x in pins}
    v=json.loads(raw('85c0c4837692469f4f9660f5e90486b28ec1e93b','checkpoints/q7-derived/c6-whole-balanced-half-actual/R21/verdict.json','d1318d11fe4874c8c1ddb97de536fa2515469196dcfb2a0f028a5fa146900fe2'))
    verify(v)
    assert v['file'].endswith('.H1.R1.H3.R3.lean') and len(v['hypotheses'])==3
    seen.add('e1e520f465fcd65e195322c84a0add735c6d607a246b1ff071e8644ca189309a')
    for key,rec in J(D/'R21-PRIOR.json').items():
        a=rec['files']
        assert H(a['ACTUAL-RESULT.json'].encode())==rec['pin']['actual_sha256']
        q=json.loads(a['ACTUAL-RESULT.json'])
        for name in ['verdict.json','tests/lineage.json']:assert H(a[name].encode())==q['raw_file_shas'][name]
        verify(json.loads(a['verdict.json']))
        assert q['source_sha256']==json.loads(a['tests/lineage.json'])['sha256'] and set(q['ordered_ancestor_shas'])<=seen
        seen.add(q['source_sha256'])
    prior={row[2]:row[3] for row in J(D/'VERDICT-INDEX.json')['records']}
    seen.update(prior.values())
    groups=J(D/'WARM-SETS.json')
    flat=[y for group in groups.values() for y in group['items']]
    assert len({goal(y[1]) for y in flat})==len({y[2] for y in flat})==len(flat)
    assert not set(prior).intersection(goal(y[1]) for y in flat)
    assert not seen.intersection(y[2] for y in flat)
    src=work/'archive'
    if 'overlay' in plan:
        mf=json.loads(raw(plan['ref'],plan['src']+'/PARTS-MANIFEST.json'))
        with concurrent.futures.ThreadPoolExecutor(4) as pool:b=b''.join(pool.map(readpart,mf['parts']))
        assert H(b)==mf['zipSHA256']
        z=zipfile.ZipFile(io.BytesIO(b))
        assert z.testzip() is None and sorted(z.namelist())==sorted(x['path'] for x in mf['members'])
        for x in mf['members']:
            b=z.read(x['path'])
            assert H(b)==x['sha256']
            if x['path'].endswith('.lean'):put(src,x['path'],b)
    b=raw(plan['ref'],plan['manifest'])
    assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==plan['blob']
    data=json.loads(b)
    cases={c['file']:c for c in data.get('cases',data).values()}
    if 'overlay' in plan:
        overlay='checkpoints/q7-derived/c6-independent-donor-roots/R7-R21-shared-ext-parentheses-v2/'
        ref='fc116fd6f999f3344078bc9a617ebcf7b6eae6af'
        manifest=raw(ref,overlay+plan['overlay']+'/PATCH-MANIFEST.json')
        patches={c['file']:(key,c) for key,c in json.loads(manifest)['cases'].items()}
        put(work,'patch.json',manifest)
        put(work,'overlay.py',raw(ref,overlay+'emit-exact-overlay.py','c04861e84eb40894afe6ecae5de6b2064b233581b83f0bcdbc453e074431ec79'))
        keys=[patches[f][0] for _,f,_,_ in plan['items'] if f in patches]
        assert len(keys)==4
        subprocess.run(['python3','-I',work/'overlay.py',work/'patch.json',src,work/'corrected',*keys],check=True)
    else:
        patches={}
        want={}
        for _,f,sha,arity in plan['items']:
            c=cases[f]
            want[f]=sha
            for file,pin in zip(c['inputs'],c['ordered_proposed_ancestor_sha256'],strict=True):want[file]=pin
        def pull(pair):
            path,pin=pair
            put(src,path,raw(plan['ref'],plan['src']+'/'+path,pin))
        with concurrent.futures.ThreadPoolExecutor(5)as e:list(e.map(pull,want.items()))
    queue=[]
    for key,f,sha,arity in plan['items']:
        c=cases[f]
        assert c['subgoals']==arity and H((src/f).read_bytes())==c['sha256']
        assert c['target']==plan['root'] or c['target'].startswith(plan['root']+'.')
        inputs=[(x['path'],x['sha256']) for x in c['orderedInputs']] if 'orderedInputs' in c else list(zip(c['inputs'],c['ordered_proposed_ancestor_sha256'],strict=True))
        if f in patches:
            patch=patches[f][1]
            assert not arity and patch['newSHA256']==sha and patch['ordered_source_ancestor_SHA256']==[s for _,s in inputs]
            shutil.copyfile(work/'corrected'/f,src/f)
        assert H((src/f).read_bytes())==sha and sha not in seen
        last=''
        for path,pin in inputs:
            t=goal(path)
            assert pin in seen and prior.get(t,pin)==pin and goal(f).startswith(t+'.H') and t.startswith(last),(key,path,pin)
            last=t
            if not (src/path).exists():
                put(src,path,raw('0d57506bff70f2bd4abbc6201e2ffb344ef91fd3','checkpoints/q7-derived/c6-independent-donor-roots/R7-dependent-eight-ready/'+path,pin))
            assert H((src/path).read_bytes())==pin
        queue.append(dict(key=key,file=f,sha256=sha,arity=arity,inputs=inputs))
        seen.add(sha)
        prior[goal(f)]=sha
    put(work,'queue.json',json.dumps(queue).encode())
    print('READY',group,len(queue),flush=True)
def one(t):
    out=receipts/t['key']
    out.mkdir()
    root=work/'oma'
    shutil.copytree(work/'base',root)
    f=t['file']
    for path,pin in t['inputs']+[[f,t['sha256']]]:
        b=(work/'archive'/path).read_bytes()
        assert H(b)==pin
        put(root,clean(path),b)
    os.environ.update(OMA_LINT_BASE_FILES=str(root/'BASE-PATHS.txt'),OMA_LINT_MERGED='1',OMA_FC=str(work/'FC'))
    (out/'lineage.json').write_text(json.dumps(t))
    with (out/'lint.log').open('wb') as log:
        subprocess.run(['bash','tools/check.sh',f,out/'lint.json','--batch-lint-only'],cwd=root,stdout=log,stderr=subprocess.STDOUT,check=True)
    lint=J(out/'lint.json')
    assert lint['ok'] and lint['file']==f and lint['problem']==goal(f) and len(lint.get('hypotheses') or [])==t['arity']
    with (out/'check.log').open('wb') as log:
        subprocess.run(['/usr/bin/time','-v','-o',out/'metrics.txt','bash','tools/check.sh',f,out/'verdict.json'],cwd=root,stdout=log,stderr=subprocess.STDOUT,check=True)
    v=J(out/'verdict.json')
    verify(v)
    assert all(v.get(k)==lint.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
    assert H((root/f).read_bytes())==t['sha256']
    (out/'checked.sha256').write_text(''.join(H(x.read_bytes())+'  '+x.name+'\n' for x in sorted(out.iterdir())))
def run():
    q=J(work/'queue.json')
    for i,t in enumerate(q):
        out=receipts/t['key']
        for prev in q[:i]:
            d=receipts/prev['key']
            verify(J(d/'verdict.json'))
            subprocess.run(['sha256sum','--quiet','-c','checked.sha256'],cwd=d,check=True)
        print('START',i,t['key'],time.time(),flush=True)
        cmd=['sudo','-n','--preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT','systemd-run','--quiet','--scope','-p','MemoryMax=12G','-p','MemorySwapMax=0','-p','OOMPolicy=kill','--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--','env','HOME='+os.environ['HOME'],'PATH='+os.environ['PATH'],'RUNNER_TEMP='+os.environ['RUNNER_TEMP'],'python3','-I',__file__,group,str(i)]
        rc=subprocess.run(cmd).returncode
        if rc:
            for name in ['lint.log','check.log','verdict.json','metrics.txt']:
                if (out/name).exists():print(name,(out/name).read_text()[-1500:])
            raise SystemExit(rc)
        files={x.name:x.read_text() for x in out.iterdir() if x.name in ['lineage.json','verdict.json','checked.sha256','lint.json','metrics.txt']}
        b=gzip.compress(json.dumps(files).encode(),mtime=0)
        print('EXACT_RAW',t['key'],H(b),base64.b64encode(b).decode(),flush=True)
        shutil.rmtree(work/'oma')
        fc=work/'FC'
        subprocess.run(['git','restore','--source=HEAD','--','lakefile.toml'],cwd=fc,check=True)
        for name in ['OMAReductions','OMAStatements']:
            if (fc/name).exists():shutil.move(fc/name,work/(name+'-'+str(i)))
        assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
    print('COMPLETE_SET',group,len(q))
group,mode=sys.argv[1:]
plan=J(D/'WARM-SETS.json')[group]
if mode=='prepare':prepare()
elif mode=='run':run()
else:one(J(work/'queue.json')[int(mode)])
