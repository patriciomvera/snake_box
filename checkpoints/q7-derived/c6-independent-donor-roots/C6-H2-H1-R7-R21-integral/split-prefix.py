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
    import runpy
    chain=runpy.run_path(str(D/'verify-warm.py'))
    accepted=chain['known']
    for row in pins[4:6]:
        pin=next(u for u in row['rawPins'] if u['kind']=='verdict')
        verdict=json.loads(raw(pin['ref'],pin['path'],row['verdictSHA']))
        verify(verdict)
        accepted[verdict['problem']]=row['sourceSHA256']
    missing=[t for row in chain['ranges'] for t in row['missing']]
    assert group not in ['R7p32','R7p40','R7p64','R21p40','R7p248','R21p248']
    donor,number=group.split('p')
    cohort=next(r for r in J(D/'FRONTIER.json')['cohorts'] if r['d']==donor and r['lo']==int(number))
    targets=[x for x in missing if x.startswith(cohort['root']+'.')]
    assert len(targets) in [2,4]
    target=targets[0]
    assert target in missing and target not in accepted
    f='proofs/'+target+'.lean'
    data=raw(cohort['ref'],cohort['path'])
    assert hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()==cohort['blob']
    pathBase=cohort['path'].rsplit('/',1)[0]+'/'
    cases=json.loads(data)
    packed={}
    if donor=='R21':
        cases={x['target']:dict(x,orderedInputs=[dict(path=p,sha256=h) for p,h in zip(x['inputs'],x['ordered_proposed_ancestor_sha256'],strict=True)]) for x in cases.values()}
    else:cases=cases['cases']
    if 'public-source-parts/' in pathBase or '-math-transport/' in pathBase:
        global plan
        plan=dict(ref=cohort['ref'],src=pathBase[:-1])
        mf=json.loads(raw(plan['ref'],pathBase+'PARTS-MANIFEST.json'))
        with concurrent.futures.ThreadPoolExecutor(4) as pool:b=b''.join(pool.map(readpart,mf['parts']))
        assert H(b)==mf['zipSHA256']
        z=zipfile.ZipFile(io.BytesIO(b))
        assert z.testzip() is None and sorted(z.namelist())==sorted(x['path'] for x in mf['members'])
        for x in mf['members']:
            b=z.read(x['path'])
            assert H(b)==x['sha256']
            packed[x['path']]=b
        assert packed[cohort['path'].split('/')[-1]]==data
    def loadbytes(path,pin):
        if not packed and (donor=='R21' or path in [x['file'] for x in cases.values()]):return raw(cohort['ref'],pathBase+path,pin)
        if not packed:return raw('ef4085ce2d1e7fe897b8631604d549e97825601c','checkpoints/q7-derived/c6-independent-donor-roots/R7-immediate-three-ready/'+path,pin)
        if path not in packed:return raw('0d57506bff70f2bd4abbc6201e2ffb344ef91fd3','checkpoints/q7-derived/c6-independent-donor-roots/R7-dependent-eight-ready/'+path,pin)
        assert H(packed[path])==pin
        return packed[path]
    c=cases[target]
    assert c['file']==f and c['subgoals']==0
    inputs=[(x['path'],x['sha256']) for x in c['orderedInputs']]
    src=work/'archive'
    def pull(pair):
        path,pin=pair
        b=loadbytes(path,pin)
        put(src,path,b)
    with concurrent.futures.ThreadPoolExecutor(5) as e:list(e.map(pull,inputs))
    last=''
    for path,pin in inputs:
        t=goal(path)
        assert accepted[t]==pin and t.startswith(last) and t!=last and target.startswith(t+'.H')
        last=t
    allq=[]
    for target in targets:
        slot=target.split('.')[-1]
        assert slot in ['H1','H2','H3','H4'] and target not in accepted
        key=group+'_'+slot
        c=cases[target]
        assert c['file']=='proofs/'+target+'.lean' and not c['subgoals'] and inputs==[(x['path'],x['sha256']) for x in c['orderedInputs']]
        assert len(inputs)>=9 and target==last+'.'+slot
        parent=(src/inputs[-1][0]).read_text()
        clause=next(l for l in parent.splitlines() if l.startswith(f'def {slot} : Prop'))
        lo,hi=map(int,re.search(r'∀ i : Nat, (\d+) ≤ i → i < (\d+)',clause).groups())
        oldCap,catCap=map(int,re.findall(r'∀ i<(\d+)',clause))
        oldCap-=1
        bankNames=re.findall(r'Classical.choose ([\w.]+\.c6MidBank)',clause)
        assert len(bankNames)==2
        old,tar=bankNames
        cat=re.search(r'Classical.choose ([\w.]+\.c6SharedCatalogue)',clause)[1]
        ref=cat.rsplit('.',1)[0]+'.c6FinalRef'
        bank=(src/inputs[-2][0]).read_text()
        assert 'namespace '+cat.rsplit('.',1)[0]+'\n' in bank
        code=bank.split('theorem c6FinalRef :')[1].splitlines()
        width,mask=map(int,re.search(r'>>> \((\d+)\*\(i%64\)\)\) &&& (\d+)',code[2]).groups())
        pages=[int(x,16) for x in re.findall(r'0x[a-f0-9]+',code[1])]
        end=int(re.search(r'∀ i : Nat, \d+ ≤ i → i < (\d+)',next(l for l in parent.splitlines() if l.startswith('def H4 : Prop')))[1])
        assert mask==(1<<width)-1 and len(pages)==(end+63)//64
        refs=[(pages[i//64]>>(width*(i%64)))&mask for i in range(end)]
        for p,w in enumerate(pages):assert sum(x<<(width*k) for k,x in enumerate(refs[p*64:p*64+64]))==w
        assert len(set(refs[lo:hi]))==hi-lo
        # The inherited domain is the disjoint sum of the strict bank and one literal.
        # Keep the original bound for every real bank reference. Require byte-exact
        # reconstruction of every special literal from the pinned destination.
        baseBound,pivot=re.search(r'if i<(\d+) then .*? else (0x[0-9a-f]+)',clause).groups()
        assert int(baseBound)==oldCap
        assert all(x//2<(catCap if x%2 else oldCap) for x in refs[lo:hi] if x!=2*oldCap)
        specials=[j for j in range(lo,hi) if refs[j]==2*oldCap]
        if group=='R7p232':
            assert (oldCap,catCap)==(16534,10855)
            assert specials==([1491] if slot=='H1' else [])
            assert inputs[-3][1]=='a81084155cbdda2ff5f0f8ca0d9f83455cd0dc4ac6411ef9e2837fbb2355c54c'
            assert pivot=='0x2000200002001000020000000000000000000001002210000000000000020'
        if specials:
            nsTarget='namespace '+tar.rsplit('.',1)[0]+'\n'
            dest,=[(src/path).read_text() for path,pin in inputs if nsTarget in (src/path).read_text()]
            body=dest.split('theorem c6MidBank :')[1].splitlines()
            assert body[2].strip()=='let page := (j-2)/64' and body[3].strip()=='let k := (j-2)%64'
            pairs=re.findall(r'\((0x[0-9a-f]+),(\d+)\)',body[4])
            for j in specials:
                assert j>=2 and refs[j]%2==0 and refs[j]//2==oldCap
                page,k=divmod(j-2,64)
                bits,size=pairs[page]
                rawpage=int(bits,16).to_bytes(int(size),'little')
                words=[];v=0;power=1
                for x in rawpage:
                    v+=power*(x%128)
                    if x<128:words.append(v);v=0;power=1
                    else:power*=128
                assert power==1
                prev=[];decoded=[];ptr=0
                while ptr<len(words):
                    take,count=words[ptr:ptr+2];ptr+=2
                    cur=prev[:take]
                    for _ in range(count):
                        cur.append((cur[-1] if cur else 0)+words[ptr]);ptr+=1
                    maskVal=0
                    for bit in cur:maskVal|=1<<bit
                    decoded.append(maskVal);prev=cur
                assert len(decoded)<=64 and decoded[k]==int(pivot,16)
                print('PINNED_PIVOT',group,slot,j,refs[j],page,k,pivot,H(rawpage),flush=True)
        assert not set(refs[lo:hi]).intersection(refs[:lo])
        def getsource(v):return loadbytes(v['file'],v['sha256'])
        fix=re.compile(rb'(\(Classical\.choose [\w.]+\.c6MidBank\) )(\d+\+j\.val)(?= =)')
        inverse=re.compile(rb'(\(Classical\.choose [\w.]+\.c6MidBank\) )\((\d+\+j\.val)\)(?= =)')
        def v3(v):
            b=getsource(v)
            patched=fix.sub(rb'\1(\2)',b)
            assert inverse.sub(rb'\1\2',patched)==b
            assert v['orderedInputs']==c['orderedInputs']
            return patched
        sibling=[]
        for i in range(1,5):
            t=target[:-1]+str(i)
            if t in targets:continue
            digest=H(v3(cases[t]))
            assert digest==accepted[t]
            sibling.append(digest)
        oldsrc=v3(c)
        source=oldsrc.decode()
        for j in specials:
            pg=next(l for l in source.splitlines() if l.startswith(f'theorem finalPg{j//64} :'))
            assert f'/2 < {oldCap+1})' in pg and f'/2)<{oldCap} then' in pg and f'else {pivot})' in pg
        assert 'theorem OMA.solution : '+last.replace('SnakeInBox.','OMA.R_SnakeInBox_').replace('.','_').replace('OMA_R_','OMA.R_')+f'.{slot} := by' in source
        opts='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
        pieces=source.split(opts)
        head=pieces[0]
        pages=pieces[1:-2]
        eq,main=pieces[-2:]
        signature,router=eq.split(' := by\n',1)
        router=router.removesuffix('end C6Final\n')
        split,*branches=router.split('\n  · ')
        mid=int(split.split('i < ')[1])
        assert len(branches)==2 and lo<mid<hi and lo%64==mid%64==0
        if group=='R7p32':assert (lo,mid,hi,len(pages))==(12288,14336,16412,65)
        assert head.endswith('namespace C6Final\n')
        ns='OMA.R_'+(target+'.R1').replace('.','_')
        t0=main.splitlines()[0].split(' : ')[1].split(' := by')[0]
        rr='reductions/'+target+'.R1.lean'
        red=head.removesuffix('namespace C6Final\n')+'namespace '+ns+'\n'
        intervals=[(lo,mid),(mid,hi)]
        for n,(a,b) in enumerate(intervals,1):
            h=clause.replace(f'def {slot} : Prop',f'def H{n} : Prop').replace(f'{lo} ≤ i → i < {hi}',f'{a} ≤ i → i < {b}')
            assert h.replace(f'def H{n} : Prop',f'def {slot} : Prop').replace(f'{a} ≤ i → i < {b}',f'{lo} ≤ i → i < {hi}')==clause
            red+=h+'\n'
        red+=f'theorem main : H1 → H2 → {t0} := by\n  intro left right f ho hc i hl hi\n  by_cases h : i < {mid}\n  · exact left f ho hc i hl h\n  · exact right f ho hc i (Nat.le_of_not_lt h) hi\nend {ns}\n'
        queue=[]
        def add(k,f,b,anc,arity):
            assert len(b)<(512 if arity else 1850)*1024 and b.count(b'(')==b.count(b')') and H(b) not in accepted.values()
            assert b'sorry' not in b and b'native_decide' not in b
            put(src,f,b)
            queue.append(dict(key=k,file=f,sha256=H(b),arity=arity,inputs=anc))
            print('SPLIT_SRC',k,base64.b64encode(gzip.compress(b,mtime=0)).decode(),flush=True)
        add(key+'_R1',rr,red.encode(),inputs,2)
        coverage=[]
        for n,(a,b) in enumerate(intervals,1):
            sub=pages[(a-lo)//64:(b-lo+63)//64]
            part='import OMAReductions.'+ns[4:]+'\nimport Mathlib\nnamespace C6Final\n'
            for pg in sub:
                page,size,start=map(int,re.match(r'theorem finalPg(\d+) : ∀ j : Fin (\d+), .*?c6FinalRef\) \((\d+)\+j.val\)',pg).groups())
                assert page*64==start and start>=a and start+size<=b
                coverage.extend(range(start,start+size))
                part+=opts+pg
            sig=signature.replace(f'(hl : {lo} ≤ i) (hi : i < {hi})',f'(hl : {a} ≤ i) (hi : i < {b})')
            assert sig!=signature
            route='  '+branches[n-1].replace('\n  ','\n').rstrip()+'\n'
            assert list(map(int,re.findall(r'have h := finalPg(\d+)',route)))==list(range(a//64,(b+63)//64))
            part+=opts+sig+' := by\n'+route+'end C6Final\n'+opts+main.replace(t0,ns+f'.H{n}')
            add(key+f'_H{n}','proofs/'+target+f'.R1.H{n}.lean',part.encode(),inputs+[(rr,H(red.encode()))],0)
        assert coverage==list(range(lo,hi))
    
        for t in queue:
            f=t['file']
            root=work/('preflight'+t['key'])
            shutil.copytree(base,root)
            for path,pin in t['inputs']+[(f,t['sha256'])]:
                data=(src/path).read_bytes()
                assert H(data)==pin
                put(root,clean(path),data)
            env=dict(os.environ,OMA_LINT_BASE_FILES=str(root/'BASE-PATHS.txt'),OMA_LINT_MERGED='1')
            subprocess.run(['bash','tools/check.sh',f,work/'static.json','--batch-lint-only'],cwd=root,env=env,check=True)
            l=J(work/'static.json')
            print('STATIC',l,flush=True)
            assert l['ok'] and l['problem']==goal(f) and l['file']==f and l['prerequisite']==clean(t['inputs'][-1][0]) and l['theorem']==(ns+'.main' if t['arity'] else 'OMA.solution') and len(l.get('hypotheses') or [])==t['arity']
            stage=work/('stage'+t['key'])
            (stage/'OMAStatements').mkdir(parents=True)
            for file in (root/'reductions').glob('*.lean'):
                put(stage,'OMAReductions/R_'+file.stem.replace('.','_')+'.lean',file.read_bytes())
            out=json.loads(subprocess.check_output(['python3','-I','tools/lint.py','--merged',str(stage),l['imports']],cwd=root,env=env))
            assert out['ok'] and len(out['checked'])==4+len(t['inputs'])
        print('MAP_PLAN',json.dumps(dict(root=cohort['root'],target=target,intervals=intervals,v3=H(oldsrc),siblings=sibling,queue=queue),separators=(',',':')),flush=True)
        allq.extend(queue)
    assert len({t['sha256'] for t in allq})==len({t['file'] for t in allq})==3*len(targets)
    put(work,'queue.json',json.dumps(allq).encode())
    digest=H((work/'queue.json').read_bytes())
    print('SET_DIGEST',group,digest,flush=True)
    if os.getenv('EXPECTED'):assert digest==os.environ['EXPECTED']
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
    assert len(q)==12 and q[-1]['key']==group+'_H4_H2' and q[-1]['arity']==0
    print('DEFER_SPLIT',q[-1]['key'],q[-1]['sha256'],flush=True)
    q=q[:-1]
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

if mode=='prepare':prepare()
elif mode=='run':
    assert os.environ['EXPECTED']==H((work/'queue.json').read_bytes())
    run()
else:one(J(work/'queue.json')[int(mode)])
