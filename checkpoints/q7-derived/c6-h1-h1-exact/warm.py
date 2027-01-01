"""Materialize one disjoint archived set, preflight ancestry, and check sequentially."""
from pathlib import Path
import json,os,sys,hashlib,subprocess,concurrent.futures,io,zipfile,base64,gzip,re,shutil,time
D=Path(__file__).resolve().parent
support=D.parent/'c6-independent-donor-roots'/'R7-p056-whole-H3-v6c-provider-stage'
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
def verify(v):
    assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
    match=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
    assert match and not set(re.split(r',\s*',match[1].strip()))-{'','propext','Classical.choice','Quot.sound'}
def clean(p):
    return 'reductions/'+p[8:] if p.startswith('parents/') else p
def goal(p):
    return p.split('/')[-1][:-5]
def unpack(x):
    b=gzip.decompress(base64.b64decode(x['packed'],validate=True))
    assert H(b)==x['digest']
    return json.loads(b)
baseline=J(D/'BASELINE.json')
G=unpack(baseline['graph'])
cases=unpack(baseline['cases'])
fixed="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean"
originalPin="156207e7dfbc90cfcaf29b9f90303df56f3f18440ae273ef162734c53b44e096"
fixedBytes=(D/'corrected'/fixed).read_bytes()
case=cases[fixed[:-5]]
assert case[2]==originalPin and case[4]==0
assert fixedBytes.count('∀ j<8857, Replay.Sat f (rootMask j)'.encode())==2
case[2]=H(fixedBytes)
case[6]=len(fixedBytes)
derived=J(D/'derived.json')
sources={v[3]:v[1] for v in derived.values()}
assert not set(derived).intersection(cases)
cases.update(derived)
T=G['root']
rows=G['rows']
known={p:v[0] for p,v in rows.items()}
known.update({Path(m['path']).stem:m['sha256'] for m in G['parents']})
for x in sorted((D/'accepted').glob('*.json')):
    doc=J(x)
    for key,pin,data in doc['raw']:
        z=base64.b64decode(data,validate=True)
        assert H(z)==pin
        r=json.loads(gzip.decompress(z))
        v=json.loads(r['verdict.json']);verify(v)
        l=json.loads(r['lineage.json'])
        assert v['problem']==goal(l['file']) and v['file']==l['file'] and l['key']==key
        for f in ['lineage.json','lint.json','verdict.json','metrics.txt']:
            assert H(r[f].encode())+'  '+f in r['checked.sha256'].splitlines()
        assert v['problem'] not in known
        known[v['problem']]=l['sha256']
        rows[v['problem']]=[l['sha256'],H(r['verdict.json'].encode()),l['arity'],str(x.name)]
for h,f in baseline['missing'].items():
    p=Path(f).stem
    if p in known:assert known[p]==h;continue
    a=p.rsplit('.R',1)[0]
    inputs=[(Path(f2).stem,h2) for h2,f2 in baseline['missing'].items() if p.startswith(Path(f2).stem+'.H')]
    chain={k:v for k,v in known.items() if p.startswith(k+'.H')}
    chain.update(inputs)
    cases[a]=[f.split('/')[0],'link'+h[:9],h,p,2,[chain[k] for k in sorted(chain,key=len)],0]
def gaps(p,out):
    opts=[q for q in [p]+[p+'.R'+str(i) for i in range(1,5)] if q in rows]
    if not opts:out.append(p);return
    assert len(opts)==1
    for i in range(rows[opts[0]][2]):gaps(opts[0]+'.H'+str(i+1),out)
holes=[];gaps(T,holes)
def plan(selection):
    todo=[];dirs=set();pins=dict(known)
    def walk(t,limit):
        if len(todo)>=limit:return
        solved=[p for p in [t]+[t+'.R'+str(i) for i in range(1,5)] if p in rows]
        if solved:
            assert len(solved)==1
            p=solved[0];n=rows[p][2]
        else:
            if t not in cases:return
            d,k,h,p,n,anc,b=cases[t]
            assert h not in G['denied'] and h not in pins.values() and p not in pins
            chain=sorted([r for r in pins if p.startswith(r+'.H')],key=len)
            assert [pins[r] for r in chain]==anc,(k,chain,anc)
            assert (not n and t==p) or (n and t==p.rsplit('.R',1)[0])
            dirs.add(d)
            inputs=[('parents/' if i<2 else 'reductions/')+r+'.lean' for i,r in enumerate(chain)]
            file=('reductions/' if n else 'proofs/')+p+'.lean'
            todo.append(dict(key=k+'_'+h[:8],file=file,sha256=h,inputs=list(zip(inputs,anc)),arity=n,dir=d,bytes=b))
            pins[p]=h
        for i in range(n):walk(p+'.H'+str(i+1),limit)
    for t,limit in selection:
        assert t in holes
        walk(t,len(todo)+limit)
    assert todo and len({t['key'] for t in todo})==len(todo)
    return todo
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
    src=work/'archive'
    queue=plan(J(D/'lanes.json')[group])
    data=json.dumps(queue).encode()
    print('SCOPE',group,len(queue),H(data),flush=True)
    for t in queue:
        d=Path('source/checkpoints/q7-derived/c6-triangle-whole/')/t['dir']
        for path,pin in t['inputs']+[(t['file'],t['sha256'])]:
            f=d/path
            if not f.exists():
                f=d/'reductions'/Path(path).name
            if t['dir']=='derived':
                p=goal(path)
                if p in sources:f=D/'derived'/(sources[p]+'.lean')
                else:
                    d2=d.parent/'G25-upper-p168-175-v6-math-handoff'
                    f=d2/path
                    if not f.exists():f=d2/'reductions'/Path(path).name
                    if not f.exists() or H(f.read_bytes())!=pin:
                        f=work/'pinned'/Path(path).name
                        if not f.exists():
                            put(work/'pinned',f.name,raw('febff5b221cb1b423a617db1f89941d45e8522b2','checkpoints/q7-derived/c6-triangle-whole/'+G['rows'][p][4],pin))
            blob=f.read_bytes()
            if f.name==fixed:
                assert H(blob)==originalPin
                assert b'refAt i<8857' in blob and blob.count(b'j<81301, Replay.Sat f (rootMask j)')==2
                assert blob.replace(b'j<81301, Replay.Sat f (rootMask j)',b'j<8857, Replay.Sat f (rootMask j)')==fixedBytes
                blob=fixedBytes
            assert H(blob)==pin,(path,pin)
            if path==t['file']:
                assert not t['bytes'] or t['bytes']==len(blob)
                assert len(blob)<=(512 if t['arity'] else 1850)*1024
            if not (src/path).exists():put(src,path,blob)
            else:assert H((src/path).read_bytes())==pin
    if queue:
        for t in queue:
            f=t['file']
            ns='OMA.R_'+goal(f).replace('.','_')
            root=work/('preflight'+t['key'])
            shutil.copytree(base,root)
            for path,pin in t['inputs']+[(f,t['sha256'])]:
                data=(src/path).read_bytes()
                assert H(data)==pin
                put(root,clean(path),data)
            env=dict(os.environ,OMA_LINT_BASE_FILES=str(root/'BASE-PATHS.txt'),OMA_LINT_MERGED='1')
            subprocess.run(['bash','tools/check.sh',f,work/'static.json','--batch-lint-only'],cwd=root,env=env,check=True)
            l=J(work/'static.json')
            print('STATIC',t['key'],l['ok'],flush=True)
            assert l['ok'] and l['problem']==goal(f) and l['file']==f and l['prerequisite']==clean(t['inputs'][-1][0]) and l['theorem']==(ns+'.main' if t['arity'] else 'OMA.solution') and len(l.get('hypotheses') or [])==t['arity']
            stage=work/('stage'+t['key'])
            (stage/'OMAStatements').mkdir(parents=True)
            for file in (root/'reductions').glob('*.lean'):
                put(stage,'OMAReductions/R_'+file.stem.replace('.','_')+'.lean',file.read_bytes())
            out=json.loads(subprocess.check_output(['python3','-I','tools/lint.py','--merged',str(stage),l['imports']],cwd=root,env=env))
            assert out['ok'] and len(out['checked'])==4+len(t['inputs'])
            shutil.rmtree(root);shutil.rmtree(stage)

    data=json.dumps(queue).encode()
    put(work,'queue.json',data)
    put(work,'digest',H(data).encode())
    print('PLAN32',base64.b64encode(gzip.compress(data,mtime=0)).decode(),flush=True)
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
def warm_prerequisites(t):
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
    assert len(modules)>3 and goal(t['file']) not in known
    (fc/'OMAStatements').mkdir()
    lint=json.loads(subprocess.check_output(['python3','-I','tools/lint.py','--merged',str(fc),modules[-1]],cwd=base,env=dict(os.environ,OMA_LINT_BASE_FILES=str(base/'BASE-PATHS.txt'),OMA_LINT_MERGED='1')))
    assert lint['ok'] and len(lint['checked'])==len(modules)+4
    with config.open('a') as f:
        for lib in ['OMAReductions','OMAStatements']:
            f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
    if group=='g7witness118':
        cache=work.parent/'lake-cache'
        assert H((cache/'manifest.json').read_bytes())=='92c33bd09651a351b47ca3fa57fdcec01a4060b62bd51533398d048bc2282a2e'
        m=J(cache/'manifest.json')
        assert m['lineage']==t['inputs'] and m['lean']==os.environ['ELAN_TOOLCHAIN']
        mod=m['module'].split('.')[-1]
        assert m['files'][mod+'.olean']=='506eaaf4cc97451672264935f0a8a56b5b3b1ae5d57153e407832abfad9afd28'
        for name,h in m['files'].items():
            f=Path(name)
            assert str(f.parent) in ('.','ir') and f.name.startswith(mod+'.')
            data=(cache/f).read_bytes()
            assert H(data)==h
            put(fc,'.lake/build/'+('ir' if str(f.parent)=='ir' else 'lib/lean')+'/OMAReductions/'+f.name,data)
        assert m['config']==H(config.read_bytes())
    for i in range(len(modules)-4,len(modules)):
        log=receipts/f'build-{i}.log'
        start=time.time()
        with log.open('w') as out:
            run=subprocess.run(['timeout','3600' if group in {'g7cache112','g7witness118'} and t['inputs'][i][1]=='d82605925dbdd0d9216d8a7454ae04284e8aaf0a039fd45a19e358d1456db66d' else '1200','lake','build',modules[i]],cwd=fc,stdout=out,stderr=subprocess.STDOUT)
        print('IMPORT_PROFILE',i,modules[i],t['inputs'][i][1],run.returncode,round(time.time()-start,2),flush=True)
        if run.returncode:
            print(log.read_text()[-900:]);raise SystemExit(run.returncode)
    if group in {'g7cache112','g7witness118'}:
        assert t['inputs'][-1][1]=='d82605925dbdd0d9216d8a7454ae04284e8aaf0a039fd45a19e358d1456db66d'
        dest=receipts/'lake-cache'
        dest.mkdir()
        mod=modules[-1].split('.')[-1]
        saved={}
        for x in (fc/'.lake/build/lib/lean/OMAReductions').glob(mod+'.*'):
            if x.is_file():
                shutil.copyfile(x,dest/x.name)
                saved[x.name]=H(x.read_bytes())
        ir=fc/'.lake/build/ir/OMAReductions'
        for x in ir.glob(mod+'.*'):
            if x.is_file():
                (dest/'ir').mkdir(exist_ok=True)
                shutil.copyfile(x,dest/'ir'/x.name)
                saved['ir/'+x.name]=H(x.read_bytes())
        assert mod+'.olean' in saved
        meta=dict(source=t['inputs'][-1][1],lineage=t['inputs'],module=modules[-1],lean=os.environ['ELAN_TOOLCHAIN'],formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',config=H(config.read_bytes()),files=saved)
        (dest/'manifest.json').write_text(json.dumps(meta,sort_keys=True))
        print('CACHE_PIN',H((dest/'manifest.json').read_bytes()),saved[mod+'.olean'],flush=True)
    config.write_bytes(baseline_cfg)
    for lib in ['OMAReductions','OMAStatements']:
        shutil.move(fc/lib,work/('warmed-'+lib))
    assert not subprocess.check_output(['git','status','--porcelain'],cwd=fc)
def run():
    q=J(work/'queue.json')
    if group in {"g7staged","g11staged","g11stagedR","g11ref10","g7cache112","g7witness118","g7isolated"}:warm_prerequisites(q[0])
    for i,t in enumerate(q):
        out=receipts/t['key']
        for prev in q[:i]:
            d=receipts/prev['key']
            verify(J(d/'verdict.json'))
            subprocess.run(['sha256sum','--quiet','-c','checked.sha256'],cwd=d,check=True)
        print('START',i,t['key'],time.time(),flush=True)
        cmd=['sudo','-n','--preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT','systemd-run','--quiet','--scope','-p','MemoryMax=12G','-p','MemorySwapMax=0','-p','OOMPolicy=kill','--uid='+str(os.getuid()),'--gid='+str(os.getgid()),'--','env','HOME='+os.environ['HOME'],'PATH='+os.environ['PATH'],'RUNNER_TEMP='+os.environ['RUNNER_TEMP'],'python3','-I',__file__,group,str(i)]
        rc=subprocess.run(cmd).returncode
        if group in {'g7cache112','g7witness118'}:
            m=J(receipts/'lake-cache/manifest.json')
            n=m['module'].split('.')[-1]+'.olean'
            assert H((work/'FC/.lake/build/lib/lean/OMAReductions'/n).read_bytes())==m['files'][n]
            print('CACHE_AFTER',i,m['files'][n],flush=True)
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
group,mode=sys.argv[1:] if __name__=='__main__' else ('','audit')

if mode=='audit':pass
elif mode=='prepare':prepare()
elif mode=='run':
    assert (work/'digest').read_text()==H((work/'queue.json').read_bytes())
    run()
else:one(J(work/'queue.json')[int(mode)])
