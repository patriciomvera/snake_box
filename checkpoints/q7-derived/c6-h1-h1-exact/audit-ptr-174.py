"""Read-only layer over the pinned historical receiver. No Lean or certificate rechecks."""
import pathlib,runpy,contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    st=runpy.run_path(str(pathlib.Path(__file__).with_name('verify.py')))
globals().update({k:v for k,v in st.items() if not k.startswith('__')})
start=J(D/'FRONTIER-125.json')
for g0 in ('G7','G11','G9','G25','G33'):
    assert seal(roots[g0])==start['donors'][g0],g0
new=[]
parents=[]
front=set(start['root']['holes'])
for path in sorted(list(D.glob('G*-PTR-*-RESULT.json'))+list(D.glob('G*-SPLIT-*-RESULT.json'))):
    j=J(path)
    lines=j['evidence']
    source=j['ledger'][-1]
    assert source['commandMatches'] and j['checker']['toolsCheckShSHA256']=='abdf1a2f5d7f981c146e1ac3b7576aaccc53c746022b068c4ee096ae6cb8e7b1'
    qz=next(x.split()[1] for x in lines if x.startswith('PLAN32 '))
    blob=gzip.decompress(base64.b64decode(qz,validate=True))
    assert H(blob)==next(x.split()[3] for x in source['start'] if x.startswith('SCOPE '))
    queue=json.loads(blob)
    compiled=next(x[16:] for x in lines if x.startswith('COMPILED_BEFORE '))
    idx=-1
    for i,line in enumerate(lines):
        if not line.startswith('RAW_HEADER '):continue
        idx+=1
        _,key,pin,size=line.split()
        q=queue[idx]
        assert q['key']==key and q['arity'] in (0,2)
        k=i+1
        parts=''
        while k<len(lines) and lines[k].startswith('RAW_PART '):
            _,off,seg=lines[k].split()
            assert int(off)==len(parts)
            parts+=seg
            k+=1
        assert len(parts)==int(size)
        raw=base64.b64decode(parts,validate=True)
        assert H(raw)==pin
        files=json.loads(gzip.decompress(raw))
        if 'verdict.json' not in files:continue
        verdict=json.loads(files['verdict.json'])
        if verdict.get('verdict')!='accepted':continue
        assert lines[k]=='COMPILED_AFTER '+compiled
        verify(verdict)
        assert json.loads(files['lineage.json'])==q
        lint=json.loads(files['lint.json'])
        assert lint['ok'] and all(verdict.get(a)==lint.get(a) for a in ['target','file','theorem','type','imports','prerequisite','hypotheses','polarity'])
        assert len(verdict.get('hypotheses') or [])==q['arity']
        for f in ('lineage.json','verdict.json','metrics.txt','lint.json','check.log','lint.log'):
            assert H(files[f].encode())+'  '+f in files['checked.sha256'].splitlines()
        p=verdict['problem']
        assert p not in known and q['sha256'] not in known.values()
        n=q['arity']
        if n:assert p.endswith('.R1')
        problem=p[:-3] if n else p
        assert problem in front
        front.remove(problem)
        if n:
            front.update([p+'.H1',p+'.H2'])
            parents.append(p)
        assert q['file']==verdict['file']==('reductions/' if n else 'proofs/')+p+'.lean'
        assert [(Path(f).name,h) for f,h in q['inputs']]==chain(p)
        assert verdict['prerequisite']==clean(q['inputs'][-1][0])
        parent=p.rsplit('.H',1)[0]
        assert rows[parent][2]==2 and rows[parent][0]==q['inputs'][-1][1]
        parents.append(parent)
        known[p]=q['sha256']
        rows[p]=[q['sha256'],H(files['verdict.json'].encode()),n,path.name]
        new.append([p,*rows[p],source['spec'],source['job'],pin])
parents=set(parents)
sealsOut={}
for r in sorted(parents):
    p=r.rsplit('.R',1)[0]
    while p.startswith(roots['G7']) or p.startswith(roots['G11']):
        a=seal(p)
        if not a['closed']:break
        graph=[];m=[];coverage(p,graph,m)
        assert not m
        sealsOut[p]=dict(**a,graph=[[t,*rows[t][:3]] for t in graph],ancestors=chain(p))
        p=p.rsplit('.R',1)[0] if '.R' in p else ''
updated={k:seal(t) for k,t in roots.items()}
assert len({t[0] for t in new})==len(new)
assert front==set(seal(T)['holes'])
assert len(new)+start['root']['nodes']==seal(T)['nodes']
print('SEALS136',base64.b64encode(gzip.compress(json.dumps(dict(root=seal(T),donors=updated,seals=sealsOut,receipts=new),separators=(',',':')).encode(),mtime=0)).decode())
