"""Verify archived split receipts and reconstruct exact recursive closures. No proof replay."""
from pathlib import Path
import base64,gzip,json,re,runpy
D=Path(__file__).resolve().parent
state=runpy.run_path(str(D/'verify-subinterval.py'))
J,H,target,visit,verify,known,prior=[state[k] for k in ['J','H','target','visit','verify','known','prior']]
stats={}
roots={}
for file in sorted((D/'branches').glob('*-receipts.json')):
    rec=json.loads(file.read_bytes())
    lane=rec['group']
    group,num=lane.split('x')
    plan=J('branches/'+lane+'-sources.json')
    orig=J('sets/'+group+'-sources.json')
    block=orig['maps'][int(num)-1]
    root=block['root']
    roots[group]=root
    assert rec['run']==plan['officialRun']
    top=block['queue'][0]
    q=[]
    if target(top['file']) not in known:q.append(top)
    else:assert known[target(top['file'])]==top['sha256']
    coverage={}
    for m in plan['maps']:
        n=int(m['target'][-1])
        assert n in [1,2] and m['target']==block['target']+'.R1.H'+str(n)
        original=block['queue'][n]
        assert original['sha256']==m['v3']
        (a,b),(c,d)=m['intervals']
        assert [a,d]==block['intervals'][n-1] and a<b==c<d
        r,s,t=m['queue']
        assert [target(x['file']) for x in (r,s,t)]==[m['target']+x for x in ('.R1','.R1.H1','.R1.H2')]
        assert r['inputs']==original['inputs'] and s['inputs']==t['inputs']==r['inputs']+[[r['file'],r['sha256']]]
        assert [r['arity'],s['arity'],t['arity']]==[2,0,0]
        coverage[s['key']]=(a,b)
        coverage[t['key']]=(c,d)
        q.extend([r,s,t])
    assert H(json.dumps(q).encode())==plan['digest'] and len(q)==len(plan['sources'])>=len(rec['raw'])
    metrics=stats.setdefault(group,list(J('sets/'+group+'-PARTIAL.json')['metrics']))
    for i,(t,(k,z)) in enumerate(zip(q,plan['sources'],strict=True)):
        source=gzip.decompress(base64.b64decode(z,validate=True))
        assert k==t['key'] and H(source)==t['sha256']
        if k in coverage:
            pages=[]
            for page,size in re.findall(r'theorem finalPg(\d+) : ∀ j : Fin (\d+)',source.decode()):
                pages.extend(range(int(page)*64,int(page)*64+int(size)))
            assert pages==list(range(*coverage[k]))
        if i>=len(rec['raw']):continue
        key,compressedSHA,payload=rec['raw'][i]
        assert k==key
        b=base64.b64decode(payload,validate=True)
        assert H(b)==compressedSHA
        files=json.loads(gzip.decompress(b))
        for name in ['metrics.txt','verdict.json','lineage.json','lint.json']:
            assert H(files[name].encode())+'  '+name in files['checked.sha256'].splitlines()
        v=json.loads(files['verdict.json'])
        verify(v)
        assert t==json.loads(files['lineage.json'])
        lint=json.loads(files['lint.json'])
        assert lint['ok'] and all(v.get(k)==lint.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
        problem=v['problem']
        assert t['key']==key and v['file']==t['file'] and problem==target(t['file'])
        assert t['arity']==len(v.get('hypotheses') or [])
        assert problem not in known and t['sha256'] not in known.values()
        last=''
        for path,pin in t['inputs']:
            pt=target(path)
            assert pt.startswith(last) and pt!=last and problem.startswith(pt+'.H') and known[pt]==pin,(problem,path,pin)
            last=pt
        assert last==v['prerequisite'].split('/')[-1][:-5]
        known[problem]=t['sha256']
        prior[problem]=[rec['job'],t['sha256'],H(files['verdict.json'].encode()),H(files['lineage.json'].encode()),t['arity']]
        m=files['metrics.txt']
        peak=int(re.search(r'Maximum resident set size .*?: (\d+)',m)[1])
        elapsed=re.search(r'Elapsed .*?\): (\S+)',m)[1]
        seconds=0
        for field in elapsed.split(':'):seconds=seconds*60+float(field)
        metrics.append(dict(key=k,wall=seconds,RSS_KiB=peak))
for group,root in roots.items():
    metrics=stats[group]
    seen=[];holes=[]
    visit(root,seen,holes)
    print('BRANCH_TREE',json.dumps(dict(group=group,root=root,holes=holes,metrics=metrics,wall=sum(x['wall'] for x in metrics),maxRSS_KiB=max(x['RSS_KiB'] for x in metrics),nodes={t:prior[t] for t in seen}),separators=(',',':')))
