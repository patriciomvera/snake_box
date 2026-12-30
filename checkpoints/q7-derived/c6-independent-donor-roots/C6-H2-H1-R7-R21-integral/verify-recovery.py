"""Verify archived split receipts and reconstruct exact recursive closures. No proof replay."""
from pathlib import Path
import base64,gzip,json,re,runpy
D=Path(__file__).resolve().parent
state=runpy.run_path(str(D/'verify-warm.py'))
J,H,target,visit,verify,known,prior=[state[k] for k in ['J','H','target','visit','verify','known','prior']]
for row in state['pinned'][4:6]:
    pin=next(u for u in row['rawPins'] if u['kind']=='verdict')
    raw=state['get'](pin['ref'],pin['path'])
    assert H(raw)==row['verdictSHA']
    v=json.loads(raw)
    verify(v)
    known[v['problem']]=row['sourceSHA256']
for file in sorted((D/'split').glob('*-receipts.json')):
    rec=json.loads(file.read_bytes())
    plan=J('split/'+rec['group']+'-sources.json')
    assert plan['officialRun']==rec['run']
    if rec['group']=='R7p40':
        profile=J('sets/R7p40-profile.json')
        assert profile['job']=='6b34fd2b62d8b2d468cf3f52' and profile['meta']['code']==0
        assert len(rec['raw'])==2 and profile['meta']['sha256']==plan['queue'][2]['sha256']
        assert int(profile['meta']['before']['memory.max'])>=29*2**30
        rec['raw'].append(profile['raw'])
    q=plan['queue']
    assert H(json.dumps(q).encode())==plan['digest'] and len(q)==len(plan['sources'])==3
    assert [x['arity'] for x in q]==[2,0,0]
    (lo,mid),(m,hi)=plan['intervals']
    assert lo<mid==m<hi and lo%64==mid%64==0
    goal=plan['target']
    assert goal==plan['root']+'.R1.H3.R1.H4'
    assert [known[goal[:-1]+str(i)] for i in (1,2,3)]==plan['siblings']
    assert goal not in known
    assert [target(t['file']) for t in q]==[goal+'.R1',goal+'.R1.H1',goal+'.R1.H2']
    assert 0<=len(rec['raw'])<=3
    metrics=[]
    for i,(t,(k,z)) in enumerate(zip(q,plan['sources'],strict=True)):
        source=gzip.decompress(base64.b64decode(z,validate=True))
        assert k==t['key'] and H(source)==t['sha256']
        if i:
            assert t['inputs']==q[0]['inputs']+[[q[0]['file'],q[0]['sha256']]]
            a,b=plan['intervals'][i-1]
            coverage=[]
            for page,size in re.findall(r'theorem finalPg(\d+) : ∀ j : Fin (\d+)',source.decode()):
                start=int(page)*64
                coverage.extend(range(start,start+int(size)))
            assert coverage==list(range(a,b))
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
        prior[problem]=[profile['job'] if rec['group']=='R7p40' and i==2 else rec['job'],t['sha256'],H(files['verdict.json'].encode()),H(files['lineage.json'].encode()),t['arity']]
        m=files['metrics.txt']
        peak=int(re.search(r'Maximum resident set size .*?: (\d+)',m)[1])
        elapsed=re.search(r'Elapsed .*?\): (\S+)',m)[1]
        seconds=0
        for field in elapsed.split(':'):seconds=seconds*60+float(field)
        metrics.append(dict(key=k,wall=seconds,RSS_KiB=peak))
    seen=[]; holes=[]
    visit(plan['root'],seen,holes)
    assert bool(holes)==(len(rec['raw'])<3)
    print('RESULT_TREE',json.dumps(dict(group=rec['group'],root=plan['root'],holes=holes,metrics=metrics,wall=sum(x['wall'] for x in metrics),maxRSS_KiB=max([x['RSS_KiB'] for x in metrics] or [0]),nodes={t:prior[t] for t in seen}),separators=(',',':')))
