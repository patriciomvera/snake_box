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
for file in sorted((D/'sets').glob('*-receipts.json')):
    rec=json.loads(file.read_bytes())
    plan=J('sets/'+rec['group']+'-sources.json')
    assert plan['officialRun']==rec['run']
    baseline=J('split/EXACT-STOP.json')
    group=rec['group']
    donor,num=group.split('p')
    root=next(x['root'] for x in state['ranges'] if x['donor']==donor and x['lo']==int(num))
    targets=[t for t in baseline['remaining'][donor] if t.startswith(root+'.')]
    assert group!='R7p40' and 2<=len(targets)<=4 and [x['target'] for x in plan['maps']]==targets
    queue=[t for block in plan['maps'] for t in block['queue']]
    assert H(json.dumps(queue).encode())==plan['digest'] and len(queue)==len(plan['sources'])==3*len(targets)
    assert len(rec['raw'])<=len(queue)
    recovery=D/'sets'/(group+'-profile.json')
    if recovery.exists():
        record=json.loads(recovery.read_bytes())
        assert record['job']=={'R7p48':'6b35358e96fdc27e8a60afd1','R21p32':'6b3535928ed4b5948f9d7784'}[group]
        assert record['meta']['code']==0 and int(record['meta']['before']['memory.max'])==32000000000
        assert record['meta']['sha256']==queue[-1]['sha256'] and len(rec['raw'])+1==len(queue)
        rec['raw'].append(record['raw'])
    metrics=[]
    for index,(t,(k,z)) in enumerate(zip(queue,plan['sources'],strict=True)):
        block=plan['maps'][index//3]
        q=block['queue']
        i=index%3
        goal=block['target']
        assert block['root']==root and goal.startswith(root+'.R1.H3.R1.H')
        assert [x['arity'] for x in q]==[2,0,0]
        (lo,mid),(m,hi)=block['intervals']
        assert lo<mid==m<hi and lo%64==mid%64==0
        assert [known[g] for g in (goal[:-1]+str(j) for j in range(1,5)) if g not in targets]==block['siblings']
        assert goal not in known
        assert [target(x['file']) for x in q]==[goal+'.R1',goal+'.R1.H1',goal+'.R1.H2']
        source=gzip.decompress(base64.b64decode(z,validate=True))
        assert k==t['key'] and H(source)==t['sha256']
        if i:
            assert t['inputs']==q[0]['inputs']+[[q[0]['file'],q[0]['sha256']]]
            a,b=block['intervals'][i-1]
            coverage=[]
            for page,size in re.findall(r'theorem finalPg(\d+) : ∀ j : Fin (\d+)',source.decode()):
                start=int(page)*64
                coverage.extend(range(start,start+int(size)))
            assert coverage==list(range(a,b))
        if index>=len(rec['raw']):continue
        key,compressedSHA,payload=rec['raw'][index]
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
        prior[problem]=[record['job'] if recovery.exists() and index+1==len(queue) else rec['job'],t['sha256'],H(files['verdict.json'].encode()),H(files['lineage.json'].encode()),t['arity']]
        m=files['metrics.txt']
        peak=int(re.search(r'Maximum resident set size .*?: (\d+)',m)[1])
        elapsed=re.search(r'Elapsed .*?\): (\S+)',m)[1]
        seconds=0
        for field in elapsed.split(':'):seconds=seconds*60+float(field)
        metrics.append(dict(key=k,wall=seconds,RSS_KiB=peak))
    seen=[]; holes=[]
    visit(root,seen,holes)
    assert bool(holes)==(len(rec['raw'])<len(queue))
    print('RESULT_TREE',json.dumps(dict(group=rec['group'],root=root,holes=holes,metrics=metrics,wall=sum(x['wall'] for x in metrics),maxRSS_KiB=max([x['RSS_KiB'] for x in metrics] or [0]),nodes={t:prior[t] for t in seen}),separators=(',',':')))
