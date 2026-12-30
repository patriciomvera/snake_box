"""Replay checks of pinned receipt bytes only. No Lean, SAT or submissions."""
from pathlib import Path
import base64,gzip,json,re,runpy
D=Path(__file__).resolve().parent
state=runpy.run_path(str(D/'verify.py'))
J=state['read']
H=state['sha']
prior=state['rows']
frontier=state['frontier']
get=state['get']
def verify(v):
    assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
    m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
    assert m and not set(re.split(r',\s*',m[1].strip()))-{'','propext','Classical.choice','Quot.sound'}
def target(path):return path.split('/')[-1][:-5]
plan=J('WARM-SETS.json')
pinned=J('../R7-p056-whole-H3-v6c-provider-stage/ANCESTOR-GATE.json')['rows']
known={t:r[1] for t,r in prior.items()}
for x in pinned[:4]:
    assert x['verdict']=='accepted' and x['guard']
    src=x['sourceSHA256']
    t=next(y['path'] for y in J('../R7-p056-whole-H3-v6c-provider-stage/PHYSICAL-PLAN-IMPORTS.json')['importClosurePhysicalRootFirst'] if y['sha256']==src)
    known[target(t)]=src
bridge=get('85c0c4837692469f4f9660f5e90486b28ec1e93b','checkpoints/q7-derived/c6-whole-balanced-half-actual/R21/verdict.json')
assert H(bridge)=='d1318d11fe4874c8c1ddb97de536fa2515469196dcfb2a0f028a5fa146900fe2'
verify(json.loads(bridge))
known[json.loads(bridge)['problem']]='e1e520f465fcd65e195322c84a0add735c6d607a246b1ff071e8644ca189309a'
for k,item in J('R21-PRIOR.json').items():
    f=item['files']
    assert H(f['ACTUAL-RESULT.json'].encode())==item['pin']['actual_sha256']
    a=json.loads(f['ACTUAL-RESULT.json'])
    for name in ['verdict.json','tests/lineage.json']:assert H(f[name].encode())==a['raw_file_shas'][name]
    v=json.loads(f['verdict.json'])
    verify(v)
    assert a['source_sha256']==json.loads(f['tests/lineage.json'])['sha256']
    assert set(a['ordered_ancestor_shas'])<=set(known.values())
    known[v['problem']]=a['source_sha256']
verified={}
new=[]
for p in sorted((D/'warm-receipts').glob('*.json')):
    receipt=json.loads(p.read_bytes())
    group=receipt['group']
    for key,compressedSHA,payload in receipt['raw']:
        b=base64.b64decode(payload,validate=True)
        assert H(b)==compressedSHA
        files=json.loads(gzip.decompress(b))
        for name in ['metrics.txt','verdict.json','lineage.json','lint.json']:
            assert H(files[name].encode())+'  '+name in files['checked.sha256'].splitlines()
        v=json.loads(files['verdict.json'])
        verify(v)
        t=json.loads(files['lineage.json'])
        lint=json.loads(files['lint.json'])
        assert lint['ok'] and all(v.get(k)==lint.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
        problem=v['problem']
        assert t['key']==key and v['file']==t['file'] and problem==target(t['file'])
        assert t['arity']==len(v.get('hypotheses') or [])
        assert [key,t['file'],t['sha256'],t['arity']] in plan[group]['items']
        assert problem not in known and t['sha256'] not in known.values()
        last=''
        for path,pin in t['inputs']:
            pt=target(path)
            assert pt.startswith(last) and pt!=last and problem.startswith(pt+'.H') and known[pt]==pin,(problem,path,pin)
            last=pt
        assert last==v['prerequisite'].split('/')[-1][:-5]
        known[problem]=t['sha256']
        prior[problem]=[receipt['job'],t['sha256'],H(files['verdict.json'].encode()),H(files['lineage.json'].encode()),t['arity']]
        verified.setdefault(group,[]).append(key)
        new.append(dict(group=group,job=receipt['job'],key=key,problem=problem,source=t['sha256'],verdict=prior[problem][2],lineage=prior[problem][3]))
visit=state['visit']
ranges=[]
for r in frontier['cohorts']:
    seen=[];holes=[]
    visit(r['root'],seen,holes)
    ranges.append(dict(donor=r['d'],lo=r['lo'],hi=r['hi'],root=r['root'],verifiedTreeSize=len(seen),missing=holes))
    if not holes:print('COMPLETE_SUBTREE',r['d'],r['lo'],r['hi'],len(seen))
print('VERIFIED_WARM',len(new))
print('REMAINING_WARM',sum(len(x['items']) for x in plan.values())-len(new))
print('DONORS_OPEN')
result=dict(status='Donors and original remain open',ranges=ranges,new=new)
if __name__=='__main__':
    import sys
    if len(sys.argv)==2:Path(sys.argv[1]).write_text(json.dumps(result,indent=1)+'\n')
