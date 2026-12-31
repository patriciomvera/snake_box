"""Reconstruct both donor graphs exclusively from immutable accepted receipts."""
import runpy,io,contextlib,json,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    a=runpy.run_path(str(D/'verify-recovery.py'))
    b=runpy.run_path(str(D/'verify-subinterval.py'))
rows=a['prior']
for t,r in b['prior'].items():
    if t in rows:assert rows[t]==r
    rows[t]=r
J,H,verify,get=[a[k] for k in ['J','H','verify','state']]
get=get['get']
def insert(v,source,digest,ref):
    verify(v)
    t=v['problem']
    if t in rows:
        assert rows[t][1:3]==[source,digest]
    else:rows[t]=[ref,source,digest,None,len(v.get('hypotheses') or [])]
    return t
def read(ref,path,source,digest):
    raw=get(ref,path)
    assert H(raw)==digest,path
    return insert(json.loads(raw),source,digest,ref+':'+path)
for p in a['state']['pinned'][4:6]:
    pin=next(q for q in p['rawPins'] if q['kind']=='verdict')
    read(pin['ref'],pin['path'],p['sourceSHA256'],p['verdictSHA'])
for k,r in J('R21-PRIOR.json').items():
    z=r['files']
    insert(json.loads(z['verdict.json']),json.loads(z['ACTUAL-RESULT.json'])['source_sha256'],H(z['verdict.json'].encode()),k)
check=json.loads(get('0563cad77edfcc8072704ddfb84ba4643bef7f34','checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-EXACT-FINAL-CLOSURE-CHECKLIST.json'))
o=check['original']+'.R1'
for key,problem in [('original_reduction',o),('projection_H1',o+'.H1')]:
    c=check[key]
    assert read(c['ref'],c['path'].replace('.receipt.json','.verdict.json'),c['source_sha256'],c['actual']['receipt']['verdict_sha256'])==problem
assert rows[o][-1]==3 and rows[o+'.H1'][-1]==0
import sys
frontier=J(sys.argv[1])
result={}
for i,d in enumerate(check['donors'],2):
    name=d['group']
    info=J('EXACT-REMAINING.json')['donors'][name]
    root=info['root']
    assert root==read(d['ref'],d['path'],d['source_sha256'],d['sha256']) and root.startswith(o+f'.H{i}.R') and rows[root][-1]==3
    p=d['physical_H1']
    assert read(p['ref'],p['path']+'/verdict.json',p['actual']['source_sha256'],p['sha256'])==root+'.H1'
    used=[];holes=[]
    a['visit'](root,used,holes)
    digest=H(json.dumps([[t,*rows[t]] for t in used],separators=(',',':')).encode())
    # The caller supplies the sealed first eighth as an explicit boundary.
    # A pinned ancestor hash identifies its source but does not itself certify it.
    ledger=json.loads(get('32220f1a75a41aec5a7c7b45a6ddaba17fd28297','checkpoints/q7-derived/acceptance-ledger/'+name.lower()+'-canonical-52562472038/ACTUAL-ACCEPTED.json'))
    anchor=dict(file=info['first32']+'.R1.lean',sha256=info['first32Source'])
    assert anchor in ledger['rows'][0]['orderedAncestors']
    assert holes.count(info['first32'])==1
    holes.remove(info['first32'])
    missing=[t for t in holes if not any(t.startswith(x['root']+'.') for x in info['cohorts'])]
    print('ROOT_SCAN',name,len(used),len(holes),digest,len(missing),missing[:4],flush=True)
    assert not missing
    assert len(set(used))==len(used) and len(set(holes))==len(holes)
    assert all(c['root']+'.R1' in used for c in info['cohorts'])
    assert sorted(holes)==sorted(frontier['remaining'][name])
    assert len({rows[t][1] for t in used})==len(used)
    for child in frontier['changes']:
        if not child['group'].startswith(name+'p'):continue
        seen=[]; gaps=[]
        a['visit'](child['root'],seen,gaps)
        assert gaps==child['holes'] and len(seen)==child['nodeCount']
        assert set(seen)<=set(used)
    result[name]=dict(acceptedSource=rows[root][1],rootVerdict=rows[root][2],physicalVerdict=rows[root+'.H1'][2],root=root,nodeCount=len(used),digest=digest,holes=holes,first32AcceptedBoundary=anchor,closed=not holes)
    if not holes and len(sys.argv)>2 and sys.argv[2]==name:
        import gzip,base64
        packed=gzip.compress(json.dumps([[t,*rows[t]] for t in used],separators=(',',':')).encode(),mtime=0)
        z=base64.b64encode(packed).decode()
        print('GRAPH',name,digest,H(packed),len(z))
        for k in range(0,len(z),3000):print('ROW_DATA',k,z[k:k+3000])
result['original']=dict(target=check['original'],reduction=rows[o],projection=rows[o+'.H1'],closed=all(r['closed'] for r in result.values()))
result['frontier']=dict(file=sys.argv[1],sha256=H((D/sys.argv[1]).read_bytes()))
print('ASSEMBLY',json.dumps(result,separators=(',',':')))
