"""Verify published donor graph bytes against a fresh traversal of archived verdicts."""
from pathlib import Path
import runpy,sys,json,base64,gzip
D=Path(__file__).resolve().parent
assert len(sys.argv)==2 and __debug__
a=runpy.run_path(str(D/'export-exact.py'))
R,H,J=[a[k] for k in ['result','H','J']]
o=R['original']
assert o['closed'] and o['reduction'][-1]==3 and o['projection'][-1]==0
out=dict(original=o,frontier=R['frontier'],checker=a['check']['checker_rev'],rule=a['check']['closure_rule'],donors={})
seen=set()
for i,name in enumerate(['R7','R21'],2):
    s=J(name+'-DONOR-SEAL.json')
    assert s['closed'] and not s['holes']
    assert all(v==s[k] for k,v in R[name].items())
    assert s['root'].rsplit('.R',1)[0]==o['target']+'.R1.H'+str(i)
    packed=base64.b64decode(s['rows'],validate=True)
    assert H(packed)==s['packedSHA256']
    raw=gzip.decompress(packed)
    assert H(raw)==s['digest']
    graph=json.loads(raw)
    assert len(graph)==s['nodeCount'] and graph[0][0]==s['root']
    for problem,*row in graph:
        assert problem not in seen and row==a['rows'][problem]
        seen.add(problem)
    out['donors'][name]=dict(R[name],sealSHA256=H((D/(name+'-DONOR-SEAL.json')).read_bytes()),audit=s['audit'])
print('FINAL_EXACT',json.dumps(out,separators=(',',':')))
