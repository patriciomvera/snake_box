"""Read-only donor co-location analysis. Does not create reductions or evaluate paths."""
import ast, hashlib, json, re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
bank=Path(__file__).resolve().parent.parent/'shared24'
def read(name):
    return (bank/(name+'.lean')).read_text()
def lists(name,regex):
    return [v for s in re.findall(r'^def (?:'+regex+r') : .*? := (\[.*\])$',read(name),re.M)
            for v in ast.literal_eval(s.replace('⟨','(').replace('⟩',')'))]
def analyze(k):
    if k==3:
        donors=[m for f in ('Segment0','UniqueBatch360','Segment368','Segment376') for m,d in lists(f,'batch')]
        copies=lists('Links3','imgs')
    else:
        path={2:'Route2',4:'Parts4'}[k]
        donors=[m for m,d in lists(path,'bank24[0-9]+')]
        copies=lists(path,'imgs[0-9]*')
    owner={x:x for x in donors}
    for x,y,_,_ in copies:
        assert y in donors and owner.setdefault(x,y)==y
    result=dict(donors=len(donors),images=len(copies),distinct=len(owner))
    if k==3:
        assert len(owner)==63
        return dict(result,scope='Links3 fragment only')
    rows=lists('Sheet'+str(k),'rows')
    assert len(rows)==348
    # Any two rows using the same donor must travel together for zero replication.
    parent=list(range(len(rows)))
    def find(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    first={}
    for i,(_,masks) in enumerate(rows):
        for mask in masks:
            j=first.setdefault(owner[mask],i)
            parent[find(j)]=find(i)
    components={}
    for i in range(len(rows)):
        components.setdefault(find(i),[]).append(i)
    sizes=sorted(map(len,components.values()),reverse=True)
    return dict(result,used_donors=len(first),largest_component=sizes[0],components=len(sizes),
                frontier_sha256=hashlib.sha256(repr([s for s,_ in rows]).encode()).hexdigest())
with ThreadPoolExecutor(3) as pool:
    summary=dict(zip(('H2','H3','H4'),pool.map(analyze,(2,3,4))))
assert summary['H2']['frontier_sha256']==summary['H4']['frontier_sha256']
print(json.dumps(summary,indent=2))
