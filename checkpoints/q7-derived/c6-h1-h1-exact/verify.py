"""Read only verified bytes. Validate the ordered dependency graph and plan disjoint residuals."""
import runpy,pathlib
state=runpy.run_path(str(pathlib.Path(__file__).with_name('warm.py')))
globals().update({k:v for k,v in state.items() if not k.startswith('__')})
from collections import Counter
def coverage(t,seen,open_):
    opts=[p for p in [t]+[t+'.R'+str(i) for i in range(1,5)] if p in rows]
    if not opts:open_.append(t);return
    assert len(opts)==1
    p=opts[0];seen.append(p)
    for i in range(rows[p][2]):coverage(p+'.H'+str(i+1),seen,open_)
def seal(t):
    seen=[];open_=[];coverage(t,seen,open_)
    assert len(set(seen))==len(seen)
    return dict(target=t,nodes=len(seen),holes=open_,closed=not open_,digest=H(json.dumps([[k,*rows[k][:3]] for k in seen],separators=(',',':')).encode()))
def chain(p):
    return [(k+'.lean',known[k]) for k in sorted(known,key=len) if p.startswith(k+'.H')]
metrics=[]
for p,v in rows.items():
    if len(v)==6:
        c=chain(p)
        if p not in G['detached'] or len(c)==p.count('.H')-4:
            assert H(json.dumps(c).encode())==v[-1],p
for f in sorted((D/'accepted').glob('*.json')):
    d=J(f)
    qblob=gzip.decompress(base64.b64decode(d['plan'],validate=True))
    assert H(qblob)==d['digest']
    q=json.loads(qblob)
    assert len(d['raw'])<=len(q) and (d['conclusion']!='success' or len(d['raw'])==len(q))
    for i,(key,pin,data) in enumerate(d['raw']):
        r=json.loads(gzip.decompress(base64.b64decode(data)))
        v=json.loads(r['verdict.json']);l=json.loads(r['lineage.json']);n=json.loads(r['lint.json'])
        assert n['ok'] and all(v.get(k)==n.get(k) for k in ['target','file','theorem','type','imports','prerequisite','hypotheses','polarity'])
        assert q[i]==l and l['arity']==len(v.get('hypotheses') or [])
        p=v['problem'];t=p.rsplit('.R',1)[0] if l['arity'] else p
        assert [(Path(f).name,h) for f,h in l['inputs']]==chain(p)
        assert v['prerequisite']==clean(l['inputs'][-1][0])
        if t in cases:assert cases[t][2]==l['sha256']
        else:assert l['sha256'] in baseline['missing']
        m=r['metrics.txt'];rss=int(re.search(r'Maximum resident set size .*?: (\d+)',m)[1])
        seconds=0
        for part in re.search(r'Elapsed .*?\): (\S+)',m)[1].split(':'):seconds=seconds*60+float(part)
        metrics.append([key,round(seconds,2),rss])
head=T+'.R1.H2.R1.H'
roots={k:head+v for k,v in zip(['R7','R21','G7','G9','G11','G25','G33'],['1.R1.H1','1.R1.H2','2.R1.H1','2.R1.H2','3.R1.H1','3.R1.H2','4'])}
for tag,part in [('q1','2.R1.H1'),('q2','2.R1.H2'),('q3','3.R1.H1'),('q4','3.R1.H2')]:
    for group in ['G33','G25']:roots[group+tag]=roots[group]+'.R1.H'+part
seals={name:seal(t) for name,t in roots.items()}
seen=[];open_=[];coverage(T,seen,open_)
assert all(H(json.dumps(chain(p)).encode())==rows[p][-1] for p in seen if p in G['detached'])
assert len({r[0] for r in rows.values()})==len(rows)
scope={}
for t in holes:
    if t not in cases:continue
    q=plan([[t,2000]])
    scope[t]=[len(q),q[0]['dir'],q[0]['key']]
print('SCOPE_NEXT',json.dumps(scope,separators=(',',':')))
print('COVERAGE',json.dumps({k:[v['nodes'],len(v['holes'])] for k,v in seals.items()}))
print('PROGRESS',json.dumps(dict(archive=baseline['audit'],root=seal(T),groups=seals,detached=sorted(set(rows)-set(seen)),newMetrics=metrics,totalAcceptedSeconds=round(sum(x[1] for x in metrics),2),peakKiB=max([x[2] for x in metrics] or [0])),separators=(',',':')))
if (D/'lanes.json').exists():
    for k,selection in J(D/'lanes.json').items():
        if all(t in holes and t in cases for t,n in selection):
            q=plan(selection)
            print('SCOPE',k,len(q),H(json.dumps(q).encode()))
            print('PLAN32 frozen')
