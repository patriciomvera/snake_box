from pathlib import Path
import hashlib,json,zipfile,collections,re,gzip,base64,sys,io
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_bytes())
D=Path('checkpoints/q7-derived/c6-triangle-whole/')
B=Path('base')/D
A=Path('ledger/checkpoints/q7-derived/acceptance-ledger')
T=J(B/'CLOSURE-MAP.json')['exact_original_target']
C='26b4f6bc54ca49aa93a9f51111849daac01d9519'
rows={}; bad=[]; duplicates=[]
def accept(raw,ref):
    if 'verdict.json' not in raw:return
    v=json.loads(raw['verdict.json'])
    p=v['problem']
    if not p.startswith(T) or not v.get('ok'):return
    try:
        assert v['verdict']=='accepted' and 'OMA guard: ok' in v['log'],'guard'
        m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]+)\]',v['log'])
        assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'},'axes'
        hashes=dict((f,h) for h,f in (x.split() for x in raw['checked.sha256'].decode().splitlines()))
        for f in ['verdict.json','lint.log','tests/lint.json','tests/lineage.json','tests/ancestors.json']:
            assert H(raw[f])==hashes[f],f
        l=json.loads(raw['tests/lineage.json']);a=json.loads(raw['tests/ancestors.json']);n=json.loads(raw['tests/lint.json'])
        assert a['ok'] and not l['present'] and l['rev']==C,'base'
        assert n['ok'] and all(v.get(k)==n.get(k) for k in ['file','type','imports','theorem','target','prerequisite','hypotheses','polarity']),'lint'
        parent,slot=(p.rsplit('.R',1)[0] if v['type']=='reduction' else p).rsplit('.H',1)
        assert v['target']=='OMA.R_'+parent.replace('.','_')+'.H'+slot and v['file'].split('/')[-1]==p+'.lean','target'
        pairs=re.findall(r'Proposed ancestor (\S+) ([a-f0-9]{64})',raw['lint.log'].decode())
        assert pairs and pairs[-1][0]==parent+'.lean' and all(p.startswith(k[:-5]+'.H') for k,h in pairs),'ancestors'
        key=[l['sha256'],H(raw['verdict.json']),len(v.get('hypotheses') or []),pairs,str(ref)]
        if p in rows:
            assert rows[p][:4]==key[:4], 'conflict'
            duplicates.append(p)
        else:rows[p]=key
    except Exception as e:bad.append([str(ref),p[len(T):],str(e)])
def folder(f):
    accept({str(x.relative_to(f)):x.read_bytes() for x in f.rglob('*') if x.is_file()},f)
for f in [B,Path('origin32')/D,A]:
    for p in sorted(f.rglob('verdict.json')):
        if 'rejected-' not in str(p) and (p.parent/'checked.sha256').exists():folder(p.parent)
for p in sorted(A.rglob('*.zip')):
    with zipfile.ZipFile(p) as z:
        for name in z.namelist():
            if name.endswith('verdict.json'):
                prefix=name[:-12]
                accept({k[len(prefix):]:z.read(k) for k in z.namelist() if k.startswith(prefix)},str(p)+':'+prefix)
h=J(Path('historic/checkpoints/q7-derived/acceptance-ledger/g25-upper-half-historic-52381496368/EXACT-ACTUAL-UPPER-HALF.json'))
accept({k:v.encode() for k,v in h['raw'].items()},'historic')
print('SUMMARY',len(rows),len(duplicates),len(bad),collections.Counter(x[-1] for x in bad).most_common(12),bad[:3])
sources={}
for p in B.rglob('*.lean'):
    if p.stem.startswith(T) or p.parent.name=='parents':sources[H(p.read_bytes())]=str(p.relative_to(B))
print('SOURCES',len(sources),sum(x[0] in sources for x in rows.values()))
print('NOSRC',[(p[len(T):],x[-1]) for p,x in rows.items() if x[0] not in sources][:5])
pins={Path(x['path']).stem:x['sha256'] for x in J(B/'CLOSURE-MAP.json')['proposed_ancestors']}
holes=[];seen=[];wrong=[]
def visit(p):
    opts=[x for x in [p,p+'.R1',p+'.R2',p+'.R3',p+'.R4'] if x in rows]
    if not opts:holes.append(p);return
    assert len(opts)==1,opts
    k=opts[0];v=rows[k];seen.append(k)
    if [(a+'.lean',h) for a,h in pins.items() if k.startswith(a+'.H')]!=v[3]:wrong.append(k)
    pins[k]=v[0]
    for n in range(v[2]):visit(k+'.H'+str(n+1))
visit(T)
print('TREE',len(seen),len(holes),len(wrong),len(set(rows)-set(seen)),wrong[:1])
print('HOLES',json.dumps([x[len(T):] for x in holes][:80]))
for key in ['G9-whole-donor394-closure.json','G33-upper2-whole73-closure.json']:
    doc=J(B/key)
    print('SEAL',key,sum(p in rows and rows[p][:3]==[v['source_sha256'],v['verdict_sha256'],v['subgoals']] for p,v in doc['nodes'].items()))
for p in sorted(B.glob('G*/cases.json')):
    if p.parent.name.startswith(('G25','G33')):
        cases=J(p);q=[(k,x['target']) for k,x in cases.items() if x['target'] in holes]
        if q:print('READY',p.parent.name,len(q),[k for k,t in q][:15])

assert not bad and not wrong and all(x[0] in sources for x in rows.values())
for t,v in rows.items():
    for f,h in v[3]:
        assert h in sources and Path(sources[h]).name==f,(t,f,h)
        if f[:-5] in pins:assert h==pins[f[:-5]]
    assert Path(sources[v[0]]).stem==t
for key in ['G9-whole-donor394-closure.json','G33-upper2-whole73-closure.json']:
    doc=J(B/key)
    assert all(rows[t][:3]==[v['source_sha256'],v['verdict_sha256'],v['subgoals']] for t,v in doc['nodes'].items())
def emit(label,data):
    b=json.dumps(data,separators=(',',':')).encode()
    z=base64.b64encode(gzip.compress(b,mtime=0)).decode()
    print('DIGEST',label,H(b),len(z))
    for j in range(0,len(z),3000):print('DATA_'+label,z[j:j+3000])
denied=[J(p)['sha256'] for p in B.glob('rejected-*/tests/lineage.json')]
index={p:[*v[:3],v[4],sources[v[0]],H(json.dumps(v[3]).encode())] for p,v in rows.items()}
emit('GRAPH',dict(rev=C,root=T,rows=index,holes=holes,parents=J(B/'PARENTS.json'),denied=denied,detached=sorted(set(rows)-set(seen))))
cs={}
for p in sorted(B.glob('G*/cases.json')):
    if not (p.parent.name.startswith(('G25','G33')) and p.parent.name.endswith('handoff')):continue
    for k,v in J(p).items():
        if v['sha256'] in denied or v['target'] in pins:continue
        inputs=list(zip(v['inputs'],v['ordered_proposed_ancestor_sha256'],strict=True))
        for f,h in inputs+[(v['file'],v['sha256'])]:
            assert H((p.parent/f).read_bytes())==h,(k,f,h)
        f=v['file']
        assert Path(f).stem.startswith(v['target'])
        if Path(f).stem in rows:assert rows[Path(f).stem][0]==v['sha256'];continue
        assert all(h==pins.get(Path(f).stem,h) for f,h in inputs)
        assert v['target'] not in cs or cs[v['target']][2]==v['sha256']
        cs[v['target']]=[p.parent.name,k,v['sha256'],Path(f).stem,v['subgoals'],[h for f,h in inputs],v['bytes']]
print('STATS',len(cs))
expect={}
for t,v in cs.items():
    for h in v[5]:
        if h in pins.values() or any(x[2]==h for x in cs.values()):continue
        expect[h]=sources[h]
print('NEED',expect)
emit('CAND',cs)
