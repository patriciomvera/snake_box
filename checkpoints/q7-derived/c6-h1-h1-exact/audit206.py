"""Reconcile G7 D6 receipts against the immutable 187 frontier and plan 200."""
import runpy,contextlib,io,pathlib
with contextlib.redirect_stdout(io.StringIO()):
    state204=runpy.run_path(str(pathlib.Path(__file__).with_name('audit-ptr-174.py')))
globals().update({k:v for k,v in state204.items() if not k.startswith('__')})
prev=J(D/'FRONTIER-187.json')
assert prev['root']==seal(T)
for donor in ['G7','G11','G9','G25','G33']:
    assert prev['donors'][donor]==seal(roots[donor])
rawfile='G7-D6-203-RECEIPTS.json'
session=J(D/rawfile)
claims={x['code']:x for x in J(D/'G7-D6-200.json')['claims']}
add=[]
jobs=[(rawfile,session)]
childfile='G7-D6-206-RECEIPTS.json'
if (D/childfile).exists():jobs.append((childfile,J(D/childfile)))
for name204,job204,item in [(name204,j,x) for name204,j in jobs for x in j['raw']]:
    k=item['code']
    assert k==['','L','R'][len(add)]
    spec=claims[k]
    b=base64.b64decode(item['gzip'],validate=True)
    assert H(b)==item['sha256']
    rec=json.loads(gzip.decompress(b))
    for fname in ('lineage.json','verdict.json','metrics.txt','lint.json','check.log','lint.log'):
        assert H(rec[fname].encode())+'  '+fname in rec['checked.sha256'].splitlines()
    v=json.loads(rec['verdict.json'])
    verify(v)
    l=json.loads(rec['lint.json'])
    assert l['ok'] and all(v.get(a)==l.get(a) for a in ['target','file','theorem','type','imports','prerequisite','hypotheses','polarity'])
    print('AUDITED',k or 'parent',v['verdict'],v['log'].split('depends on axioms:')[-1].replace(chr(10),' '),rec['check.log'][-180:].strip())
    p=v['problem']
    specq=json.loads(rec['lineage.json'])
    assert specq['sha256']==spec['sha'] and specq['bytes']==spec['bytes']
    assert v['file']==specq['file']=='reductions/'+p+'.lean'
    assert p==spec['file'] and p.endswith('.R1') and len(v['hypotheses'])==specq['arity']==spec['arity']==2
    assert p not in known and spec['sha'] not in known.values()
    assert [h for _,h in specq['inputs']]==spec['inputs']
    assert [(Path(f).name,h) for f,h in specq['inputs']]==chain(p)
    assert v['prerequisite']==clean(specq['inputs'][-1][0])
    assert p[:-3] in seal(T)['holes']
    known[p]=spec['sha']
    rows[p]=[spec['sha'],H(rec['verdict.json'].encode()),2,name204]
    add.append([p,*rows[p],job204['source'],job204['run'],item['sha256']])
assert 1<=len(add)<=3
assert seal(T)['nodes']==prev['root']['nodes']+len(add)
assert len(seal(roots['G7'])['holes'])==6+len(add)
assert seal(roots['G11'])==prev['donors']['G11']
prev.update(root=seal(T),snapshot=jobs[-1][1]['source'],previous='7b28eb5e2a1bd6807867fe10a2b6ed87515075fc',additionalReceipts=prev['additionalReceipts']+add,sessions200=[j['run'] for _,j in jobs])
prev['donors']['G7']=seal(roots['G7'])
for key in ('auditRun','auditScript'):prev.pop(key,None)
print('RECONCILED',len(add),prev['root']['digest'],prev['donors']['G7']['digest'])
out=json.dumps(dict(root=prev["root"],G7=prev["donors"]["G7"],add=add,sessions200=prev["sessions200"],snapshot=prev["snapshot"]),ensure_ascii=True,separators=(',',':'))
for idx in range(0,len(out),1500):
 print('FRONT204',idx,json.dumps(out[idx:idx+1500]))
