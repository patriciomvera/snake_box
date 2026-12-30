"""Rebuild the exact donor frontier from pinned receipts with the prior p000–031 seals as boundaries."""
import runpy,sys,json
from pathlib import Path
D=Path(__file__).resolve().parent
v=runpy.run_path(str(D/'verify-warm.py'))
J,H,get,verify,rows=(v[k] for k in ['J','H','get','verify','prior'])
check=json.loads(get('0563cad77edfcc8072704ddfb84ba4643bef7f34','checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-EXACT-FINAL-CLOSURE-CHECKLIST.json'))
def verify_pin(ref,path,pin):
    b=get(ref,path)
    assert H(b)==pin
    receipt=json.loads(b)
    verify(receipt)
    return receipt
def add(receipt,source):
    t=receipt['problem']
    assert t not in rows
    rows[t]=[None,source,None,None,len(receipt.get('hypotheses') or [])]
for x in v['pinned'][4:6]:
    pin=next(q for q in x['rawPins'] if q['kind']=='verdict')
    add(verify_pin(pin['ref'],pin['path'],x['verdictSHA']),x['sourceSHA256'])
for x in J('R21-PRIOR.json').values():
    add(json.loads(x['files']['verdict.json']),x['pin']['source_sha256'])
report={'status':'OPEN','acceptedBoundary':'p000–031 sealed earlier for both donors. Internal first-eighth proofs not replayed here.','donors':{},'newReceipts':len(v['new'])}
for x in check['donors']:
    d=x['group']
    root=verify_pin(x['ref'],x['path'],x['sha256'])
    assert root['file']==x['file'] and len(root['hypotheses'])==3
    physical=x['physical_H1']
    h1=verify_pin(physical['ref'],physical['path']+'/verdict.json',physical['sha256'])
    assert h1['problem']==root['problem']+'.H1'
    boundary=root['problem']+'.H2.R1.H1.R1.H1'
    if d=='R7':
        old=json.loads(get('0df9a452b13e63660102d83707dca4a2f4042739','checkpoints/q7-derived/acceptance-ledger/r7-first32-composition/R7-FIRST32-WHOLE237.json'))
        assert old['target']==boundary and old['missing']==[] and old['nodes']==237
        boundarysha=old['rootSHA']
    else:
        r=verify_pin('5a92c5197f7237b4da465408efaf724aec7c98a3','checkpoints/q7-derived/c6-r21-chron-complementary-ancestors-actual/r21_complementary_ancestor_03/verdict.json','3cc7cf3934cf86a92ad1c688a8703483c50e9af145993af78bf940b81cbfc402')
        assert r['problem']==boundary+'.R1'
        boundarysha='499fbe8065274102fb6445600e26741ca6b82daf55773d1a28dcdc75ad4ed693'
    anchors={x['root']:x for x in v['ranges'] if x['donor']==d}
    passed=[];holes=[];entered=[];closed=[]
    def walk(t):
        if t==boundary:
            passed.append(t)
            return
        if t in anchors:entered.append(t)
        candidate=t if t in rows else t+'.R1'
        if candidate not in rows:
            holes.append(t)
            return
        assert candidate not in passed
        passed.append(candidate)
        for i in range(1,rows[candidate][-1]+1):walk(candidate+'.H'+str(i))
    for i in (2,3):walk(root['problem']+'.H'+str(i))
    assert boundary in passed and sorted(entered)==sorted(anchors)
    assert sorted(holes)==sorted(t for r in anchors.values() for t in r['missing'])
    for r in anchors.values():
        if not r['missing']:closed.append([r['lo'],r['hi']])
    groups=[dict(lo=r['lo'],hi=r['hi'],root=r['root'],missing=r['missing'])for r in anchors.values()]
    report['donors'][d]=dict(root=root['problem'],physicalH1=h1['problem'],first32=boundary,first32Source=boundarysha,missingCount=len(holes),completeRanges=closed,cohorts=groups)
    print('DONOR_FRONTIER',d,len(holes),closed)
print('FRONTIER_JSON',json.dumps(report,separators=(',',':'),ensure_ascii=True))
if len(sys.argv)==2:Path(sys.argv[1]).write_text(json.dumps(report,indent=2)+'\n')
