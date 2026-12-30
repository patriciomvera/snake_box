"""Verify all planned shared-bank scopes and isolate the remaining maps by exact target."""
import runpy,sys,json,base64,gzip,re
from pathlib import Path
D=Path(__file__).resolve().parent
dest=Path(sys.argv[1]) if len(sys.argv)==2 else None
sys.argv=sys.argv[:1]
state=runpy.run_path(str(D/'donor-frontier.py'))
report=state['report']
sets=state['J']('WARM-SETS.json')
totals={}
for p in sorted((D/'warm-receipts').glob('*.json')):
    x=json.loads(p.read_bytes())
    group=x['group']
    assert group not in totals and x['status']=='success'
    assert [row[0] for row in x['raw']]==[row[0] for row in sets[group]['items']]
    times=[];peaks=[]
    for k,pin,payload in x['raw']:
        f=json.loads(gzip.decompress(base64.b64decode(payload)))
        met=f['metrics.txt']
        t=next(l for l in met.splitlines() if 'Elapsed (wall clock)' in l).split()[-1]
        seconds=0
        for part in t.split(':'):seconds=60*seconds+float(part)
        times.append(seconds)
        peaks.append(int(re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',met)[1]))
    totals[group]=dict(run=x['run'],job=x['job'],count=len(x['raw']),checkerSeconds=round(sum(times),2),longestSeconds=max(times),peakRSSKiB=max(peaks))
assert set(totals)==set(sets)
assert sum(q['count'] for q in totals.values())==report['newReceipts']
report['warmSets']=totals
report['totalCheckerSeconds']=round(sum(x['checkerSeconds'] for x in totals.values()),2)
report['peakRSSKiB']=max(x['peakRSSKiB'] for x in totals.values())
for d,r in report['donors'].items():
    holes=[x for p in r['cohorts'] for x in p['missing']]
    assert len(set(holes))==len(holes)==r['missingCount']
    assert all(re.search(r'\.H3\.R1\.H[1-4]$',x) for x in holes)
    r['remainingType']='H3.R1 final maps only'
    r['remainingCohorts']=sum(bool(p['missing']) for p in r['cohorts'])
    r['checkerSeconds']=round(sum(x['checkerSeconds'] for k,x in totals.items() if k.startswith(d+'p')),2)
print('WARM_SUMMARY',len(totals),report['totalCheckerSeconds'],report['peakRSSKiB'])
print('COMPLETE_REPORT',json.dumps(report,separators=(',',':'),ensure_ascii=True))
if dest:dest.write_text(json.dumps(report,indent=2)+'\n')
