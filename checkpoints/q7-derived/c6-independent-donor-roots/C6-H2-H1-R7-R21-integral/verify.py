"""Audit existing raw receipts. Does not execute any Lean or solver commands."""
from pathlib import Path
import json, hashlib, gzip, base64, re, urllib.request
D=Path(__file__).resolve().parent
read=lambda n:json.loads((D/n).read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
index=read('VERDICT-INDEX.json')['records']
frontier=read('FRONTIER.json')
rows={}
def check(artifact,files):
    verdict=json.loads(files['verdict.json'])
    lint=json.loads(files['tests/lint.json'])
    lineage=json.loads(files['tests/lineage.json'])
    assert verdict['verdict']=='accepted' and verdict['ok'] and lint['ok']
    assert 'OMA guard: ok' in verdict['log']
    axioms=re.search(re.escape("'"+verdict['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',verdict['log'])
    assert axioms and not set(re.split(r',\s*',axioms[1].strip()))-{'','propext','Classical.choice','Quot.sound'}
    for k in ('file','type','target','theorem','imports','hypotheses','prerequisite'):
        assert lint.get(k)==verdict.get(k)
    def h(k):
        d=sha(files[k].encode())
        assert d+'  '+k in files['checked.sha256'].splitlines(),(k,d)
        return d
    for k in ['tests/lint.json','tests/identifier']:h(k)
    t=files['tests/identifier'].strip()
    assert t==verdict['problem'] and t not in rows
    assert verdict['file']==files.get('tests/candidate',verdict['file']).strip()
    arity=len(verdict.get('hypotheses') or [])
    assert verdict['file']==('reductions/' if arity else 'proofs/')+t+'.lean'
    rows[t]=[artifact,lineage['sha256'],h('verdict.json'),h('tests/lineage.json'),arity]
for n,item in read('ACTIONS-RAW.json')['sources'].items():
    z=base64.b64decode(item['payload'],validate=True)
    assert sha(z)==item['sha']
    data=json.loads(gzip.decompress(z))
    assert len(data)==item['count']
    for path,files in data:check(n,files)
for job,item in read('HF-RAW.json').items():check(job,item['files'])
assert len(rows)==len(index)==934
for n,key,t,s,v,l,a,kind in index:assert rows[t]==[n,s,v,l,a]
print('Exact unique raw receipts',len(rows))
def visit(goal,seen,holes):
    t=goal if goal in rows else goal+'.R1'
    if t not in rows:
        holes.append(goal)
        return
    assert t not in seen
    seen.append(t)
    for i in range(1,rows[t][-1]+1):visit(t+'.H'+str(i),seen,holes)
for donor,total in frontier['opsBeforePartialReceipts'].items():
    ranges=[r for r in frontier['cohorts'] if r['d']==donor]
    assert [i for r in ranges for i in range(r['lo'],r['hi']+1)]==list(range(32,256))
    # Seven eighths each contribute k-1 internal pivots. Seven further pivots connect them to the first eighth.
    assert sum(r['ops'] for r in ranges)+(len(ranges)-7)+7==total
    for r in ranges:
        seen=[];holes=[]
        visit(r['root'],seen,holes)
        assert holes==r['holes'] and len(seen)==r['used']
        if not holes:print('Complete target tree',donor,r['lo'],r['hi'],len(seen))
assert sum(frontier['opsBeforePartialReceipts'].values())==10466706
def get(ref,path):
    url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path
    return urllib.request.urlopen(url,timeout=60).read()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
r=next(x for x in frontier['cohorts'] if x['d']=='R7' and x['lo']==248)
b=get(r['ref'],r['path'])
assert blob(b)==r['blob']
cases=json.loads(b)['cases']
prefix='checkpoints/q7-derived/c6-independent-donor-roots/'
patch=json.loads(get(frontier['overlay'],prefix+'R7-R21-shared-ext-parentheses-v2/R7-p248-255/PATCH-MANIFEST.json'))
overlay={x['file']:x for x in patch['cases'].values()}
assert len(overlay)==4
gate=json.loads(get(frontier['gate'],prefix+'R7-p056-whole-H3-v6c-provider-stage/ANCESTOR-GATE.json'))
base=[x['sourceSHA256'] for x in gate['rows'][:4]]
assert all(x['guard'] and x['verdict']=='accepted' for x in gate['rows'][:4])
seen=[];holes=[]
visit(r['root'],seen,holes)
assert len(seen)==36 and not holes
files={x['file']:x for x in cases.values()}
for t in seen:
    artifact,s,v,l,a=rows[t]
    f=('reductions/' if a else 'proofs/')+t+'.lean'
    x=files[f]
    assert x['subgoals']==a
    parents=x['orderedInputs']
    ordered=[y['sha256'] for y in parents]
    assert ordered[:4]==base
    for y in parents[4:]:
        pt=y['path'].split('/')[-1][:-5]
        assert rows[pt][1]==y['sha256'] and t.startswith(pt+'.H')
    if f in overlay:
        p=overlay[f]
        assert p['terminal_only'] and p['inverse_exact'] and not a
        assert ordered==p['ordered_source_ancestor_SHA256']
        assert x['sha256']==p['oldSHA256'] and s==p['newSHA256']
    else:assert s==x['sha256']
print('R7 p248-255 subtree checked against immutable handoff, overlay and accepted ancestor pins')
print('Donors and original open')

import tarfile,io
for name,physical in [('P056-V6C-GUARD-STOP.json',13),('P056-V7-H1-GUARD-STOP.json',14)]:
    item=read(name)
    b=base64.b64decode(item['tarGzipBase64'],validate=True)
    header=next(l for l in item['logMarkers'] if l.startswith('Q7_C6_HF_BUNDLE')).split()
    assert sha(b)==header[3] and len(b)==int(header[2]) and header[-1]=='137'
    with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as tar:
        files={n:tar.extractfile(n).read() for n in tar.getnames()}
    assert 'verdict.json' not in files
    for line in files['checked.sha256'].decode().splitlines():
        pin,path=line.split('  ')
        assert sha(files[path])==pin
    assert len(json.loads(files['ancestors.json'])['checked'])==physical
    diagnostics=[json.loads(l.split(' ',1)[1]) for l in files['check.log'].decode().splitlines() if l.startswith('Q7_NATIVE_DIAGNOSTIC ')]
    assert diagnostics==item['diagnostic']
    stop=diagnostics[-2]
    assert stop['event']=='stop' and stop['cgroupCurrentBytes']>27*2**30
    assert diagnostics[-1]['memoryEvents']['oom_kill']==0
    print(name,'no verdict, guard stop',round(stop['time']-diagnostics[0]['time'],2),'seconds',stop['cgroupPeakBytes'],'cgroup peak bytes')
