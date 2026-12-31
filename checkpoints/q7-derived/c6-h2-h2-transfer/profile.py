"""Estimate a direct tree copy only. Never authorizes or starts verification."""
import base64,gzip,hashlib,json,collections
from pathlib import Path
D=Path(__file__).resolve().parent
B=D.parent/'c6-independent-donor-roots/C6-H2-H1-R7-R21-integral'
H=lambda b:hashlib.sha256(b).hexdigest()
manifest=json.loads((B/'C6-H2-H1-ORIGINAL-30-SEAL.json').read_bytes())
raw=(B/manifest['frontier']['file']).read_bytes()
assert H(raw)==manifest['frontier']['sha256']
assert manifest['original']['closed']
assert manifest['original']['target']=='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1'
report={}
for d in ['R7','R21']:
    b=(B/(d+'-DONOR-SEAL.json')).read_bytes()
    assert H(b)==manifest['donors'][d]['sealSHA256']
    s=json.loads(b)
    rows=gzip.decompress(base64.b64decode(s['rows'],validate=True))
    assert H(rows)==s['digest']==manifest['donors'][d]['digest'] and not s['holes']
    graph=json.loads(rows)
    assert len(graph)==s['nodeCount'] and all(t.startswith(manifest['original']['target']+'.R1.') for t,*_ in graph)
    arities=collections.Counter(row[-1] for row in graph)
    changes=[c for c in json.loads(raw)['changes'] if c['group'].startswith(d+'p')]
    assert len(changes)==len(set(c['group'] for c in changes))
    report[d]=dict(nodes=len(graph),arityCounts=dict(arities),historicalSubsetCount=sum(c['acceptedCheckerCount'] for c in changes),historicalSubsetSeconds=round(sum(c['wall'] for c in changes),2),maxSubsetRSSKiB=max(c['maxRSS_KiB'] for c in changes),excludedPrefix=s['first32AcceptedBoundary'])
print('PROFILE',json.dumps(dict(donors=report,additionalOriginalNodes=2,copyCountExcludingPrefixes=2+sum(v['nodes'] for v in report.values()),historicalSubsetHours=round(sum(v['historicalSubsetSeconds'] for v in report.values())/3600,3))))
