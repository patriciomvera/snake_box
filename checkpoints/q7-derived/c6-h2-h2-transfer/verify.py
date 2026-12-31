"""Recheck archive integrity and report exact residual. No Lean replay."""
import pathlib,hashlib,json,base64,tarfile,io,gzip,re,sys
D=pathlib.Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
B=lambda s:base64.b64decode(s,validate=True)
root='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2'
result={}
for file in sys.argv[1:]:
    rec=json.loads((D/'evidence'/file).read_bytes())
    key=rec['label']
    assert key in ['transport','route'] and key not in result
    with tarfile.open(fileobj=io.BytesIO(B(rec['archiveTarGzipBase64'])),mode='r:gz') as tf:
        blobs={m.name:tf.extractfile(m).read() for m in tf.getmembers() if m.isfile()}
    folder='evidence/'+key+'/'
    raw=gzip.decompress(B(rec['verdictGzipBase64']))
    assert raw==blobs[folder+'verdict.json']
    for line in blobs[folder+'checked.sha256'].decode().splitlines():
        pin,name=line.split()
        assert H(blobs[folder+name])==pin
    v=json.loads(raw)
    assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
    matches=re.findall(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
    assert len(matches)==1 and set(re.split(r',\s*',matches[0]))<={'propext','Classical.choice','Quot.sound'}
    label=0 if key=='transport' else 1
    name,digest,nbytes=rec['sourcePins'][label]
    src=(D/name).read_bytes()
    assert H(src)==digest and len(src)==int(nbytes)
    assert v['file']==name and v['problem']==root+['.R1','.R1.H2'][label]
    assert len(v.get('hypotheses') or [])==[2,0][label]
    lint=json.loads(blobs[folder+'tests/lint.json'])
    current=json.loads(blobs['evidence/'+pathlib.Path(name).name+'.json'])
    for obj in [lint,current]:
        assert obj['ok']
        assert all(v.get(x)==obj.get(x) for x in ['theorem','type','target','file','polarity','imports','prerequisite','hypotheses'])
    lineage=json.loads(blobs[folder+'tests/lineage.json'])
    assert lineage['sha256']==digest and not lineage['present'] and lineage['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
    assert json.loads(blobs[folder+'tests/ancestors.json'])['ok']
    assert b'only Mathlib imports' in blobs['evidence/control.json']
    time=blobs['evidence/'+key+'.time'].decode()
    wall=re.search(r'Elapsed .*?\): (\S+)',time)[1]
    rss=int(re.search(r'Maximum resident set size .*?: (\d+)',time)[1])
    result[key]=dict(run=rec['run'],job=rec['job'],file=name,bytes=len(src),source=digest,verdict=H(raw),target=v['target'],theorem=v['theorem'],axioms=matches[0],clientWall=wall,clientPeakKiB=rss)
    if key=='route':
        assert rec['sourcePins'][0][1]==result['transport']['source']
print('TRANSFER_AUDIT',json.dumps(dict(verified=result,remaining=root+'.R1.H1',closed=False)))
