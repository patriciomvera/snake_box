import pathlib as P,hashlib,json,zipfile,re,subprocess,sys
q=P.Path(__file__).resolve().parent;base=q.parent;pkg=base/'v7-packet-shard1-transport-retry/pkg';m=json.loads((pkg/'PILOT-SCOPE.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
jobs={'shard1':162156834715,'shard2':162124936445,'shard3':162124936447}
for arg in sys.argv[1:]:
 group,aid,digest=arg.split(':');keys=m['groups'][group];g=q/group;g.mkdir(exist_ok=False)
 z=P.Path('/workspace/scratch/756ef7190fc4/u13-source-delivery')/f'u13-v7-packets-{group}-52421058412-raw.zip';assert sha(z.read_bytes())==digest
 with zipfile.ZipFile(z) as f:
  assert f.testzip() is None and f.read('u13-lean-run/keys.txt').decode().splitlines()==keys
  for n in f.namelist():
   p='u13-lean-run/receipts/'
   if n.startswith(p):
    x=g/n[len(p):];x.parent.mkdir(parents=True,exist_ok=True);x.write_bytes(f.read(n))
 rows=[]
 for key in keys:
  d=g/key;c=m['cases'][key];subprocess.run(['sha256sum','--quiet','-c','checked.sha256'],cwd=d,check=True)
  v=json.loads((d/'verdict.json').read_text());t=json.loads((d/'tests/lint.json').read_text());li=json.loads((d/'tests/lineage.json').read_text());a=json.loads((d/'tests/ancestors.json').read_text())
  assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and all(v.get(k)==t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  assert v['file']==c['file'] and v['theorem']=='OMA.solution' and not v.get('hypotheses') and li['rev']==m['checker'] and not li['present'] and li['sha256']==c['sha256']==sha((pkg/c['file']).read_bytes())
  axes=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1];assert set(re.split(r',\s*',axes))<={'propext','Classical.choice','Quot.sound'}
  anc=re.findall(r'^Proposed ancestor (\S+) ([0-9a-f]{64})$',(d/'lint.log').read_text(),re.M);assert anc==[(P.Path(x).name,sha((pkg/x).read_bytes())) for x in c['inputs']] and a['ok'] and len(a['checked'])==4+len(anc)
  timing=re.search(r'lean=([0-9.]+).*total=([0-9.]+)',(d/'check.log').read_text());rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',(d/'metrics.txt').read_text())
  r=dict(key=key,sourceSHA=c['sha256'],target=c['target'],orderedAncestors=anc,guard=True,axes=re.split(r',\s*',axes),verdictSHA=sha((d/'verdict.json').read_bytes()),seconds=float(timing[2]),leanSeconds=float(timing[1]),rssKiB=int(rss[1]),raw={str(f.relative_to(d)):sha(f.read_bytes()) for f in d.rglob('*') if f.is_file()})
  rows.append(r);print(group,key,r['seconds'],r['leanSeconds'],len(anc))
 s=dict(status='ACTUAL ACCEPTED exact V7 bounded NEW-only packet group',group=group,run=52421058412,job=jobs[group],artifact=int(aid),artifactSHA=digest,checker=m['checker'],sourceRef='1f6a6aa6b15a59645f9431bd668b1118adc8615f',actual=len(rows),rows=rows,missing=[],duplicates=[])
 (g/'ACTUAL.json').write_text(json.dumps(s,indent=2)+'\n')
