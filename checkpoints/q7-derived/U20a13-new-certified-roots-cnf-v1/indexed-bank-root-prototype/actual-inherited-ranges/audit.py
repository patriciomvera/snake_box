import pathlib as P,hashlib,json,zipfile,re,subprocess,sys
base=P.Path(__file__).resolve().parent.parent
q=P.Path(__file__).resolve().parent;pkg=base/'inherited-range-terminals-dormant/pkg'
m=json.loads((pkg/'PILOT-SCOPE.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
jobs={'inherited_1':162087942992,'inherited_2':162087942801,'inherited_3':162087942823,'inherited_4':162087942309}
for arg in sys.argv[1:]:
 key,aid,digest=arg.split(':');c=m['cases'][key];d=q/key;d.mkdir(exist_ok=True)
 z=P.Path('/workspace/scratch/756ef7190fc4/u13-source-delivery')/f'u13-{key}-52400657679-raw.zip'
 assert sha(z.read_bytes())==digest
 with zipfile.ZipFile(z) as f:
  assert f.testzip() is None
  assert f.read('u13-lean-run/keys.txt').decode().strip()==key
  for n in f.namelist():
   p=f'u13-lean-run/receipts/{key}/'
   if n.startswith(p):
    x=d/n[len(p):];x.parent.mkdir(parents=True,exist_ok=True);x.write_bytes(f.read(n))
 subprocess.run(['sha256sum','--quiet','-c','checked.sha256'],cwd=d,check=True)
 v=json.loads((d/'verdict.json').read_text());t=json.loads((d/'tests/lint.json').read_text());li=json.loads((d/'tests/lineage.json').read_text());a=json.loads((d/'tests/ancestors.json').read_text())
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and all(v.get(k)==t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
 assert v['file']==c['file'] and v['theorem']=='OMA.solution' and not v.get('hypotheses') and li['rev']==m['checker'] and not li['present'] and li['sha256']==c['sha256']==sha((pkg/c['file']).read_bytes())
 axes=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1];assert set(re.split(r',\s*',axes))<={'propext','Classical.choice','Quot.sound'}
 anc=re.findall(r'^Proposed ancestor (\S+) ([0-9a-f]{64})$',(d/'lint.log').read_text(),re.M);assert anc==[(P.Path(x).name,sha((pkg/x).read_bytes())) for x in c['inputs']] and a['ok'] and len(a['checked'])==21
 timing=re.search(r'lean=([0-9.]+).*total=([0-9.]+)',(d/'check.log').read_text());rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',(d/'metrics.txt').read_text())
 s=dict(status='ACTUAL ACCEPTED exact inherited range terminal',key=key,run=52400657679,job=jobs[key],artifact=int(aid),artifactSHA=digest,checker=m['checker'],sourceRef='430dae99925f1b1a4bbbf0ff2a982aaaeeaf1968',sourceSHA=c['sha256'],target=c['target'],orderedAncestors=anc,guard=True,axes=re.split(r',\s*',axes),verdictSHA=sha((d/'verdict.json').read_bytes()),seconds=float(timing[2]),leanSeconds=float(timing[1]),rssKiB=int(rss[1]),raw={str(f.relative_to(d)):sha(f.read_bytes()) for f in d.rglob('*') if f.is_file()})
 (d/'ACTUAL.json').write_text(json.dumps(s,indent=2)+'\n')
 print(key,s['verdictSHA'],s['seconds'],s['leanSeconds'],s['rssKiB'])
