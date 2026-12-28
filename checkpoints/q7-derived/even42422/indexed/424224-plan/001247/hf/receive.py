"""Reassemble complete public Q7 HF logs and fail closed on missing or duplicate receipts."""
import json,re,gzip,sys,base64,hashlib
from pathlib import Path
assert __debug__ and len(sys.argv)>1
pkg=Path(__file__).resolve().parent/'kit'
scope=json.load(open(pkg/'scope.json'));rows=scope['rows'];pin=scope['checker']
cases=json.load(open(pkg/'cases.json'))
sha=lambda b:hashlib.sha256(b).hexdigest()
receipts={}
for file in sys.argv[1:]:
 for line in Path(file).read_text().splitlines():
  if not re.match(r'^Q7_(LINEAGE|HF_(HASH|RECEIPT|ACCEPTED|UNVERIFIED)) even4_delivery424224421',line):continue
  tag,key,*args=line.split()
  if tag=='Q7_LINEAGE':
   assert key not in receipts
   receipts[key]=dict(lineage=args,f={})
  d=receipts[key]
  if tag=='Q7_HF_HASH':
   name,size,h=args;assert name not in d['f'];d['f'][name]=[int(size),h,[],None]
  if tag=='Q7_HF_RECEIPT':
   name,i,count,x=args;p=d['f'][name];assert int(i)==len(p[2])+1 and p[3] in (None,int(count))
   p[2].append(x);p[3]=int(count)
  if tag in ('Q7_HF_ACCEPTED','Q7_HF_UNVERIFIED'):
   assert 'status' not in d
   d['status']=tag[6:]
assert receipts
for key,d in receipts.items():
  k=key[14:];v=rows[k];h,*parents=d['lineage']
  assert h==v['source'] and parents==v['ancestors'] and d['status']=='ACCEPTED'
  b={}
  for f,(n,checksum,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==checksum
  assert len(b)==8 and {p:h for h,p in (l.split() for l in b['checked.sha256'].decode().splitlines())}=={p:sha(z) for p,z in b.items() if p!='checked.sha256'}
  y=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
  assert y['file']==v['file'] and y['ok'] and not y.get('errors') and y['verdict']=='accepted'
  assert y['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]
  assert len(y.get('hypotheses') or [])==len(v['children'])
  assert lint['ok'] and all(y.get(z)==lint.get(z) for z in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  anc=json.loads(b['tests/ancestors.json']);lin=json.loads(b['tests/lineage.json'])
  assert anc['ok'] and len(anc['checked'])==4+len(parents) and lin['rev']==pin and lin['sha256']==h
  assert b'Client exit 0' in b['check.log'] and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
  m=re.search(re.escape("'"+y['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',y['log'])
  assert m and set(re.split(r',\s*',m[1]))<={'propext','Classical.choice','Quot.sound'}
  assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
  assert [l.split()[2:]for l in b['lint.log'].decode().splitlines() if l.startswith('Proposed ancestor ')]==[[Path(p).name,h]for p,h in zip(cases[key]['inputs'],parents,strict=True)]
  assert b'Q7_TIME ' in b['check.log']
print(json.dumps(receipts,separators=(',',':')))
