"""Audit this checkout's complete C4 even 424222 tree without executing Lean. Python 3.11+."""
from pathlib import Path
import json,hashlib,gzip,base64,re,subprocess,sys
assert __debug__
here=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
oldref='5ebcbcf387547f64d9e92dc2ada2778443b5b7b8'
def audit(rows,raw):
 counts={'registered':0,'recovered':0}
 ids=set()
 for k,v in sorted(rows.items()):
  assert k.startswith('424222') and v['accepted'] and v['closed']
  assert v['children']==sorted(c for c in rows if c[:-1]==k)==[k+str(t+1) for t in range(len(v['children']))]
  assert len(v['children']) in (0,2,3,4)
  if k!='424222':
   assert k[:-1] in rows and sha(bytes.fromhex(rows[k[:-1]]['ordered_chain']+v['source']))==v['ordered_chain'],k
  f=v.get('file',v['target'])
  assert f not in ids;ids.add(f)
  if 'receipt' in v:
   def git(ext):
    return subprocess.check_output(['git','show',oldref+':checkpoints/q7-derived/delivery17/even4_delivery'+k+'.'+ext+'.json'])
   z=git('receipt');t=git('verdict');q=json.loads(z);y=json.loads(t)
   assert sha(z)==v['receipt'] and sha(t)==q['verdict_sha256']==v['verdict']
   assert y['file']==f and y['verdict']=='accepted' and 'OMA guard: ok' in y['log'] and 'sorryAx' not in y['log']
   assert set(x.strip() for x in re.search(r'depends on axioms: \[([^\]]+)\]',y['log'])[1].split(','))<={'propext','Quot.sound','Classical.choice'}
   p=sorted(set(q['paths'])-{f},key=len)+[f];a=[q['paths'][x] for x in p];digest=a[0]
   for u in a[1:]:digest=sha(bytes.fromhex(digest+u))
   assert digest==v['ordered_chain'] and a[-1]==v['source']
   counts['registered']+=1
   continue
  d=raw(v['job'])['even4_delivery'+k]
  assert d['status']=='ACCEPTED';h,*parents=d['lineage'];assert h==v['source']
  digest=parents[0]
  for u in parents[1:]+[h]:digest=sha(bytes.fromhex(digest+u))
  assert digest==v['ordered_chain']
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

  assert sha(b['verdict.json'])==v['verdict']
  counts['recovered']+=1
 return counts
if __name__=='__main__':
 info=json.loads((here/'seal-246.json').read_bytes())
 data=(here/'joins5-verification/result.json').read_bytes()
 assert sha(data)==info['result_sha256']
 obj=json.loads(data);assert obj['checker']==pin and not obj['remaining'] and len(obj['rows'])==246
 def raw(job):return json.loads((here/info['receipts'][str(job)]).read_bytes())
 c=audit(obj['rows'],raw)
 assert c=={'registered':28,'recovered':218}
 print('424222 closed',c)
