"""Offline size gate. No private source or certificate is written to the output."""
import csv, hashlib, json, re, sys, zipfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def stream(f):
 h=hashlib.sha256()
 for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
 return h.hexdigest()
n,inv,c2,kit=map(Path,sys.argv[1:])
d=n/'branches'
pr=n/'private-review'
manifest=dict((f.removeprefix('./'),h) for h,f in (l.split('  ') for l in (pr/'SHA256SUMS').read_text().splitlines()))
priv={r['key']:r for r in csv.DictReader((pr/'index.tsv').open(),delimiter='\t')}
rows={r['key']:r for r in json.loads((kit/'q7-derived/obligations.json').read_text())['rows']}
with c2.open('rb') as f:assert stream(f)=='73ad785a0de03098439858fbf430b1b9d02bbe5de1743808bc9822c44efa8268'
m=json.loads(zipfile.ZipFile(inv).read('lower.json'))
Z={'c2':zipfile.ZipFile(c2),'lower':zipfile.ZipFile(d/'Q7-lower-sources.zip'),'extra':zipfile.ZipFile(d/'Q7-lower-C3-supplement.zip')}
out={}
def check(key,info):
 r=rows[key];a=priv[key]
 assert sha((kit/'q7-twenty'/r['parent_file']).read_bytes())==r['parent_sha256']
 assert sha(r['expression'].encode())==r['sha256'] and r['representative']==key
 b=(pr/a['log']).read_bytes()
 assert sha(b)==manifest[a['log']]
 assert "'"+a['lemma']+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in ' '.join(b.decode().split()) and 'OMA guard: ok' in b.decode()
 out[key]=dict(target=r['lean_target'],statement_sha256=r['sha256'],application=a['lemma'],local_log_sha256=sha(b),**info)
def lower(roots):
 seen=set();size=0;count=0;h=hashlib.sha256()
 def visit(k):
  nonlocal size,count
  if k in seen or k in ('Lean','Std'):return
  seen.add(k);p,digest,imports=m[k]
  for i in imports:visit(i)
  z,f=p.split('/',1);s=Z[z].read(f)
  assert sha(s)==digest,k
  # A mechanical splice measurement only. Deliberately omit the cap from the
  # C3/C4 comparison so that it does not explain their entire excess.
  s=re.sub(rb'(?m)^(?:import |#|--|set_option ).*$',b'',s)
  s=re.sub(rb'(?m)^\s*\n',b'',s)
  h.update(s);size+=len(s);count+=s.count(b'decide +kernel')
 seen.add('Q6TwoComponents')
 for k in roots:visit(k)
 return dict(roots=roots,modules=len(seen)-1,body_bytes=size,body_sha256=h.hexdigest(),kernel_decisions=count)
check('C2.H2.H4',lower(['Center24FinalBridge','Center24CompleteLink']))
for i in '234':check('C3.H1.H'+i,lower(['Complete348']))
for i in '12':check('C4.H2.H'+i,lower(['Four']))
for i,roots in [('3',['LowClosed','Rank09Closed','Rank10Closed','Rank11Closed']),('4',['Rank12Closed'])]:
 key='C3.H2.H'+i
 b=(kit/'q7-terminal/proofs'/(rows[key]['id']+'.lean')).read_bytes()
 assert len(b)<=524288 and rows[key]['lean_target'].encode() in b
 check(key,dict(roots=roots,candidate_bytes=len(b),candidate_sha256=sha(b)))
u=zipfile.ZipFile(d/'Q7-upper-sources.zip')
banks={}
for a in sorted(u.infolist(),key=lambda a:a.filename):
 if a.filename.endswith(('/p.lrat','/p.lrat.gz')) and '/cert/' in a.filename:
  k=a.filename.split('/')[-2]
  if k.startswith(('ZH7','TB_')):continue
  with u.open(a) as f:banks[k]=dict(bytes=a.file_size,sha256=stream(f),file=a.filename)
def groups(key,ks,via=None):
 info=dict(groups=sorted(ks),stored_trace_bytes=sum(banks[k]['bytes'] for k in ks))
 if via:info.update(via=via)
 check(key,info)
for k,donors in [('5',['P127','P1221','P1231','Reach61','ZH5']),('6',['R7','R21'])]:
 prefix='C'+k
 for j in '12':
  groups(prefix+'.H1.H'+j,donors+[a for a in banks if a.startswith('P40' if k=='5' else 'G')])
 groups(prefix+'.H2.H1',donors)
 groups(prefix+'.H2.H2',donors,'reuse'+k)
for j in '12':groups('C7.H'+j+'.H2',[k for k in banks if k.startswith(('U','V'))])
assert len(out)==18
print(json.dumps(dict(rows=out,trace_inputs=banks),indent=2,sort_keys=True))
