from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('parent14312/kit'); dest=Path('spine/kit');oma=Path('spine/oma')
dest.mkdir(exist_ok=True)
pin=(source/'oma-main.txt').read_text().strip()
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(x):return json.dumps(x,sort_keys=True,separators=(',',':'))+'\n'
def link(a,b):
 b.parent.mkdir(parents=True,exist_ok=True)
 if b.exists(): assert a.read_bytes()==b.read_bytes()
 else: os.link(a,b)
assert sp.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
for line in (source/'oma-objects.txt').read_text().splitlines():
 _,h,f=line.split();assert sha((oma/f).read_bytes())==h


import re
exec(Path('spine/audit.py').read_text())
raw=json.load(open('spine/raw.json'))
seq=json.load(open('parent14312/status.json'))['ordered']
assert len(seq)==17
k='4242244';name='even4_delivery'+k
paths=[];chain=None
for i,row in enumerate(seq):
 p=row['file'];h=sha((source/p).read_bytes())
 chain=h if chain is None else sha(bytes.fromhex(chain+h))
 assert row['chain']==chain and row['source']==h
 t=Path(p).name[:-8];assert p.endswith('.R1.lean')
 n=len(re.findall(r'^def H\d+ : Prop',(source/p).read_text(),re.M))
 assert 2<=n<=4
 row.update(target=t,subgoals=n,prior=seq[i-1]['id'] if i else None)
 if 9<=i<16:assert seq[i+1]['file']==p[:-5]+'.H'+seq[i+1]['id'][-1]+'.R1.lean' and int(seq[i+1]['id'][-1])<=n
 paths.append(p)
proofs=audit(raw,paths[:9],lambda p:(source/p).read_bytes(),pin)
for i,r in enumerate(seq):
 r['evidence']=proofs[i] if i<9 else None
row=seq[9];assert row['id']==k and row['subgoals']==4
c=dict(inputs=paths[:9],file=row['file'],sha256=row['source'],target=row['target'],subgoals=4)
assert json.load(open('emergency.json'))['inputs']==paths[:10]
for p in ['pins.py','check-leaves.sh','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']+paths[:10]:
 q=source/p
 link(q,dest/p)
 if p in paths:link(q,oma/'reductions'/q.name)
anc=[v['source']for v in seq[:9]]
chain=row['chain']
Path('spine/chain.json').write_text(json.dumps(seq,indent=2)+'\n')
z=sp.check_output(['python3','-I','tools/lint.py',c['file'],'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
v=json.loads(z);t=c['target']
assert v['ok'] and v['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and len(v['hypotheses'])==4
(dest.parent/'lint.json').write_bytes(z)
row=dict(target=t,file=c['file'],source=c['sha256'],ancestors=anc,ordered_chain=chain,lint=sha(z),children=[k+i for i in '1234'],status='HOLD_ALLOCATION')
(dest/'cases.json').write_text(dump({name:c}))
(dest/'scope.json').write_text(dump(dict(checker=pin,rows={k:row})))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha(z),sha((dest/'SHA256SUMS').read_bytes()))
