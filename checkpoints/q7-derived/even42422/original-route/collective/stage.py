from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('children4/kit'); dest=Path('collective/kit');oma=Path('collective/oma')
dest.mkdir(exist_ok=True)
if not oma.exists():sp.run(['git','clone','--local','-n','children4/oma',str(oma)],check=True)
for ln in (source/'oma-objects.txt').read_text().splitlines():
 _,h,f=ln.split();b=oma/f;b.parent.mkdir(exist_ok=True,parents=True)
 if not b.exists():os.link(Path('children4/oma')/f,b)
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

assert sha(Path('index.json').read_bytes())=='4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450'
index=json.load(open('index.json'))
cases={};rows={}
sealed='424224421'
prior=json.load(open('children4/kit/cases.json'))
assert sha((source/'SHA256SUMS').read_bytes())=='c6c3d7f09bf9f4457bfe4d21ab4b2bdea537568c7370ebe87151e2c65d43f99a'
for l in (source/'SHA256SUMS').read_text().splitlines():
 h,f=l.split();assert sha((source/f).read_bytes())==h
for base in ('42422442','42422443','42422444'):
 pc=prior['even4_delivery'+base]
 inputs=pc['inputs']+[pc['file']]
 anc=[sha((source/p).read_bytes()) for p in inputs]
 assert len(anc)==11 and anc[-1]==pc['sha256']
 for p in ['pins.py','check-leaves.sh','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']+inputs:
  link(source/p,dest/p)
  if p in inputs:link(source/p,oma/'reductions'/Path(p).name)
 for i in range(pc['subgoals']):
  k=base+str(i+1)
  if k==sealed:continue
  v={'chain':index['nodes'][base][2]}
  pack,h,ch,n=index['nodes'][k]
  t=pc['target']+'.R1.H'+k[-1]
  f='reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'
  p=Path('donors7/'+k+'.lean') if n else Path('kit')/f
  if k=='424224423':
   p=Path('kit')/f
   h,ch,nbytes,n,_=json.load(open('rows.json'))[k]
   assert nbytes==p.stat().st_size and h=='825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d'
   assert json.load(open('batch012347/graph.000.json'))[k][1:3]==[h,ch]
  assert sha(p.read_bytes())==h and sha(bytes.fromhex(v['chain']+h))==ch
  link(p,dest/f);link(p,oma/f)
  z=sp.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
  (dest.parent/(k+'.lint.json')).write_bytes(z);l=json.loads(z)
  assert l['ok'] and l['file']==f and l['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and len(l.get('hypotheses') or [])==n
  assert l['prerequisite']==pc['file']
  cases['even4_delivery'+k]=dict(inputs=inputs,file=f,sha256=h,target=t,subgoals=n)
  rows[k]=dict(source=h,target=t,file=f,bytes=p.stat().st_size,archive=index['packages'][pack]['path'],ancestors=anc,ordered_chain=ch,lint=sha(z),children=[k+str(i+1)for i in range(n)],state='HOLD_PARENT_RAW_AND_ALLOCATION',requires=base)
  print(k,h,ch,n)
assert len(rows)==7
(dest/'cases.json').write_text(dump(cases))
(dest/'scope.json').write_text(dump(dict(checker=pin,rows=rows)))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha((dest/'SHA256SUMS').read_bytes()))
