from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('kit'); dest=Path('fusion/kit');oma=Path('fusion/oma')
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
k='42422442314424';name='even4_delivery'+k
v=json.load(open(source/'scope.json'))['rows'][k]
c=json.load(open(source/'cases.json'))[name]
for a in ['pins.py','fetch-inputs.py','check-leaves.sh','validate.py','oma-main.txt','oma-objects.txt']:link(source/a,dest/a)
for a,h in zip(c['inputs'],v['ancestors'],strict=True):
 assert sha((source/a).read_bytes())==h
 link(source/a,dest/a);link(source/a,oma/'reductions'/Path(a).name)
f='proofs/'+c['target']+'.lean'
b=Path('fusion/direct.lean').read_bytes();assert len(b)<=524288
for d in [oma,dest]:
 (d/'proofs').mkdir(exist_ok=True);(d/f).write_bytes(b)
z=sp.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
Path('fusion/lint.json').write_bytes(z)
l=json.loads(z);t=c['target']
assert l['ok'] and l['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and not l.get('hypotheses') and l['theorem']=='OMA.solution' and l['polarity']=='proof' and l['type']=='step'
c.update(file=f,sha256=sha(b),subgoals=0)
chain=v['ancestors'][0]
for h in v['ancestors'][1:]+[sha(b)]:chain=sha(bytes.fromhex(chain+h))
v.update(file=f,source=sha(b),ordered_chain=chain,bytes=len(b),children=[],lint=sha(z))
(dest/'cases.json').write_text(dump({name:c}));(dest/'scope.json').write_text(dump(dict(checker=pin,rows={k:v})))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha(b),chain,sha((dest/'SHA256SUMS').read_bytes()))
