from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('spine/kit'); dest=Path('children4/kit');oma=Path('children4/oma')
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

ev=Path('spine/actual-52592259683')
assert sp.check_output([sys.executable,'-I','-B',str(ev/'verify.py')])==(ev/'reduction.json').read_bytes()
v=json.load(open(ev/'reduction.json'));pc=json.load(open(source/'cases.json'))[v['case']]
assert v['children']==['4242244'+n for n in '1234'] and v['guard']=='ok'
inputs=pc['inputs']+[pc['file']]
anc=[sha((source/p).read_bytes())for p in inputs]
assert anc==v['inputs']+[v['source']]
for p in ['pins.py','check-leaves.sh','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']+inputs:
 link(source/p,dest/p)
 if p in inputs:link(source/p,oma/'reductions'/Path(p).name)
assert sha(Path('index.json').read_bytes())=='4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450'
index=json.load(open('index.json'))
cases={};rows={}
for k in v['children']:
 pack,h,ch,n=index['nodes'][k]
 t=pc['target']+'.R1.H'+k[-1]
 f='reductions/'+t+'.R1.lean' if n else 'proofs/'+t+'.lean'
 p=Path('children4/'+k+'.lean') if n else Path('kit')/f
 assert sha(p.read_bytes())==h and sha(bytes.fromhex(v['chain']+h))==ch
 link(p,dest/f);link(p,oma/f)
 z=sp.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
 (dest.parent/(k+'.lint.json')).write_bytes(z);l=json.loads(z)
 assert l['ok'] and l['file']==f and l['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and len(l.get('hypotheses') or [])==n
 assert l['prerequisite']==pc['file']
 cases['even4_delivery'+k]=dict(inputs=inputs,file=f,sha256=h,target=t,subgoals=n)
 rows[k]=dict(source=h,target=t,file=f,bytes=p.stat().st_size,archive=index['packages'][pack]['path'],ancestors=anc,ordered_chain=ch,lint=sha(z),children=[k+str(i+1)for i in range(n)],state='HELD')
 print(k,h,ch,n)
(dest/'cases.json').write_text(dump(cases))
(dest/'scope.json').write_text(dump(dict(checker=pin,rows=rows)))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha((dest/'SHA256SUMS').read_bytes()))
