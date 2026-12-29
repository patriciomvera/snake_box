from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('bank3/kit'); dest=Path('parent14312/kit');oma=Path('parent14312/oma')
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

assert sha((source/'SHA256SUMS').read_bytes())=='8d1389dda395375f241a4935e4a67cbcb76be896628130d0db61eaf2de786f7b'
pins={p:h for h,p in (line.split() for line in (source/'SHA256SUMS').read_text().splitlines())}
k='42422442314312';name='even4_delivery'+k
c=json.load(open('build/42422442/package/cases.json'))[name]
assert c['subgoals']==4 and c['file']=='reductions/'+c['target']+'.R1.lean'
assert pins[c['file']]==c['sha256']=='6102d165fabce9e3a802a8265948eedd457d3bdecac1c32f0a0614755ebf2496'
assert json.load(open(source/'cases.json'))[name+'1']['inputs']==c['inputs']+[c['file']]
inputs=c['inputs']+[c['file']]
assert len(inputs)==17
for p in ['pins.py','check-leaves.sh','validate.py','fetch-inputs.py','oma-main.txt','oma-objects.txt']+inputs:
 q=source/p
 assert sha(q.read_bytes())==pins[p]
 link(q,dest/p)
 if p in inputs:link(q,oma/'reductions'/q.name)
anc=[pins[p] for p in c['inputs']]
chain=anc[0]
for h in anc[1:]+[c['sha256']]:chain=sha(bytes.fromhex(chain+h))
assert chain=='0efc4bb2e671e73988ba8e5d99efe1ed8a1803b130a59b32f4801c5af3c267c1'
z=sp.check_output(['python3','-I','tools/lint.py',c['file'],'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
v=json.loads(z);t=c['target']
assert v['ok'] and v['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and len(v['hypotheses'])==4
(dest.parent/'lint.json').write_bytes(z)
row=dict(target=t,file=c['file'],source=c['sha256'],ancestors=anc,ordered_chain=chain,lint=sha(z),children=[k+i for i in '1234'],status='HOLD_RAW_MISSING')
(dest/'cases.json').write_text(dump({name:c}))
(dest/'scope.json').write_text(dump(dict(checker=pin,rows={k:row})))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha(z),sha((dest/'SHA256SUMS').read_bytes()))
