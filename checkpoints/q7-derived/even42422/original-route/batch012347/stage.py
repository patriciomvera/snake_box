from pathlib import Path
import sys,os,json,hashlib,subprocess as sp
source=Path('kit'); dest=Path('batch012347/kit');oma=Path('batch012347/oma')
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

orig=Path('build/42422442/package')
m=json.load(open(orig/'cases.json'))
audit=json.load(open('batch012347/input.json'))['rows']
cases={};rows={}
for a in ['pins.py','fetch-inputs.py','check-leaves.sh','validate.py','oma-main.txt','oma-objects.txt']:link(source/a,dest/a)
for k,info in json.load(open('batch012347/report.json')).items():
 if info['status']!='emitted':continue
 suf=k[9:]
 k='424224423'+suf;name='even4_delivery'+k;c=m[name]
 assert c['sha256']==audit[k][0]
 src=Path('ready'+suf)
 paths={m['even4_delivery'+j]['file']:src/(j+'.lean') for j in json.load(open(src/'rows.json')) if k.startswith(j) and j!=k}
 anc=[]
 for a in c['inputs']:
  q=paths.get(a,orig/a)
  link(q,dest/a);link(q,oma/'reductions'/Path(a).name);anc.append(sha(q.read_bytes()))
 def ordered(h):
  x=anc[0]
  for y in anc[1:]+[h]:x=sha(bytes.fromhex(x+y))
  return x
 assert ordered(audit[k][3][0])==audit[k][3][1]
 v=dict(target=c['target'],ancestors=anc,prior=c['sha256'])
 f='proofs/'+c['target']+'.lean'
 b=Path('batch012347/'+k+'.lean').read_bytes();assert len(b)<=524288 and sha(b)==info['source']
 for d in [oma,dest]:
  (d/'proofs').mkdir(exist_ok=True);(d/f).write_bytes(b)
 z=sp.check_output(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
 Path('batch012347/'+k+'.lint.json').write_bytes(z)
 l=json.loads(z);t=c['target']
 assert l['ok'] and l['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:] and not l.get('hypotheses') and l['theorem']=='OMA.solution' and l['polarity']=='proof' and l['type']=='step'
 c.update(file=f,sha256=sha(b),subgoals=0)
 chain=v['ancestors'][0]
 for h in v['ancestors'][1:]+[sha(b)]:chain=sha(bytes.fromhex(chain+h))
 v.update(file=f,source=sha(b),ordered_chain=chain,bytes=len(b),children=[],lint=sha(z))
 cases[name]=c;rows[k]=v
 print(k,len(b),sha(b),chain)
(dest/'cases.json').write_text(dump(cases));(dest/'scope.json').write_text(dump(dict(checker=pin,rows=rows)))
(dest/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+str(p.relative_to(dest))+'\n' for p in sorted(dest.rglob('*')) if p.is_file() and p.name!='SHA256SUMS'))
print(sha((dest/'SHA256SUMS').read_bytes()))
