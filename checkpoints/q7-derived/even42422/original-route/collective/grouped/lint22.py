from pathlib import Path
import hashlib,json,subprocess as sp,os,concurrent.futures
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(p):return json.loads(Path(p).read_bytes())
oma=Path('../oma')
pin=Path('kit/oma-main.txt').read_text().strip()
assert pin==sp.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
for l in Path('kit/oma-objects.txt').read_text().splitlines():
 _,h,f=l.split();assert sha((oma/f).read_bytes())==h
rows=read('kit/scope.json')['rows'];m=read('manifest.json')
cases=read('kit/cases.json')
root='42422442322'
todo={k for k in rows if k.startswith(root)}|{root[:-1]}
selected=set()
for group in m['groups']:
 if not group.startswith(root):continue
 assert sha(Path(group+'.plan').read_bytes())==m['plan_sha256'][group]
 for k in m['groups'][group]:
  assert k not in selected and k.startswith(group) and all(x in selected for x in rows[k]['children'])
  selected.add(k)
assert selected==todo-{root,root[:-1]}
for k in todo:
 c=cases['even4_delivery'+k];v=rows[k]
 assert [sha((Path('kit')/p).read_bytes()) for p in c['inputs']]==v['ancestors']
 assert sha((Path('kit')/c['file']).read_bytes())==v['source']
 for f in c['inputs']+[c['file']]:
  dst=oma/('proofs' if f.startswith('proofs/') else 'reductions')/Path(f).name
  dst.parent.mkdir(exist_ok=True)
  if not dst.exists():os.link(Path('kit')/f,dst)
  assert sha(dst.read_bytes())==sha((Path('kit')/f).read_bytes())
def lint(k):
 v=rows[k];f=v['file']
 b=sp.check_output(['python3','-B','tools/lint.py',f,'data/catalog.json'],cwd=oma,env=dict(os.environ,OMA_LINT_BASE=pin))
 l=json.loads(b)
 assert l['ok'] and not l['errors'] and l['file']==f and l['target']=='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:] and len(l.get('hypotheses')or[])==len(v['children'])
 assert sha(b)==v['lint'],(k,sha(b),v['lint'])
 return [k,sha(b),v['source'],v['ordered_chain']]
with concurrent.futures.ThreadPoolExecutor(3) as pool:result=list(pool.map(lint,sorted(todo)))
Path('lint22.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print(sha(Path('lint22.json').read_bytes()))

