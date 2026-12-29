from pathlib import Path
import json,hashlib,subprocess as sp,os
pin='802f9f5af5322212e4719d7f482b750c29cf6ea6'
oma=Path('wide/oma').resolve()
assert sp.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
sha=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ,OMA_LINT_BASE=pin,OMA_LINT_MERGED='1')
for folder,offset,start,ancestor in [('kit',14,'4242244232','42422442'),('sidekit',12,'42422444','42422444')]:
 kit=Path('wide')/folder
 key,c=next(iter(json.load(open(kit/'cases.json')).items()))
 raw=Path('children4/actual-52595907716')
 assert sp.check_output(['python3','-I','-B',str(raw/'verify.py'),ancestor])==(raw/(ancestor+'.json')).read_bytes()
 parent=json.load(open(raw/(ancestor+'.json')))
 inputs=c['inputs']
 actual=[sha((kit/p).read_bytes()) for p in inputs]
 assert actual[1:12]==parent['inputs']+[parent['source']]
 if offset==14:assert actual[12:14]==['825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d','57babbceb12b507c272e5ebd913d67e558aa83d9f5ff14e77fc6c39e50218f81']
 chain=[]
 for i in range(offset,len(inputs)):
  f=inputs[i];q=oma/f;assert q.read_bytes()==(kit/f).read_bytes()
  idx=key.split('delivery')[1][:i-3]
  path=Path('wide/preflight')/(idx+'.json');path.parent.mkdir(exist_ok=True)
  sp.run(['bash','tools/check.sh',f,str(path.resolve()),'--batch-lint-only'],env=env,cwd=oma,check=True)
  l=json.load(open(path));assert l['ok'] and l['file']==f and l['type']=='reduction' and 2<=len(l['hypotheses'])<=4
  assert l['prerequisite']=='reductions/'+Path(inputs[i-1]).name
  chain.append(dict(scope=idx,file=f,source=actual[i],ancestors=actual[:i],lint=sha(path.read_bytes()),target=l['target']))
 assert chain[-1]['scope']==key.split('delivery')[1][:-1]
 dest=Path('wide/preflight')/(key+'.json')
 dest.write_text(json.dumps(dict(root=start,prior=ancestor,held=True,ordered_reductions=chain,step=c),indent=2)+'\n')
 print(key,[z['scope']for z in chain])

