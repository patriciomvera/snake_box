"""Materialize only the 13 eligible source candidates. No Actions or kernel calls."""
import base64,gzip,hashlib,json,re,subprocess,sys,tempfile,shutil,os
from pathlib import Path
if not __debug__:raise SystemExit('Run with assertions enabled')
here=Path(__file__).resolve().parent
pkg,out=map(lambda x:Path(x).resolve(),sys.argv[1:3])
base='https://raw.githubusercontent.com/patriciomvera/snake_box/7b1c89e4373609595418104475aac4f0d3bd21fe/checkpoints/q7-derived/even42422/indexed/424222/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def fixed(f,h):
 b=(here/f).read_bytes();assert sha(b)==h,f
 return b
for f,h in {
 'alias.py':'9161277546ec25fa1f9d0c81a71c4d8a3d9b46ededb61ad8681da20870c8eef7',
 'bounded.py':'47489ace0f58a2439fa25bfc797d4c833a8bc8164968c3cefe9079f97deee559',
 'emit.py':'1f21dd7b89db7ad523f4ec9efba512fccc3fd304359658075c75f0c2905e4de4',
 'select_scope.py':'51b8158acab182efec57e35cefbab28d483e5a10cebe2d2b8b5009b97d6ece93',
 'splice.py':'c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a'
}.items():fixed(f,h)
from select_scope import run,chain,dump
from alias import repair
plan=json.loads(fixed('plan.json','e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665'))
aliases=json.loads(fixed('alias.json','8c5241615483f3364c4f5f9a1e8f061e56f2570a612ee21e32440cb5b35d2ecd'))
bounded=json.loads(fixed('bounded.json','ccf9de91be348cb51b2e17d5a91d0a0d7a103544c35e22fad9fd5123c8e9c5d3'))
cache={}
def public(f,h=None):
 if f not in cache:
  b=subprocess.check_output(['curl','-q','-fsSL','--proto','=https','--max-time','60','--retry','4',base+f])
  if h:assert sha(b)==h,f
  cache[f]=json.loads(b)
 return cache[f]
prior=public('checked.json','5f5e77552461b06348e898c68994c94abeac77fa2caecd5c4275492070cfdd35')['rows']
audit=public('classified.json','9ff9eaefa886b41ac540de2881ad0f09e84d91a30815320b038a70caa00d1aeb')
assert len(prior)==246 and sum(v['accepted']for v in prior.values())==156
joins=['424222131112','424222211113','424222211122']
g9='42422241113'
excluded=['424222121114','4242223111221']
keys=joins+[g9]+sorted(bounded)
assert joins==audit['ready'] and len(keys)==len(set(keys))==13
assert not set(keys)&(set(audit['pending'])|set(audit['blocked'])|set(excluded))
assert set(audit['failures'])==set(keys[3:]+excluded)
def proof(k):
 v=prior[k];filename=str(v['job'])+'.json'
 rec=public(filename)['even4_delivery'+k]
 h,*a=rec['lineage']
 assert h==v['source'] and a==plan['nodes'][k]['ancestors'] and chain(a+[h])==v['ordered_chain']
 data={}
 for p,(n,d,chunks,count) in rec['f'].items():
  assert len(chunks)==count
  b=gzip.decompress(base64.b64decode(''.join(chunks),validate=True));assert len(b)==n and sha(b)==d
  data[p]=b
 verdict=json.loads(data['verdict.json']);vh=sha(data['verdict.json'])
 if v['accepted']:
  assert v['closed'] and not v['children'] and rec['status']=='ACCEPTED'
  assert vh==v['verdict'] and verdict['file']==v['file'] and verdict['verdict']=='accepted' and verdict['ok']
  assert {p:z for z,p in (l.split() for l in data['checked.sha256'].decode().splitlines())}=={p:sha(b) for p,b in data.items() if p!='checked.sha256'}
  assert len(data)==8 and b'Client exit 0' in data['check.log'] and 'OMA guard: ok' in verdict['log']
  assert json.loads(data['tests/lineage.json'])['rev']==plan['checker']
  assert json.loads(data['tests/ancestors.json'])['ok']
  ax=re.search(r'depends on axioms: \[([^\]]+)\]',verdict['log'])[1]
  assert set(re.split(r',\s*',ax))<={'propext','Classical.choice','Quot.sound'}
 else:
  assert rec['status']=='UNVERIFIED' and vh==audit['failures'][k]['verdict']
 return dict(id=k,job=v['job'],run=v['run'],raw=base+filename,key='even4_delivery'+k,source=h,verdict_sha256=vh,ordered_chain=v['ordered_chain'],outcome=verdict['verdict'],reason=verdict['reason'],timing=[l for l in data['check.log'].decode(errors='replace').splitlines() if l.startswith('check times:')][-1:])
def main():
 from concurrent.futures import ThreadPoolExecutor
 ids={prior[k]['job']for k in keys[3:]+excluded}
 ids.update(prior[c]['job'] for k in joins for c in prior[k]['children'])
 with ThreadPoolExecutor(3) as pool:list(pool.map(public,[str(j)+'.json'for j in sorted(ids)]))
 assert not out.exists()
 out.mkdir()
 rows={};cases={};pins={};done={v['source'] for v in prior.values() if v['accepted']}
 with tempfile.TemporaryDirectory(dir=out)as tmp:
  temp=Path(tmp);indexed=temp/'indexed';indexed.mkdir()
  run(pkg,temp/'unused',keys,indexed,plan['nodes'])
  subprocess.run([sys.executable,'-B',here/'bounded.py',pkg,temp/'bounded'],check=True)
  assert json.loads((temp/'bounded/bounded.json').read_bytes())==bounded
  orig=json.loads((indexed/'cases.json').read_bytes())
  def put(p,b):
   f=out/p;f.parent.mkdir(exist_ok=True)
   assert pins.setdefault(p,sha(b))==sha(b)
   if not f.exists():f.write_bytes(b)
   assert sha(f.read_bytes())==pins[p]
  for k in keys:
   v=plan['nodes'][k];r=prior[k];key='even4_delivery'+k;c=orig[key];p=c['file']
   assert not r['accepted'] and v['target']==r['target']==c['target'] and p==r['file']
   parents=[]
   for path,h in zip(c['inputs'],v['ancestors'],strict=True):
    b=(indexed/path).read_bytes();assert sha(b)==h
    put(path,b);parents.append([path,h])
   b=(indexed/p).read_bytes();assert sha(b)==v['source']
   row=dict(file=p,target=v['target'],parents=parents,children=r['children'])
   if k in joins:
    assert v['subgoals']==len(r['children']) and r['reason']=='no accepted verdict'
    row['prerequisites']=[proof(i)for i in r['children']]
    assert all(prior[i]['closed'] and plan['nodes'][i]['ancestors'][-1]==v['source'] for i in r['children'])
    expected=v
   else:
    assert not r['children'];row['failed_input']=proof(k)
    if k==g9:
     b,expected=repair(b,v);assert expected==aliases[k]==audit['failures'][k]['candidate']
    else:
     b=(temp/'bounded'/(k+'.lean')).read_bytes();expected=bounded[k]
     row.update(blocks=expected['blocks'],tokens_sha256=expected['tokens_sha256'])
     assert sum(x[1] for x in row['blocks'])==v['resolutions']
    assert sha(b)!=r['source']
    row['resolutions']=v['resolutions']
   h=sha(b);assert h==expected['source'] and h not in done and len(b)==expected['bytes']<=524288
   done.add(h);put(p,b);cases[key]=dict(c,sha256=h)
   ch=chain(v['ancestors']+[h]);assert ch==expected['ordered_chain']
   rows[k]=dict(row,bytes=len(b),source=h,ordered_chain=ch)
  excluded_rows=[proof(k) for k in excluded]
  assert all('137' in v['reason'] for v in excluded_rows)
  for f in ['check-leaves.sh','oma-main.txt','oma-objects.txt','pins.py','fetch-inputs.py','validate.py']:
   b=(pkg/f).read_bytes();assert sha(b)+'  '+f in (pkg/'SHA256SUMS').read_text().splitlines();put(f,b)
 dump(out/'cases.json',cases);dump(out/'order.json',['even4_delivery'+k for k in keys])
 dump(out/'batch13.json',dict(base=base,packages=plan['packages'],checker=plan['checker'],prior_accepted=156,order=keys,rows=rows,excluded=excluded_rows))
 for f in ['cases.json','order.json','batch13.json']:pins[f]=sha((out/f).read_bytes())
 (out/'SHA256SUMS').write_text(''.join(pins[p]+'  '+p+'\n'for p in sorted(pins)))
 assert pins['batch13.json']=='e865a3403c4113ff5b4f94db27a6cf02460b614b872942434485395d83e632d5'
 assert sha((out/'SHA256SUMS').read_bytes())=='e6ecba174866c091056d3a0530454cbdf6b75b01a24dc6ecc0ce7a42c1a6752b'
 print('Selected',len(keys),'unique eligible targets',pins['batch13.json'])
main()
