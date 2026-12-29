from pathlib import Path
import json,hashlib
base=Path("batch012347")
exec((base/'select.py').read_text())
assert sha((base/'sibling.json').read_bytes())=='91fdddf7f2d2230160e11649999ca5738e685a30f72a5ce0d356b063a3058e38'
second=json.load(open(base/'sibling.json'))['rows']
first=json.load(open('rows.json'))
route=json.load(open('original-route/route.json'))
receipts={}
for r in sealed:
 seal=json.load(open(route['recursive_seals'][r]))
 assert seal['complete'] and not seal['remaining'] and set(seal['receipts'])==set(walk(r))
 receipts.update(seal['receipts'])
assert set(receipts)==set(tree)-set(pending)
def fold(a):
 h=a[0]
 for x in a[1:]:h=sha(bytes.fromhex(h+x))
 return h
outer=second[donor+'2']['ancestors'][:-1]
overlay={}
for src in ('fusion','bank3','batch012347'):
 for k,v in json.load(open(src+'/kit/scope.json'))['rows'].items():
  assert k in pending and all(not k.startswith(x) and not x.startswith(k) for x in overlay)
  assert not v['children'] and v['bytes']<=524288 and v['target']==c['even4_delivery'+k]['target']
  overlay[k]=(src,v)
out={}
def check(k,a):
 if k in receipts:
  v=receipts[k]
  assert v['target']==c['even4_delivery'+k]['target']
  h,ch,kind=v['source'],v['chain'],'sealed'
 elif k in first:h,ch,kind=first[k][0],first[k][1],'joint'
 else:h,ch,kind=second[k]['source'],second[k]['ordered_chain'],'held'
 assert fold(a+[h])==ch,k
 kids=children(k)
 if k in overlay:
  kind,v=overlay[k]
  assert v['ancestors']==a and fold(a+[v['source']])==v['ordered_chain']
  h,ch,kids=v['source'],v['ordered_chain'],[]
 out[k]=[kind,h,ch,kids]
 for j in kids:check(j,a+[h])
check(donor,outer)
removed=set(tree)-set(out)
assert removed=={j for r in overlay for j in walk(r) if r!=j}
assert set(receipts)<=set(out)
print(len(out),len(removed),len(receipts))
meta=dict(outer=outer,root=donor,columns=['source_reference','sha256','ordered_chain','children'],sealedRoots=sealed,conditionalOverrides=sorted(overlay),replacedDescendants=sorted(removed))
(base/'donor.json').write_text(json.dumps(meta,indent=2)+'\n')
for i in range(0,len(out),450):
 (base/('graph.%03d.json'%(i//450))).write_text(json.dumps(dict(list(out.items())[i:i+450]),separators=(',',':'))+'\n')

