"""Run from original-route in the pinned checkpoint. Read existing receipts and proof-source metadata only."""
import sys,runpy,subprocess,json,hashlib
from pathlib import Path
assert __debug__
z=runpy.run_path('audit.py' if Path('audit.py').exists() else 'original-route/audit.py')
r=z['r'];known=z['known'];closed=z['closed'];kids=z['kids'];g=z['g'];read=z['read'];sha=z['sha']
def load(f):return json.loads(Path(f).read_bytes())
ev=Path('children4/actual-52595907716')
par=load('spine/actual-52592259683/reduction.json')
src=load('collective/kit/scope.json')['rows']
donor='424224423'
def fold(a):
 x=a[0]
 for h in a[1:]:x=sha(bytes.fromhex(x+h))
 return x
def require(v):
 k=v['case'].split('delivery')[1]
 assert [v['source'],v['chain']]==r[k][1:3] and v['verdict']=='accepted' and v['guard']=='ok' and v['children']==kids(k)
 known.add(k)
require(par)
for k in par['children']:
 b=subprocess.check_output([sys.executable,'-I','-B',str(ev/'verify.py'),k])
 assert b==(ev/(k+'.json')).read_bytes()
 require(json.loads(b))
profile=load('batch012347/donor.json')
alt={}
for path in sorted(Path('batch012347').glob('graph.*.json')):
 block=load(path);assert not alt.keys()&block.keys();alt.update(block)
assert set(alt)|set(profile['replacedDescendants'])==z['branch'](donor)
assert set(alt)&known=={k for k,a in alt.items() if a[0]=='sealed'}
for k in profile['sealedRoots']:
 for j,v in read(g['recursive_seals'][k])['receipts'].items():
  assert alt[j][1:3]==[v['source'],v['chain']]
for k,v in src.items():
 assert v['ancestors'][-1]==r[k[:-1]][1] and v['children']==kids(k)
 assert fold(v['ancestors']+[v['source']])==v['ordered_chain']
 assert [v['source'],v['ordered_chain']]==(alt[k] if k==donor else r[k])[1:3]
 assert sha((Path('collective/kit')/v['file']).read_bytes())==v['source']
 assert sha(Path('collective/'+k+'.lint.json').read_bytes())==v['lint']
assert profile['outer']==src[donor]['ancestors']
d='424224421'
proof=read(g['recursive_seals'][d])['receipts']
assert set(proof)==z['branch'](d)
for k,v in proof.items():
 parent=proof[k[:-1]]['chain'] if k!=d else r[k[:-1]][2]
 assert sha(bytes.fromhex(parent+v['source']))==v['chain']
seen=set()
def visit(k,ch):
 _,h,chain,children=alt[k]
 assert sha(bytes.fromhex(ch+h))==chain and k not in seen
 seen.add(k)
 assert children==([] if k in profile['conditionalOverrides'] else kids(k))
 for c in children:visit(c,chain)
visit(donor,fold(profile['outer']))
assert seen==set(alt)
for k in sorted(known-{'0'},key=len,reverse=True)+['0']:
 if k in known and set(kids(k))<=closed:closed.add(k)
maps={}
def collapse(k):
 if k in closed:
  maps[k]={'closed':True,'reuse':'original-route/'+str(ev/(k+'.json')) if k=='42422441' else g['recursive_seals'].get(k,g['baseline_overlay'])}
  return
 if k not in known:
  maps[k]={'closed':False,'source_reference':'batch012347/graph.*.json' if k==donor else '../index.json','source':src[k]['source'],'ordered_chain':src[k]['ordered_chain'],'children':src[k]['children']}
  return
 maps[k]={'accepted_reduction':r[k][1],'children':kids(k),'requires':[j for j in kids(k) if j not in closed]}
 for j in kids(k):collapse(j)
collapse('0')
assert {k for k,v in maps.items() if v.get('closed')==False}==set(src)
assert all(maps[k]['requires']==[v]for k,v in zip(['0','4','42','424','4242','42422','424224'],['4','42','424','4242','42422','424224','4242244']))
for k in par['children'][1:]:maps[k]['receipt']='original-route/'+str(ev/(k+'.json'))
maps['4242244']['receipt']='original-route/spine/actual-52592259683/reduction.json'
for k in (donor,donor+'2'):
 maps[k]={'accepted_reduction':False,'source_reference':'batch012347/graph.*.json','source':alt[k][1],'ordered_chain':alt[k][2],'children':alt[k][3],'requires':alt[k][3][:2]}
for k in profile['sealedRoots']:collapse(k)
for k in (donor+'1',donor+'21',donor+'22'):
 maps[k]={'closed':False,'source_reference':'batch012347/graph.*.json','source':alt[k][1],'ordered_chain':alt[k][2],'children':alt[k][3]}
pair=Path('collective/grouped/actual-52599600030/')
checked=subprocess.check_output([sys.executable,'-I','-B',str(pair/'verify.py')])
assert checked==(pair/'accepted.json').read_bytes() and sha(checked)=='4628a297823f40a7c4331b0919e094cbd20021302eb880ef5f6a8c6c26f311b1'
for k,v in json.loads(checked).items():
 assert v['source']==maps[k]['source'] and v['chain']==maps[k]['ordered_chain'] and v['children']==maps[k]['children']
 maps[k]['accepted_reduction']=v['source']
 maps[k]['receipt']='original-route/'+str(pair/'accepted.json')
print(json.dumps(dict(original=g['original'],target=g['original_target'],complete=False,root='0',nodes=maps,donor012347=dict(ordered_chain=alt[donor][2],sealed=profile['sealedRoots'],remainingWholeGroups=[donor+t for t in ['1','21','22']],acceptedReductions=[donor,donor+'2'],remainingGroupsSourceOnly=True),scope='Each open donor expands via the indicated immutable graph. Prior receipts retain their original evidence level. No inference of new kernel acceptance.'),indent=2))

