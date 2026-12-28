#!/usr/bin/env python3
# Execution precondition only: independent raw checker closure references.
import json,hashlib,pathlib,sys
base=pathlib.Path(__file__).resolve().parent
def read(f,h):
 b=(base/f).read_bytes()
 assert hashlib.sha256(b).hexdigest()==h,f
 return json.loads(b)
p=json.load(open(base/'PRECONDITION.json'))
assert p['status']=='all_164_other_old_nodes_actual_covered'
assert p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
covered=[]
for x in p['scopes']:
 v=read('prerequisite-receipts/'+x['root']+'.json',x['sha256'])
 n=v.get('exact_old_covered_nodes',v.get('equivalent_old_required_nodes',v.get('exact_accepted',v.get('exact_verified'))))
 assert n==x['old_nodes'] and v['remaining']==0,x['root']
 assert len(x['covered_old_keys'])==n and all(k.startswith(x['root']) for k in x['covered_old_keys'])
 covered.extend(x['covered_old_keys'])
assert len(covered)==len(set(covered))==164
v=read('prerequisite-receipts/independent84.json',p['independent84']['sha256'])
assert v['exact_accepted']==84 and v['remaining']==0 and len(v['receipts'])==84
joins=[k.removeprefix('odd4_delivery') for k in p['exact_final_join_order']]
assert joins==['42232441121113','42232441121114','4223244112111']
assert set(covered).isdisjoint(joins) and len(p['expected_old_keys'])==167 and set(covered+joins)==set(p['expected_old_keys'])
done=set(covered)
for k in joins:
 assert set(p['join_dependencies'][k])<=done,k
 done.add(k)
print('Q7 FINAL JOIN PRECONDITION: all 164 actual old nodes verified, child13 -> child14 -> parent167')
