#!/usr/bin/env python3
"""Apply previously accepted B physical-layer proof normalization to exact failed A sources.
Never changes certificate data, ancestor, statement or target. No verification dispatch.
"""
import json,re,sys,pathlib,hashlib,urllib.request
from pathlib import Path
p=json.load(open('activation-plan.json'));d=Path('hf-priority8-fixed');d.mkdir(exist_ok=True)
old='by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]'
head='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
scope='set_option maxHeartbeats 4000000 in\n'
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
for key in sys.argv[1:]:
 c=p['cases'][key];path=p['prefix']+c['file'].replace('proofs/','leaves/');url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['source_ref']+'/'+path
 src=(Path('/tmp/q7-tripa-hf32.qAROE1Kc/pkg')/c['file']).read_text();assert sha(src)==c['sha256']
 assert src.count(head)==1
 def fix(m):
  block=m[0]
  if old not in block:return block
  n=re.search(r'\(s := ([01])\)',block);assert n
  side=int(n[1]);pred=next(x for x in block.splitlines()if 'have hpred' in x)
  assert ('≠' in pred)==(side==1)
  repl=("by\n        have he : (p i).1 = (p 0).1 := by\n          by_contra hne\n          simp [Q7.OrbitH7.layer, hne] at hs\n        simpa only [p, Wedge.restore27] using he" if side==0 else "by\n        have hne : (p i).1 ≠ (p 0).1 := by\n          intro he\n          simp [Q7.OrbitH7.layer, he] at hs\n        simpa only [p, Wedge.restore27] using hne")
  assert block.count(old)==1
  replacements.append(repl)
  return block.replace(old,repl,1)
 replacements=[];s=re.sub(r'^  · change[\s\S]*?(?=^  · change|\Z)',fix,src,flags=re.M);assert replacements
 assert old not in s
 # Preserve any existing scoped option; only add when absent.
 added=False
 if scope+head not in s:
  s=s.replace(head,scope+head,1);added=True
 rev=s.replace(scope+head,head,1) if added else s
 for exact in set(replacements):rev=rev.replace(exact,old)
 assert rev==src
 assert len(s.encode())<=524288
 (d/(key+'.lean')).write_text(s)
 (d/(key+'.json')).write_text(json.dumps({'key':key,'target':c['target'],'original_sha256':c['sha256'],'corrected_sha256':sha(s),'bytes':len(s.encode()),'layer_rewrites':len(replacements),'scoped_heartbeat_added':added,'source_ref':p['source_ref'],'ordered_inputs':[{'path':f,'sha256':p['pins'][f]['sha256']} for f in c['inputs']],'status':'UNVERIFIED; original archive exact source, corrected only previously verified physical layer proof normalization, not yet run'},indent=2)+'\n')
 print(key,len(s.encode()),len(replacements),sha(s))

