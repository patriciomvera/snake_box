"""Strict source/receipt and exact genuine dependency traversal for complete G9 donor only.
No checker launch; refuses full seal unless every required actual node is present."""
from pathlib import Path
import json,hashlib,re,sys
root=Path.cwd();sha=lambda b:hashlib.sha256(b).hexdigest();nodes={};dirs={}
source_stage=[root/'G33-upper2-right-v6-descendants-ready',root/'G33-upper2-left-v6-descendants-ready']
# Each upstream source and actual receipt must be exact. All known sources staged by actual immutable provider package.
sources={}
for p in source_stage:
 for f in ['PARENTS.json','cases.json']:
  for r in (json.load(open(p/f)).values() if f=='cases.json' else json.load(open(p/f))):
   rel=r.get('file',r.get('path'));q=p/rel;assert sha(q.read_bytes())==r['sha256'];sources[r['sha256']]=str(q.relative_to(root))
 for r in json.load(open(p/'ACTUAL-PREREQUISITES.json')):
  q=p/'actual-receipts'/r['dir'];old=dirs.get(r['source_sha256'])
  if old:assert old[1]['raw_sha256']==r['raw_sha256'],r
  else:dirs[r['source_sha256']]=(q,r)
for d in root.glob('accepted-*'):
 f=d/'ACTUAL-AUDIT.json'
 if not f.exists():continue
 a=json.load(open(f))
 if not a.get('source_sha256') or 'G33' not in d.name and 'g33' not in d.name:continue
 if a['source_sha256'] not in sources:continue
 # Some HF receipts retain metrics (not part of checked.sha256); verify all raw available.
 r={'dir':d.name,'source_sha256':a['source_sha256'],'raw_sha256':a['raw_sha256'],'ordered_ancestors':a['ordered_proposed_ancestor_sha256']}
 old=dirs.get(r['source_sha256'])
 if old:assert all(r['raw_sha256'].get(k)==v for k,v in old[1]['raw_sha256'].items()),r
 else:dirs[r['source_sha256']]=(d,r)
for digest,(q,r) in dirs.items():
 # Lower archived accepted instantiations predate fresh stage, but immutable source hashes remain exact in raw lineage.
 for f,h in r['raw_sha256'].items():assert sha((q/f).read_bytes())==h,(q,f)
 v=json.load(open(q/'verdict.json'));assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log']and not v['errors']
 ax=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert ax and all(set(x.strip()for x in a.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'}for a in ax)
 lin=json.load(open(q/'tests/lineage.json'));assert lin['sha256']==digest and lin['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not lin['present']
 anc=json.load(open(q/'tests/ancestors.json'));assert anc['ok'] and len(anc['checked'])==len(r['ordered_ancestors'])+4
 assert re.findall(r'(?m)^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text())==r['ordered_ancestors']
 assert 'Client exit 0'in (q/'check.log').read_text()
 for line in (q/'checked.sha256').read_text().splitlines():
  h,f=line.split(None,1);assert sha((q/f).read_bytes())==h
 key=Path(v['file']).stem
 # alternative prior sources must not produce two accepted competing reductions.
 assert key not in nodes,(key,nodes.get(key),digest)
 nodes[key]={'receipt':r['dir'],'source_sha256':digest,'verdict_sha256':r['raw_sha256']['verdict.json'],'subgoals':len(v.get('hypotheses',[])),'guard':'ok','axioms':sorted(set(x.strip()for a in ax for x in a.split(',')if x.strip())),'ordered_ancestors':r['ordered_ancestors'],'source_local_path':sources.get(digest)}
rootkey=next(k for k,v in nodes.items()if v['source_sha256'].startswith('aa153a5c'));seen={};missing=[]
def visit(k):
 assert k not in seen;v=nodes[k];seen[k]=v
 for i in range(1,v['subgoals']+1):
  t=k+f'.H{i}';choices=[x for x in (t,t+'.R1',t+'.R2',t+'.R3')if x in nodes];assert len(choices)<=1,(t,choices)
  if not choices:missing.append(t);continue
  ch=choices[0];assert nodes[ch]['ordered_ancestors']==v['ordered_ancestors']+[v['source_sha256']],ch;visit(ch)
visit(rootkey);print('G33 upper2 strict reachable actual',len(seen),'frontier missing',len(missing));print('\n'.join(missing))
if missing:sys.exit(3)
assert len(seen)==73 and sum(v['subgoals'] for v in seen.values())==72
for k,v in seen.items():v.pop('source_local_path',None)
q=root/'G33-upper2-whole73-closure.json'
q.write_text(json.dumps({'status':'Complete exact G33 upper2 chronology quarter only, not whole G33 donor','root':rootkey,'actual_nodes':len(seen),'actual_edges':72,'original_archived_packet_ops':198171,'original_midpoint_pivots':15,'dangling':[],'nodes':seen},indent=2)+'\n');print('WHOLE_G33_UPPER2',sha(q.read_bytes()))
