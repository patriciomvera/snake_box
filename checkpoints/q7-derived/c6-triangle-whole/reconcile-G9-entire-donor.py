"""Strict source/receipt and exact genuine dependency traversal for complete G9 donor only.
No checker launch; refuses full seal unless every required actual node is present."""
from pathlib import Path
import json,hashlib,re,sys
root=Path.cwd();sha=lambda b:hashlib.sha256(b).hexdigest();nodes={};dirs={}
source_stage=[
 root/'G9-archive64-79-v5-sixtyfour-inherited-ready',
 root/'G9-upper-v6-root-pilot-ready',
 root/'G9-upper-v6-packet97-ancestor-chain-ready',
 root/'G9-upper-v6-packet97-two-terminal-pilot-ready',
 root/'G9-upper-v6-first-coherent-groups-ready',
 root/'G9-upper-v6-p100-inherited-indent-pilot-ready',
 root/'G9-upper-v6-unaffected-fresh-groups-ready',
 root/'G9-upper-v6-p98-inherited-ready',
 root/'G9-upper-v6-right-four-coherent-groups-ready',
 root/'G9-upper-v6-left-last-inherited-ready',
 root/'G9-upper-v6-final-zero-v2-ready']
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
 if not a.get('source_sha256') or 'G9' not in d.name and 'g9' not in d.name:continue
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
rootkey=next(k for k,v in nodes.items()if v['source_sha256'].startswith('3f007e0d'));seen={};missing=[]
def visit(k):
 assert k not in seen;v=nodes[k];seen[k]=v
 for i in range(1,v['subgoals']+1):
  t=k+f'.H{i}';choices=[x for x in (t,t+'.R1',t+'.R2',t+'.R3')if x in nodes];assert len(choices)<=1,(t,choices)
  if not choices:missing.append(t);continue
  ch=choices[0];assert nodes[ch]['ordered_ancestors']==v['ordered_ancestors']+[v['source_sha256']],ch;visit(ch)
visit(rootkey);print('G9 strict reachable actual',len(seen),'frontier missing',len(missing));print('\n'.join(missing))
if missing:sys.exit(3)
assert len(seen)==394,(len(seen),rootkey)
lower=json.load(open(root/'G9-whole-lower255-closure.json'));assert set(lower['nodes'])<=set(seen)
for k,v in lower['nodes'].items():assert v['source_sha256']==seen[k]['source_sha256'] and v['verdict_sha256']==seen[k]['verdict_sha256']
for k,v in seen.items():v.pop('source_local_path',None)
q=root/'G9-whole-donor394-closure.json'
q.write_text(json.dumps({'status':'Complete exact G9 donor only, original triangle collection still requires six other distinct donor families','root':rootkey,'actual_nodes':len(seen),'original_archived_packet_ops':682120,'original_midpoint_pivots':63,'dangling':[],'lower_actual_seal':'3783149fc58318c52ec06e2fc79e312caf3dbc5a','nodes':seen},indent=2)+'\n');print('WHOLE_G9',sha(q.read_bytes()))
