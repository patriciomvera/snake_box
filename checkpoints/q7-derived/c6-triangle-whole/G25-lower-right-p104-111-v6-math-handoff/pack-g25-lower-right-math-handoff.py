"""Exact deterministic public proof-source packaging; no dispatch or checker verdict.
The original archive is private; only exact source, hashes and compact audit are published."""
from pathlib import Path
import json,hashlib,re,sys
p=Path.cwd();A=json.load(open('G25-FULL-LINEAGE.json'))['files'];sha=lambda x:hashlib.sha256(x).hexdigest();arc=p/'G25-original-archive';prior=p/'G25-final8-v6-math-handoff';assert sha((p/'G25-FULL-LINEAGE.json').read_bytes())=='626d2664306e9d1a9f4afad3f36037ca5492395dce6353d583dc3a8c8359d1de'
mode=sys.argv[1];canonical_mode=mode=='canonical';los=[]if canonical_mode else list(map(int,sys.argv[1:]));assert canonical_mode or all(64<=lo<=120 and lo%8==0 for lo in los)
name='G25-lower-right-canonical-prerequisites-math-handoff' if canonical_mode else 'G25-lower-right-p'+str(min(los))+'-'+str(max(los)+7)+'-v6-math-handoff'
out=p/name;out.mkdir(exist_ok=True);files={};parents={};cases={};group={}
def add(rel,src,h=None):
 b=src.read_bytes();d=sha(b);assert h is None or d==h
 if rel in files:assert files[rel]==d;return
 q=out/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);files[rel]=d
def add_arch(i):
 r=A[i];add(r['file'],arc/r['file'],r['sha256']);return r['file']
for r in json.load(open(prior/'PARENTS.json')):
 q=r['path'];
 if q==A[129]['file']:
  q=A[2]['file'];add(q,arc/q,A[2]['sha256']);parents[q]=files[q]
 else:add(q,prior/q,r['sha256']);parents[q]=files[q]
def add_parent(i):
 q=add_arch(i);parents[q]=files[q]
selected=[]
if canonical_mode:
 for i,r in enumerate(A[:256]):
  if i==66 or (len(r['ordered_relative_ancestors'])in(3,4) and A[66]['file']in r['ordered_relative_ancestors']):selected.append(add_arch(i))
 assert len(selected)==7
else:
 for lo in los:
  leaf=A[256+lo];a5=leaf['ordered_relative_ancestors'];idx=[next(i for i,r in enumerate(A[:256]) if r['file']==q)for q in a5[2:5]]
  for i in idx:add_parent(i)
  top=next(i for i,r in enumerate(A[:256])if r['file']==a5[5]);sources=[]
  for d in (p/f'G25-p{lo}-{lo+7}-shared-v6-source-only',p/f'G25-p{lo}-{lo+7}-v6-all-packets-source-only'):
   for f in sorted(d.rglob('*.lean')):
    q=str(f.relative_to(d));add(q,f);sources.append(q)
  assert len(sources)==39,(lo,len(sources))
  selected.extend(sources);group[lo]={'root_source':A[top]['file'],'sources':sources,'canonical_ancestor_archive_indices':idx,'canonical_ancestor_sha256':[A[i]['sha256']for i in idx]}
for q in selected:
 if q in parents:raise ValueError('source claim overlaps parent: '+q)
for j,q in enumerate(sorted(selected,key=lambda q:(Path(q).stem.count('.'),q))):
 k=('g25canonical_' if canonical_mode else f'g25v6_p{min(los)}_')+str(j).zfill(3);s=(out/q).read_text();stem=Path(q).stem;isr=q.startswith('reductions/');target=stem.rsplit('.',1)[0]if isr else stem;h=len(re.findall(r'(?m)^def H\d+\s*:',s))if isr else 0
 assert h in(0,2,3,4) and (h>0)==isr
 anc=sorted([r for r in files if r!=q and (r.startswith('reductions/')or r.startswith('parents/'))and stem.startswith(Path(r).stem+'.')],key=lambda r:Path(r).stem.count('.'))
 assert all(Path(y).stem.startswith(Path(x).stem+'.')for x,y in zip(anc,anc[1:]))
 cases[k]={'target':target,'file':q,'sha256':files[q],'bytes':len(s.encode()),'subgoals':h,'inputs':anc,'ordered_proposed_ancestor_sha256':[files[r]for r in anc],'pinned_lint_status':'PENDING_PREFLIGHT'}
by={Path(c['file']).stem:k for k,c in cases.items()}
if canonical_mode:
 group={'G25_lower_right_canonical_7':{'keys_topological':list(cases),'note':'Conditional exact archive parents for lower-right p64–127 only. Historical altered p0–63 direct-map target prefix explicitly excluded; never recheck already accepted or active.'}}
 metrics={'canonical_source_nodes':7,'canonical_archive_indices':sorted(next(i for i,r in enumerate(A)if r['file']==c['file'])for c in cases.values()),'selected_old_exact_source_sha256':[c['sha256']for c in cases.values()]}
else:
 metrics=[]
 for lo,g in group.items():
  root=by[Path(g['root_source']).stem];seen=[]
  def visit(k):
   assert k not in seen;seen.append(k);c=cases[k];stem=Path(c['file']).stem
   for i in range(1,c['subgoals']+1):
    t=stem+'.H'+str(i);ks=[by[v]for v in [t,t+'.R1',t+'.R2',t+'.R3']if v in by];assert len(ks)==1;visit(ks[0])
  visit(root);assert len(seen)==39 and sum(cases[k]['subgoals']for k in seen)==38
  P=[json.load(open(p/f'G25-p{lo}-{lo+7}-v6-all-packets-source-only'/f'PACKET{i}-AUDIT.json'))for i in range(lo,lo+8)]
  M=json.load(open(p/f'G25-p{lo}-{lo+7}-shared-v6-source-only'/'SOURCE-AUDIT.json'))['rows']
  assert all(r['archived_roundtrip']['all_outputs_equal'] and r['archived_roundtrip']['all_tokens_same_order'] for r in P)
  g.update(root=root,keys_preorder=seen,mandatory_prior_actual_source_shas=[parents[q]for q in cases[root]['inputs']],root_source_sha256=cases[root]['sha256']);g.pop('sources')
  metrics.append({'archive_packets':list(range(lo,lo+8)),'root_key':root,'root_sha256':cases[root]['sha256'],'root_source_bytes':cases[root]['bytes'],'new_actual_nodes_required':39,'archive_ops':sum(r['summary']['exact_ops']for r in P),'original_pivots':7,'old_bank_rows':sum(r['count']for r in M),'distinct_catalogue_masks':M[0]['catalogue_size'],'shared_catalogue_sha256':M[0]['catalogue_sha256'],'old_source_bytes':sum(r['original']['bytes']for r in P)+sum(A[r['archive_index']]['bytes']for r in M),'new_source_bytes':sum(cases[k]['bytes']for k in seen),'new_max_source_bytes':max(cases[k]['bytes']for k in seen),'all_original_H_main_bytes_exact':all(r['all_H_main_bytes_exact']for r in M),'archive_roundtrip':[{ 'original_source_sha256':r['original']['sha256'],'summary':r['summary'],'roundtrip':r['archived_roundtrip'],'records':r['records']}for r in P],'bank_audit':M})
for q in ['prepare-g25-lower-right-v6-packets.py','emit-g25-lower-right-shared-catalog-v6.py','emit-g25-lower-right-v6-packets.py','pack-g25-lower-right-math-handoff.py']:add(q,p/q)
def write(n,v):(out/n).write_text(json.dumps(v,indent=2)+'\n')
write('PARENTS.json',[{'path':q,'sha256':h}for q,h in sorted(parents.items(),key=lambda r:Path(r[0]).stem.count('.'))]);write('cases.json',cases);write('GROUPS.json',group);write('HANDOFF-MANIFEST.json',{'format':'Q7 deterministic source-only math handoff v1','status':'No new kernel, lint/dry pending for designated specialists','checker_rev':'26b4f6bc54ca49aa93a9f51111849daac01d9519','archive_sha256s':{'partial':'5a8a354a53b6977e1e59e86c64722f6597057f9f3f5d25300610034f6befe07a','remainder':'d7d9860ea09742afe11246726b5a81ad6e2032cb3f26a4963e342afe0df5a3c2','full_lineage':'626d2664306e9d1a9f4afad3f36037ca5492395dce6353d583dc3a8c8359d1de'},'prior_final8_handoff':'95017e39eb747b3b749948e7a9696a292f5f18c1','canonical_ancestor_owner':'This lower-right canonical prerequisite package owns7 new source candidates; all disjoint prior p0–63 direct-map accepted source prefix and upper half; parent references are not additional claims. All conditionally require strict actual raw or authorized exact check of unaccepted source.','exact_math_metrics':metrics,'source_only':True})
(out/'SHA256SUMS').write_text(''.join(f'{sha(f.read_bytes())}  {f.relative_to(out)}\n'for f in sorted(out.rglob('*'))if f.is_file()and f.name!='SHA256SUMS'))
print(name,len(cases),len(list(out.rglob('*.lean'))),sha((out/'HANDOFF-MANIFEST.json').read_bytes()))
