"""Package exact R21 source-only independent 32-packet eighth. No proof checking or dispatch."""
from pathlib import Path
import json,hashlib,re,sys
p=Path.cwd();sha=lambda b:hashlib.sha256(b).hexdigest();start=int(sys.argv[1]);assert start in range(32,256,32)
canonical=p.parent/'c6triangle-recovery-0000/R21-global-independent-eighth-roots-math-handoff';glob=json.load(open(canonical/'HANDOFF-MANIFEST.json'));oldparents=json.load(open(canonical/'PARENTS.json'));globcases=json.load(open(canonical/'cases.json'));plan=json.load(open(p.parent/'c6-r21-restored-0055/verify/monotone-next8-shared-catalogue-recovery/plan.json'));root=next(x for x in glob['records']if x['depth']==3 and x['archive_indices'][0]==next(y for y in plan['nodes']if y['kind']=='packed_transition_leaf'and y['lo_index']==[z for z in plan['nodes']if z['kind']=='packed_transition_leaf'][start]['lo_index'])['lo_index'])
out=p/f'R21-eighth-p{start:03d}-{start+31:03d}-math-handoff';out.mkdir(exist_ok=True);fmap={};parents={};selected=set();groups={};audits=[]
def add(rel,src,h=None):
 b=src.read_bytes();v=sha(b);assert h is None or h==v
 if rel in fmap:assert fmap[rel]==v;return
 q=out/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);fmap[rel]=v
rootStem=Path(root['file']).stem
for r in oldparents+list(globcases.values()):
 rel=r.get('path',r.get('file'));h=r['sha256'];stem=Path(rel).stem
 if rootStem==stem or rootStem.startswith(stem+'.'):
  add(rel,canonical/rel,h);parents[rel]=h
assert root['file'] in parents
for k in range(start,start+32,8):
 d=p/f'R21-shared-balanced-p{k:03d}-{k+7:03d}-source-only';a=json.load(open(d/'SOURCE-AUDIT.json'));assert a['startPacket']==k and a['endPacket']==k+7 and a['allExactInputAndOutputMaps'];audits.append(a)
 for rel,r in a['sourceFiles'].items():add(rel,d/rel,r['sha256']);selected.add(rel)
 groups[k]={'target':a['target'],'depth4Parent':a['prior'],'depth4ParentSourceSHA':a['priorSourceSHA'],'archiveOps':a['archiveOps'],'externalSeedCount':a['externalSeedCount'],'catalogueCount':a['catalogueCount'],'newCount':a['newCount'],'seedOccurrences':a['seedOccurrences'],'maxSourceBytes':a['maxSourceBytes']}
assert len(selected)==162 and not(selected & parents.keys()),len(selected)
cases={};by={}
for j,q in enumerate(sorted(selected,key=lambda q:(Path(q).stem.count('.'),q))):
 k=f'r21_eighth{start:03d}_{j:03d}';s=(out/q).read_text();stem=Path(q).stem;isr=q.startswith('reductions/');h=len(re.findall(r'(?m)^def H\d+\s*:',s)) if isr else 0;assert (isr and h in (2,3,4)) or (not isr and h==0);target=stem.rsplit('.',1)[0]if isr else stem
 anc=sorted([r for r in fmap if r!=q and r.startswith(('parents/','reductions/'))and stem.startswith(Path(r).stem+'.')],key=lambda r:Path(r).stem.count('.'));assert all(Path(b).stem.startswith(Path(a).stem+'.')for a,b in zip(anc,anc[1:]));cases[k]={'target':target,'file':q,'sha256':fmap[q],'subgoals':h,'inputs':anc,'ordered_proposed_ancestor_sha256':[fmap[r]for r in anc],'bytes':len(s.encode()),'pinned_lint_status':'PENDING_PREFLIGHT'};by[stem]=k
seen=set()
def visit(k,sub):
 assert k not in seen;seen.add(k);sub.append(k);r=cases[k];stem=Path(r['file']).stem
 for j in range(1,r['subgoals']+1):
  t=stem+'.H'+str(j);kk=[by[v]for v in (t,t+'.R1',t+'.R2',t+'.R3')if v in by];assert len(kk)==1,(t,kk);visit(kk[0],sub)
for i in (1,2):
 t=rootStem+'.H'+str(i);k=by[t+'.R1'];sub=[];visit(k,sub);assert len(sub)==81
assert len(seen)==162
depth4=sorted({by[g['depth4Parent']]for g in groups.values()});assert len(depth4)==2
for j,g in groups.items():
 k=by[g['target']+'.R1'];g['rootKey']=k;g['depth4ParentKey']=by[g['depth4Parent']];g['keys']=[q for q,r in cases.items()if Path(r['file']).stem.startswith(g['target']+'.R1')]
 assert len(g['keys'])==40
assert sum(g['archiveOps']for g in groups.values())+3==root['archive_ops']
def save(n,v):(out/n).write_text(json.dumps(v,indent=2)+'\n')
save('PARENTS.json',[{'path':q,'sha256':v}for q,v in sorted(parents.items(),key=lambda r:Path(r[0]).stem.count('.'))]);save('cases.json',cases);save('GROUPS.json',{'depth4_roots':depth4,'eight_packet_cohorts':groups,'closure_rule':'Two depth4 roots and both exact eight-packet subtree children each; first accepted eighth root already separate; no extra final gate.'})
save('HANDOFF-MANIFEST.json',{'status':'SOURCE_ONLY exact R21 independent canonical eighth; no checker; no private banks published','canonical_root':root,'canonical_root_ref':'1d17913718fe9b4a5326c949ac2f88d0055b08c1','canonical_root_actual_required':True,'private_normalization_manifest_sha256':sha((p/'R21/PRIVATE-NORMALIZED-PACKETS.json').read_bytes()),'source_emitter_sha256':sha((p/'emit-shared-balanced-eight.py').read_bytes()),'archive_sha256':glob['archive_sha256'],'exact_archive_ops':root['archive_ops'],'exact_internal_packet_ops':sum(g['archiveOps']for g in groups.values()),'three_canonical_pivots_preserved':True,'groups':groups,'source_candidate_count':len(cases),'actual_root_excluded':True,'all_exact_archive_maps':True,'max_source_bytes':max(c['bytes']for c in cases.values()),'sourceOnly':True})
(out/'emit-shared-balanced-eight.py').write_bytes((p/'emit-shared-balanced-eight.py').read_bytes());(out/'pack-r21-eighth-math-handoff.py').write_bytes(Path(__file__).read_bytes());(out/'SHA256SUMS').write_text(''.join(f'{sha(f.read_bytes())}  {f.relative_to(out)}\n'for f in sorted(out.rglob('*'))if f.is_file() and f.name!='SHA256SUMS'))
print(out,sha((out/'HANDOFF-MANIFEST.json').read_bytes()),len(cases),root['source_sha256'],root['archive_ops'])
