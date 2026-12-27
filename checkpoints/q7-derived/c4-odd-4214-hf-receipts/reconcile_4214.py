from pathlib import Path
import json,hashlib,collections,sys
D=Path('.');sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();spec=json.loads((D/'pinned-spec.json').read_text());full=json.loads((D/'pinned-cases.json').read_text());old=json.loads((D/'prior220-reconciliation.json').read_text());P={r['key']:r for r in old['jobs']};nodes={k:v for k,v in full.items()if k.startswith('odd4_delivery4214')};assert len(nodes)==237 and len(P)==220;assert set(spec['cases']).isdisjoint(P) and set(spec['cases'])|set(P)==set(nodes);A={}
for shard,keys in spec['shards'].items():
 for k in keys:
  p=(D/'A-readback'/k if shard=='A' else D/k)/'independent-audit.json'
  if not p.exists():print('MISSING',k);continue
  a=json.loads(p.read_text());assert a['key']==k and a['shard']==shard and a['revision']==spec['revision'] and (a['source_sha256'],a['target'],a['subgoals'])==(nodes[k]['sha256'],nodes[k]['target'],nodes[k]['subgoals']);assert set(a['axioms'])<={'propext','Classical.choice','Quot.sound'}
  for f,h in a['verified_receipt_sha256'].items():assert sha(p.parent/f)==h,(k,f)
  A[k]={'shard':shard,'audit_sha256':sha(p),'receipt_revision':a.get('receipt_commit',sys.argv[1] if len(sys.argv)>1 else None),'receipt_path':f'checkpoints/q7-derived/codespace-c4-receipts/{k}' if shard=='A' else f'checkpoints/q7-derived/c4-odd-4214-hf-receipts/{k}.json','source_sha256':a['source_sha256'],'axioms':a['axioms'],'subgoals':a['subgoals']}
assert len(A)==17,sorted(set(spec['cases'])-set(A));T={v['target']:k for k,v in nodes.items()};assert len(T)==237;seen=set();children={}
def visit(k):
 assert k not in seen,k;seen.add(k);v=nodes[k];assert k in P or k in A
 children[k]=[T[v['target']+'.R1.H'+str(i)] for i in range(1,v['subgoals']+1)]
 for c in children[k]:visit(c)
visit('odd4_delivery4214');assert seen==set(nodes);leaves=sum(not b for b in children.values());reductions=len(children)-leaves;assert (leaves,reductions)==(178,59)
report={'result':'4214 exact registered proof subtree closed: every reduction and all recursively derived terminal proofs have accepted evidence. This is a local checker-delivery reconciliation, not upstream merge or complete original C4.H2.H1 acceptance.','source_revision':spec['revision'],'root_key':'odd4_delivery4214','root_target':nodes['odd4_delivery4214']['target'],'nodes':237,'terminal_proofs':leaves,'reductions':reductions,'previous_successful_jobs':220,'new_independently_recovered_full_receipts':17,'missing_targets':[],'prior220_evidence_revision':'50f896ad05f19df7548479d808100ed7a7043501','prior220_reconciliation_sha256':sha(D/'prior220-reconciliation.json'),'new_receipts':A,'exact_children':children,'subtree_nodes':{k:{'target':v['target'],'source_sha256':v['sha256'],'subgoals':v['subgoals'],'accepted_evidence':('prior_job_status:'+str(P[k]['id']) if k in P else 'verified_full_receipt:'+A[k]['shard'])}for k,v in nodes.items()}}
p=D/'4214-CLOSURE-AUDIT.json';p.write_text(json.dumps(report,indent=2)+'\n');print('EXACT_4214_CLOSED',len(nodes),leaves,reductions,sha(p))
