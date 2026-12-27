#!/usr/bin/env python3
"""Stage one explicit fresh-dedup scope from the immutable exact root34 source bank.
No network, no Lean, no checker changes, no automatic launch. Caller MUST derive blocked
old-node IDs from latest accepted/active ledger and obtain approval for any actual runtime."""
import hashlib,json,pathlib,sys,shutil
def sha(b):return hashlib.sha256(b).hexdigest()
if len(sys.argv)!=4:raise SystemExit('usage BANK_CHECKOUT SCOPE_JSON NEW_PKG_DIR')
root,scopepath,pkg=map(pathlib.Path,sys.argv[1:]);scope=json.loads(scopepath.read_bytes())
idxbytes=(root/'SOURCE-BANK-INDEX.json').read_bytes();planbytes=(root/'PLANS.json').read_bytes()
assert sha(idxbytes)==scope['sourceBankIndexSHA'] and sha(planbytes)==scope['plansSHA']
idx=json.loads(idxbytes);plans=json.loads(planbytes)
plan=plans[scope['plan']]
if scope['plan']=='conservative':assert all(v['ops']<=30000 for v in plan['caseInfo'].values())
blocked=set(scope['acceptedOldKeys'])|set(scope['activeOldKeys'])
assert scope['ledgerRef'] and scope['selectedShards']
shards=scope['selectedShards'];keys=[];seenOld=set()
for s in shards:
 assert s['keys'] and len(s['keys'])<=7 and len(set(s['keys']))==len(s['keys'])
 assert s['ops']==sum(plan['caseInfo'][k]['ops'] for k in s['keys'])<=60000
 for k in s['keys']:
  assert k in plan['cases'] and k not in keys
  old=set(plan['selectedGroups'][k]['nodes']) if k in plan['selectedGroups'] else {k}
  assert not old&(blocked|seenOld),k
  seenOld.update(old);keys.append(k)
assert len({s['id'] for s in shards})==len(shards)
pkg.mkdir(parents=True,exist_ok=False)
cases={k:plan['cases'][k] for k in keys}
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt']
files=set(tools)|{p for c in cases.values() for p in [c['file'],*c['inputs']]}
hashes={}
for p in sorted(files):
 src=root/'bank'/p;b=src.read_bytes();h=idx['files'][p]['sha']
 assert sha(b)==h,p
 out=pkg/p;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b);hashes[p]=h
for k,c in cases.items():
 x=plan['caseInfo'][k]
 assert c['sha256']==hashes[c['file']]==x['sourceSHA'] and sha(''.join(hashes[p]+'\n' for p in c['inputs']).encode())==x['ancestorDigest'],k
(pkg/'cases.json').write_bytes((json.dumps(cases,indent=2)+'\n').encode())
(pkg/'shards.json').write_bytes((json.dumps(dict(root=idx['root'],shards=shards,scope=scope),indent=2)+'\n').encode())
for p in ['cases.json','shards.json']:hashes[p]=sha((pkg/p).read_bytes())
(pkg/'SHA256SUMS').write_bytes(''.join(h+'  '+p+'\n' for p,h in sorted(hashes.items())).encode())
(pkg/'SCOPE-COVERAGE.json').write_text(json.dumps(dict(ledgerRef=scope['ledgerRef'],sourceBankIndexSHA=scope['sourceBankIndexSHA'],selectedPlan=scope['plan'],selectedKeys=keys,coveredOldNodes=sorted(seenOld),checkerPending=True),indent=2)+'\n')
print(json.dumps(dict(candidates=len(keys),warmShards=len(shards),coveredOldNodes=len(seenOld),checksumsSHA=sha((pkg/'SHA256SUMS').read_bytes()),shardsSHA=sha((pkg/'shards.json').read_bytes()),checkerExecuted=False)))
