#!/usr/bin/env python3
"""Physical source-only PLAN of exactly one new C6.H2.H2 root.
No Lean/kernel/checker, no network or launch. Historical parent receipts direct public logs.
"""
from pathlib import Path
import hashlib,json,gzip,base64,re,sys
P=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def read(rel,expected):
 p=P/rel; b=p.read_bytes();assert sha(b)==expected,(rel,sha(b),expected);return b
m=json.loads((P/'PLAN-SPEC.json').read_text())
assert m['sourceOnly'] and m['root']['target']=="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2"
f=m['root']; old=m['parents']; assert len(old)==2 and [x['sourceSHA256']for x in old]==['2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a','885ba34e164f7fe02199a56efd898d9da7ac1a4237612a6ec7c076bae121a7cc']
assert f['sourceSHA256']=='fd26b3e50c1686785b42de7a8b1ed73cae1dccb113fa64d871926d8fafed4f1c'
for j,x in enumerate(old):
 b=read(x['file'],x['sourceSHA256'])
 if j:assert b.splitlines()[0].decode()=='import OMAReductions.R_'+Path(old[0]['file']).stem.replace('.','_')
b=read(f['file'],f['sourceSHA256']);assert b.splitlines()[0].decode()=='import OMAReductions.R_'+Path(old[1]['file']).stem.replace('.','_')
assert len(b)<=524288
# exact direct published receipt and provider job output for c6 upstream reduction.
s=json.loads(read('raw/c6-status.json',m['rawSHA256']['raw/c6-status.json']))
assert s['sha256']==old[0]['sourceSHA256'] and s['source_commit']=='3bb99fbad946c2a6ef6141a8fcac65027d53dea7' and s['verdict']=='accepted' and s['checked_on']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and s['hypotheses']==3 and set(s['axioms'])=={'propext','Classical.choice','Quot.sound'}
assert s['target']=='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2' and s['workflow']==51066967933 and s['job_id']==157677448410
for path in ['raw/c6-check.log','raw/c6-provider-job-excerpt.log']:
 log=read(path,m['rawSHA256'][path]).decode()
 assert 'ACCEPTED:'in log and 'Client exit 0'in log and 'OMA guard: ok'in log and s['theorem']in log and all(x in log for x in s['axioms'])
# c6_fork direct provider PUBLIC_VERDICT, exact compressed marker and raw independent ancestry.
raw=read('raw/c6_fork-verdict.json',m['rawSHA256']['raw/c6_fork-verdict.json']);assert sha(raw)=='bd597b50d36dbedf164df698231bf5ee35e82d41614a26d6903c9db60462d7d7'
marker=read('raw/c6_fork-PUBLIC_VERDICT.b64',m['rawSHA256']['raw/c6_fork-PUBLIC_VERDICT.b64']);assert gzip.decompress(base64.b64decode(marker.strip(),validate=True))==raw
v=json.loads(raw);assert v['ok'] and v['verdict']=='accepted' and v['type']=='reduction' and len(v['hypotheses'])==2 and 'OMA guard: ok'in v['log']
assert v['target']=='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2' and v['problem']==Path(old[1]['file']).stem
assert set(re.search(r'depends on axioms: \[([^\]]*)\]',v['log'])[1].replace('\n','').replace(' ','').split(','))=={'propext','Classical.choice','Quot.sound'}
log=read('raw/c6_fork-provider-job-excerpt.log',m['rawSHA256']['raw/c6_fork-provider-job-excerpt.log']).decode()
assert 'Proposed ancestor '+Path(old[0]['file']).name+' '+old[0]['sourceSHA256'] in log and 'Client exit 0'in log and 'PUBLIC_VERDICT c6_fork '+marker.decode().strip() in log
# exact pinned actual static lint root result; no kernel.
lint=json.loads(read('raw/root-static-lint.json',m['rawSHA256']['raw/root-static-lint.json']))
assert lint['file']==f['file'] and lint['ok'] and lint['type']=='reduction' and len(lint['hypotheses'])==4
assert [sha(x.strip().encode())for x in lint['hypotheses']]==m['hypothesisSHAs'] and [len(x.strip())for x in lint['hypotheses']]==[1468,671,672,1993]
assert m['artifactZIPBytesVerified']==False and m['strictRawPrerequisiteGateReady']==False
print('Q7_C6_H2H2_ROOT_CONDITIONAL_PHYSICAL_PLAN_PASS',f['target'],f['sourceSHA256'],*(x['sourceSHA256']for x in old))
print('PARENTS_INDEPENDENT_ACTUAL_DIRECT_JOB_LOGS_AND_PUBLISHED_RECEIPT; ARTIFACT_ZIP_FULL_RAW_NOT_VERIFIED')
print('STRICT_RAW_PREREQUISITE_GATE_HELD; NO_RUNTIME; REQUIRE_AUTHORIZED_ARTIFACT_EVIDENCE_AND_PARENT_ALLOCATION')
