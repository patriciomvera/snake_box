from pathlib import Path
import json,re,hashlib,shutil
p=Path('.');a=p/'literal-root-words-pending';d=p/'early-literal-pending';d.mkdir(exist_ok=True);(d/'proofs').mkdir(exist_ok=True);shutil.copytree(a/'reductions',d/'reductions',dirs_exist_ok=True)
cs=json.loads((a/'CASES.json').read_text())
def transform(s):
 start=s.index('namespace Replay\n');end=s.index('end ReplayFast\n',start)+len('end ReplayFast\n');engine=s[start:end];s=s[:start]+s[end:]
 start=s.index('def evens : List Nat → List Nat');end=s.index('theorem evensSub',start);evens=s[start:end];s=s[:start]+s[end:]
 start=s.index('def mkStore : Nat → List Nat → Replay.Store');end=s.index('theorem mkClaims',start);mk=s[start:end];s=s[:start]+s[end:]
 early=engine+'\nnamespace C6Projection\n'+evens+mk+'end C6Projection\n'
 ids=[int(n)for n in re.findall(r'^namespace Case(\d+)\n',s,re.M)]
 for j in ids:
  start=s.index(f'namespace Case{j}\n');end=s.index(f'end Case{j}\n',start)+len(f'end Case{j}\n');a=s[start:end]
  x=a.index('private def rootWords : List Nat :=');y=a.index('\n',x)+1;words=a[x:y].replace('private def','def',1);a=a[:x]+a[y:]
  x=a.index('private def store : Replay.Store :=');y=a.index('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\ntheorem close',x);lit=a[x:y].replace('private def','def').replace('private theorem cert','theorem cert')
  a=a[:x]+a[y:]
  # exact certified program unchanged; historical scoped recursion option retained.
  lit=lit.replace('set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem cert','set_option maxRecDepth 524288 in\nset_option maxHeartbeats 2000000000 in\ntheorem cert')
  a=a.replace(f'namespace Case{j}\n',f'namespace Case{j}\nopen C6R7LiteralCase{j}\n',1);s=s[:start]+a+s[end:]
  early+=f'namespace C6R7LiteralCase{j}\n'+words+lit+f'end C6R7LiteralCase{j}\n'
 end=0
 for l in s.splitlines(keepends=True):
  if l.startswith('import '):end+=len(l)
  else:break
 return s[:end]+early+s[end:]
for k,c in cs.items():
 p0=a/c['file'];s=p0.read_text();assert hashlib.sha256(s.encode()).hexdigest()==c['sha256'];out=transform(s);c['previousLiteralSha256']=c['sha256'];c['sha256']=hashlib.sha256(out.encode()).hexdigest();c['sourceBytes']=len(out.encode());assert c['sourceBytes']<=524288
 (d/c['file']).write_text(out);print(k,c['sourceBytes'],c['sha256'])
# Add independently kernel-accepted old seventh exact new source.
orig=json.loads(Path('mathlib-fixed-v2/CORRECTED-11-LEAVES.json').read_text())['pair6_common411_r3_h1_split_2'];q=Path('oldstore7-early-official.lean');shutil.copy2(q,d/orig['file']);orig['previousRejectedArchitectureSha256']='4ecfe8100cf7de32372953f59c8b84c326d03a4fdf0390418f426d28824d09c2';orig['sha256']=hashlib.sha256(q.read_bytes()).hexdigest();orig['sourceBytes']=q.stat().st_size;orig['stockKernelExitCode']=0;orig['stockAxioms']=['propext','Classical.choice','Quot.sound'];cs['pair6_common411_r3_h1_split_2']=orig
(d/'CASES.json').write_text(json.dumps(cs,indent=2)+'\n')
