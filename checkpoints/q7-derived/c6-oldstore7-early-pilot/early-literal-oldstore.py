from pathlib import Path
import re,hashlib
for style in ['stock','official']:
 p=Path('oldstore7-'+style+'.lean');s=p.read_text()
 start=s.index('namespace Replay\n');end=s.index('end ReplayFast\n',start)+len('end ReplayFast\n');engine=s[start:end];s=s[:start]+s[end:]
 start=s.index('def evens : Nat → List Nat') if 'def evens : Nat → List Nat' in s else s.index('def evens : List Nat → List Nat')
 end=s.index('theorem evensSub',start);evens=s[start:end];s=s[:start]+s[end:]
 start=s.index('def mkStore : Nat → List Nat → Replay.Store');end=s.index('theorem mkClaims',start);mk=s[start:end];s=s[:start]+s[end:]
 start=s.index('private def rootWords : List Nat :=');end=s.index('\n',start)+1;words=s[start:end].replace('private def','def',1);s=s[:start]+s[end:]
 start=s.index('private def store : Replay.Store :=');end=s.index('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\ntheorem close',start);lit=s[start:end].replace('private def','def').replace('private theorem cert','theorem cert');s=s[:start]+s[end:]
 s=s.replace('namespace C6R7OldProjected\n','namespace C6R7OldProjected\nopen C6R7Literal\n',1)
 # Place exact historical engine and cert immediately after all imports, before expensive physical declarations.
 end=0
 for l in s.splitlines(keepends=True):
  if l.startswith('import '):end+=len(l)
  else:break
 early=engine+'\nnamespace C6Projection\n'+evens+mk+'end C6Projection\nnamespace C6R7Literal\n'+words+lit+'end C6R7Literal\n'
 s=s[:end]+early+s[end:]
 out=Path('oldstore7-early-'+style+'.lean');out.write_text(s)
 print(style,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
 assert len(s.encode())<524288
