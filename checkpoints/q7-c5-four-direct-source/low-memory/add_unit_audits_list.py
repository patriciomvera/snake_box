"""Audit all conditioned physical input units, including those not selected
by the trimmed direct proof. No new proof search."""
import json,hashlib
from pathlib import Path
import gen_direct_project as G
import os
p=Path(os.environ.get('DONOR_PROJECT','parallel-project'));s='import C5Physical\nimport RupReplay5\n'
for base,dname,D,xs in G.GROUPS:
 name=base+'Exact'+str(D[-1]);inp=json.load(open(Path(dname)/'conditioned-input-manifest.json'));units=inp['added_units']
 assert len(units)==74
 words=[G.word(G.mask([v]))for v in units]
 s+=f'namespace {name}UnitAudit\nopen Wedge CertFive Q7.FiveReach\ndef words : List Nat := {G.list_nat(words)}\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem sound {G.context(D,xs)} : ∀ w ∈ words, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
 s+='  intro w hw\n  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hw\n  rcases hw with '+'|'.join(['rfl']*len(units))+'\n'
 for v in units:s+='  · exact '+G.unit_expr(v,D)+'\n'
 s+=f'#print axioms sound\nend {name}UnitAudit\n'
b=s.encode();assert len(b)<512*1024
(p/'UnitAudit5.lean').write_bytes(b)
m=json.load(open(p/'MODULES.json'));m['modules']['UnitAudit5']={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
m['module_count']+=1;m['total_source_bytes']+=len(b);m['max_module_bytes']=max(m['max_module_bytes'],len(b));m['phases']['physical']+=1
(p/'MODULES.json').write_text(json.dumps(m,indent=2)+'\n')
r=(p/'BUILD-physical.txt').read_text().splitlines();r.insert(1,'UnitAudit5')
(p/'BUILD-physical.txt').write_text('\n'.join(r)+'\n')
(p/'BUILD-ORDER.txt').write_text(''.join((p/('BUILD-'+q+'.txt')).read_text()for q in ['engine','data','assembly','physical','final']))
print('all four exact 74-unit physical audit obligations',len(b),'bytes')
