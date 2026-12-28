#!/usr/bin/env python3
"""Reuse the exact prior kernel-checked triangle H1→H2 normalization.
No new mathematical proof search; same physical donor collection; dormant."""
from pathlib import Path
import re,subprocess,hashlib,json,os
p=Path(__file__).resolve().parent;base=p.parent.parent/'lintbase'
a=p.parent/'Q7-C6-five-groups-source-pending.tar.zst'
parent='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1'
root1=parent+'.H1.R1';root2=parent+'.H2.R1'
ns=lambda t:'OMA.R_'+t.replace('.','_')
rn1=ns(root1);rn2=ns(root2)
old=(p/'reductions'/(parent+'.lean')).read_text()
h1old=old.split('def H1 : Prop :=\n',1)[1].split('\ndef H2',1)[0].strip()
h2old=old.split('def H2 : Prop :=\n',1)[1].split('\ntheorem support',1)[0].strip()
assert h1old.replace('[7, 9, 11, 25, 33]','[3, 15, 24, 27, 31, 35, 39]')==h2old
src=(p/'reductions'/(root1+'.lean')).read_text()
new=src.replace(rn1,rn2).replace('[7, 9, 11, 25, 33]','[3, 15, 24, 27, 31, 35, 39]').replace(' → '+ns(parent)+'.H1 :=',' → '+ns(parent)+'.H2 :=')
assert new.count('theorem main : H1 → H2 → '+ns(parent)+'.H2 :=')==1
# Same exact theorem-only witnesses/collection; equality of the existential
# propositions (and choice of proof-irrelevant witness) is independently auditable.
(p/'reductions'/(root2+'.lean')).write_text(new)
g=(p/'reductions'/(root1+'.H2.R1.lean')).read_text().replace(rn1,rn2).replace(root1.replace('.','_'),root2.replace('.','_'))
(p/'reductions'/(root2+'.H2.R1.lean')).write_text(g)
geo=(p/'proofs'/(root1+'.H1.lean')).read_text().replace(root1.replace('.','_'),root2.replace('.','_'))
reuse=subprocess.check_output(['tar','--zstd','-xOf',str(a),'TriangleReuseOnly.lean']).decode()
assert h1old==reuse.split('def TriH1 : Prop :=\n',1)[1].split('\ndef TriH2',1)[0].strip()
assert h2old==reuse.split('def TriH2 : Prop :=\n',1)[1].split('\ntheorem triReuse',1)[0].strip()
reuse='\n'.join(x for x in reuse.splitlines()if not x.startswith(('import ','#print axioms')))+'\n'
idx=geo.index('theorem OMA.solution : '+rn2+'.H1 := by')
lead=geo[:idx];tail=geo[idx:].split('  by_contra no\n',1)
assert len(tail)==2
body=tail[0].split('\n',1)[1]+tail[1]
# Move the existing H1 geometry reasoning into the conditional proof of TriH1.
# This is a terminal proof (ordinary defs permitted) and imports only true parent.
noExpr=f'¬ (∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose {rn2}.physicalCore) z w d ∧ ∃ j : Fin 51, ((Classical.choose {rn2}.donorSet)[j.val]?.getD []) ⊆ d)'
geo2=lead+reuse+f'''
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem triH1OfNoDonor (no : {noExpr}) : TriH1 := by
'''+body+f'''
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : {rn2}.H1 := by
  intro edge s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  by_contra no
  exact triReuse (triH1OfNoDonor no) s q inj adj a b c d e f g sum hb hc hd he hf shape p0 p40 p48 n hn pn
'''
(p/'proofs'/(root2+'.H1.lean')).write_text(geo2)
files=[p/'reductions'/(root2+'.lean'),p/'reductions'/(root2+'.H2.R1.lean'),p/'proofs'/(root2+'.H1.lean')]
aud=[]
for path in files:
 f=str(path.relative_to(p));b=path.read_bytes();assert len(b)<=524288
 j=subprocess.run(['python','-I',str(base/'tools/lint.py'),f,str(base/'data/catalog.json')],cwd=p,env=dict(os.environ,OMA_LINT_BASE_FILES='/dev/null',OMA_LINT_MERGED='1'),capture_output=True,text=True)
 j=json.loads(j.stdout);assert j['ok'],j
 aud.append({'file':f,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'target':j['target'],'H_count':len(j.get('hypotheses',[]))})
# Exact proposition comparison for bank H2 (same existential theorem definitions up
# to own namespace, no new data or arbitrary sibling imports). Kernel/official
# twin admission is separate and must be verified, not presumed.
bank1=src.split('def H2 : Prop :=\n',1)[1].split('\ntheorem main',1)[0]
bank2=new.split('def H2 : Prop :=\n',1)[1].split('\ntheorem main',1)[0]
assert bank1==bank2
(p/'H2-REUSE-SOURCE-AUDIT.json').write_text(json.dumps({'status':'source-only, exact H1/H2 prior normalization and same collection statement; no new kernel/twin admission','same_bank_H2_body_bytes':len(bank1.encode()),'bank_statement_sha256':hashlib.sha256(bank1.encode()).hexdigest(),'files':aud},indent=2)+'\n')
print(json.dumps(aud,indent=2),'same bank H2 exact body:',len(bank1.encode()))
