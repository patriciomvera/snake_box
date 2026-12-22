"""Extract the common body from the staged PAIR sources. No certificates are generated."""
import hashlib,json,sys
from pathlib import Path as P
here=P(__file__).resolve().parent
dest=P(sys.argv[1])
kit=here.parent.parent/'q7-terminal'
rows=json.loads((here.parent/'obligations.json').read_bytes())['rows']
cases=json.loads((kit/'cases.json').read_bytes())
keys=['C2.H2.H1','C3.H1.H1','C3.H2.H1','C3.H3.H1']
targets=[r['expression'] for r in rows if r['key'] in keys]
assert len(targets)==4 and len(set(targets))==1
assert ('def target : Prop :=\n  '+targets[0]+'\n') in (here/'Conditions.lean').read_text()
out=''
common=None
for r in rows:
    if not r['key'].startswith('PAIR.'): continue
    spec,=[t for t in cases.values() if t['target']==r['id']]
    src=(kit/spec['file']).read_bytes()
    assert hashlib.sha256(src).hexdigest()==spec['sha256']
    text=src.decode()
    body=text.split('import Mathlib\n\n',1)[1].split('open private ',1)[0].rstrip()
    if common is None:
        common=body
        out='import Spec\n\n'+body+'\n'
    assert common==body
    name=r['key'].replace('.','_')
    step=text.split('theorem OMA.solution : '+r['lean_target']+' := by',1)[1]
    step=step.replace('OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5','hc')
    out+='\nprivate def d'+name+' : Prop :=\n  '+r['expression']+'\n\ntheorem t'+name+' (hc : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) : d'+name+' := by'+step+'\n#print axioms t'+name+'\n'
assert out.count('#print axioms tPAIR_')==8
expected=(here/'Combined.sha256').read_text().split()[0]
assert hashlib.sha256(out.encode()).hexdigest()==expected
(dest/'Combined.lean').write_text(out)
print('Verified eight shared proof bodies and four identical 26-edge statements.')
