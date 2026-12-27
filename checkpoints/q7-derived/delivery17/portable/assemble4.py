"""Build the local 422 join from the signed 422, 4224 and coverage proofs.
Run after static4.py. No external module is permitted in an official leaf.
"""
from pathlib import Path
import json,sys,hashlib
here=Path(__file__).resolve().parent
root=here.parents[2]/'q7-terminal'
cases=json.loads((root/'cases.json').read_text())
def signed(tag):
    v=cases['odd4_delivery'+tag]
    data=(root/v['file']).read_bytes()
    assert hashlib.sha256(data).hexdigest()==v['sha256']
    return data.decode()
def ns(s):
    return s.split('\nnamespace ',1)[1].splitlines()[0]
def body(s):
    return s[s.index('namespace '):]
a,b,c=map(signed,('422','4224','42242'))
assert ns(b)==ns(a)+'_H4_R1'
assert c.startswith('import OMAReductions.'+ns(b)[4:]+'\n')
assert cases['odd4_delivery42242']['sha256']=='28574607b36823de36319f14b5a5ec1d5a9ac932a793a479bc76cdd84202416a'
# Use a separate namespace only for the bundled 422 and 4224 definitions.
# The target remains exactly the imported upstream H2 of the 42 reduction.
base=a.splitlines()[0]
goal='OMA.'+base.split('.',1)[1]+'.H2'
assert goal+' := by' in a
proof='\n'.join([base,'import Mathlib']+['import Discharge'+code for code in ('003456','013446','123444','344456')])+'\n'
proof+='\n'.join((body(a),body(b),body(c))).replace(ns(a),'Static422').replace('theorem OMA.solution :','theorem Static422.coverage :')
proof+='\n\ntheorem Static422.complete : '+goal+''' :=
  Static422.main discharge003456 discharge013446 discharge123444
    (Static422_H4_R1.main discharge344456 Static422.coverage)
#print axioms Static422.complete
'''
dest=Path(sys.argv[1])/'Complete422.lean'
dest.write_text(proof)
print(hashlib.sha256(proof.encode()).hexdigest(),dest)
