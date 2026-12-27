"""Generate the exact nine-donor C4 odd composition and the final import module.
Use the public case signatures as authoritative. All generated files are local.
"""
from pathlib import Path
import sys, re, hashlib, json
here=Path(__file__).resolve().parent
root=here.parents[2]/'q7-terminal'
cases=json.loads((root/'cases.json').read_text())
def signed(tag):
    v=cases['odd4_delivery'+tag]
    data=(root/v['file']).read_bytes()
    assert hashlib.sha256(data).hexdigest()==v['sha256']
    return data.decode()
out=Path(sys.argv[1]).resolve()
def namespace(s):return s.split('\nnamespace ')[1].splitlines()[0]
v=cases['odd4_delivery0']
ancestor=(root/v['inputs'][-1]).read_text()
target=namespace(ancestor)+'.H2'
assert v['target'].endswith('.H2')
assert v['target'].rsplit('.',1)[0].replace('.','_')==namespace(ancestor)[6:]
prop=ancestor.split('\ndef H2 : Prop :=',1)[1].split('\ntheorem main',1)[0].strip()
out.mkdir(exist_ok=True,parents=True)
s='import Std\n'+'def '+target+' : Prop :=\n'+prop+'\n'
base=namespace(signed('0'))
mods=[]
for k in ['0','4','42','422','4224','42242']:
    t=signed(k)
    t=t[t.index('namespace '):].replace(base,'DonorProof').replace('theorem OMA.solution :','theorem DonorProof.coverage :')
    t=t.replace('split_ifs at *',"(repeat' first | split at h | split)")
    s+='\n'+t
    if k!='42242':mods.append(t.splitlines()[0].split()[1])
types=[m+'.H'+str(i) for m,n in zip(mods,[3,1,1,3,1]) for i in range(1,n+1)]
expr='DonorProof.coverage'
for m,n in reversed(list(zip(mods,[3,1,1,3,1]))):
    expr='('+m+'.main '+' '.join('h'+str(types.index(m+'.H'+str(i))) for i in range(1,n+1))+' '+expr+')'
s+='\ntheorem DonorProof.assemble '+' '.join('(h'+str(i)+' : '+t+')' for i,t in enumerate(types))+' : '+target+' :=\n  '+expr+'\n#print axioms DonorProof.assemble\n#print axioms DonorProof.coverage\n'
(out/'SignedOdd.lean').write_text(s)
codes='012456 033455 112446 133445 012447 003456 013446 123444 344456'.split()
final='import SignedOdd\n'+''.join('import Discharge'+c+'\n' for c in codes)
final+='\ntheorem OMA.solution : '+target+' :=\n  DonorProof.assemble '+' '.join('discharge'+c for c in codes)+'\n#print axioms OMA.solution\n'
(out/'OriginalOdd.lean').write_text(final)
print(v['target'],hashlib.sha256(prop.encode()).hexdigest())

