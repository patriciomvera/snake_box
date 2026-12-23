"""Make a local Lean timing input. No submission theorem or altered checker."""
import json,pathlib,sys,re,hashlib
p=pathlib.Path
r=json.loads(p('cases.json').read_text())[sys.argv[1]]
b=p(r['file']).read_bytes()
assert len(b)<=524288 and hashlib.sha256(b).hexdigest()==r['sha256']
print('import Mathlib')
def marker(name):
 print('run_cmd do IO.FS.withFile "Q24.times" .append fun h => do h.putStrLn (toString (← IO.monoMsNow) ++ " '+name+'")')
marker('start')
for l in b.decode().splitlines()[2:]:
 if l.startswith('theorem OMA.solution'):break
 print(l)
 m=re.match(r'def (bank24\d+|imgs\d+|r\d\d) :',l)
 if m:marker(m[1])
 if l.startswith('def available :='):marker('available')
marker('finish')
print('#print axioms C3Low.done')
