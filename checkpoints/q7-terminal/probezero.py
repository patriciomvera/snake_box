import pathlib,hashlib,json
P=pathlib.Path
case=json.loads(P('cases.json').read_text())['c3_edge24_2']
s=P(case['file']).read_bytes()
assert hashlib.sha256(s).hexdigest()==case['sha256'] and len(s)<=524288
s=s.decode().split('\n',2)[2]
print('import Mathlib')
print(s[:s.index('section\nnamespace C3Low\nopen C3Affine')])
a=s.rindex('section\nnamespace C3Low',0,s.index('def leaf (v : C3Rank12.Node)'))
b=s.rindex('section\nnamespace C3Low',0,s.index('def r03 : State × Nat'))
print(s[a:b])
for n in ('c00','c01','c02'):print('#print axioms C3Low.'+n)
