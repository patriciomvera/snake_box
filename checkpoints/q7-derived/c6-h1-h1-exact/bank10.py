from pathlib import Path
import re,hashlib,json
D=Path(__file__).resolve().parent/'derived'
cs=json.loads((D.parent/'derived.json').read_text())
old='G11cLLLLLLLLLLRRv9'
new=old[:-2]+'v10'
def read(k):
 return (D/(k+'.lean')).read_text()
s=read(old)
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
req=set(re.findall(r'Classical.choose_spec (OMA\.\w+\.\w+)',s))
names={}
defs=''
chain=['G11root','G11c','G11cL']+['G11c'+'L'*i+'v6'for i in range(2,10)]+['G11cLLLLLLLLLLv7','G11cLLLLLLLLLLRv7']
row=next(v for v in cs.values() if v[1] in [old,new])
for k in chain:
 x=read(k)
 assert hashlib.sha256(x.encode()).hexdigest() in row[5]
 ns=re.search(r'namespace (OMA\.R_\w+)',x)[1]
 for m in re.finditer(r'theorem (c6\w+) : ∃ b : Nat → Nat,\s*b = (\(fun .*?\))(?= := ⟨_| ∧\n  b 0)',x,re.S):
  q=ns+'.'+m[1]
  if q not in req:continue
  body=m[2]
  deps=[]
  def sub(r):
   t=r[1] if '.'in r[1] else ns+'.'+r[1]
   if t not in deps:deps.append(t)
   return names[t]
  body=re.sub(r'\(Classical.choose ([\w.]+)\)',sub,body)
  n='bank'+str(len(names))
  spec='(Classical.choose_spec '+q+').1' if m[1]=='c6RootBank' else 'Classical.choose_spec '+q
  names[q]=n
  defs+=opt+'def '+n+' : Nat → Nat := '+body+'\n'
  defs+=opt+'theorem '+n+'Eq : Classical.choose '+q+' = '+n+' := by\n  rw ['+','.join([spec]+[names[z]+'Eq' for z in deps])+'] <;> rfl\n'
assert set(names)==req,req-set(names)
inp,out=[names[z] for z in re.findall(r'noncomputable def \w+ \(i : Nat\) : Nat := \(Classical.choose ([\w.]+)\)',s)]
s=s[:s.index('def newAt')]+defs+f'def rawSeed (i : Nat) : Nat := {inp} (refAt i)\n'+s[s.index('def seedValue'):]
s=s[:s.index(opt+'theorem seedAll')]+opt+f'''theorem refBound : ∀ j : Fin 805, refAt j.val<8724 := by decide +kernel
theorem seedEq (i : Nat) (hi : i<805) : refAt i<8724 ∧ rawSeed i=rootMask (refAt i) := by
  refine ⟨refBound ⟨i,hi⟩,?_⟩
  unfold rootMask rawSeed
  rw [{inp}Eq]

'''+s[s.index(opt+'theorem seedOk'):]
s=s[:s.index('  unfold wantedMask\n')]+f'''  unfold wantedMask
  rw [{out}Eq]
  decide +kernel

'''+s[s.index('end C6NextNew'):]
assert not any(z in s for z in ['sorry','native_decide','seedCode','newAt'])
b=s.encode()
assert len(b)<=1850*1024
print(new,len(names),len(b),hashlib.sha256(b).hexdigest())
(D/(new+'.lean')).write_bytes(b)
