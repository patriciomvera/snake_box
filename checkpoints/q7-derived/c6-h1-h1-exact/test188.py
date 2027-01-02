from pathlib import Path
import re,hashlib,json,os,time,sys,subprocess
g=sys.argv[1]
D=Path('checkpoints/q7-derived/c6-h1-h1-exact/')
probe=json.loads((D/'probe188.json').read_text())[g]
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
def run(n,src):
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
 Path(n+'.lean').write_text(src)
 t=time.monotonic()
 q=subprocess.run(['/usr/bin/time','-f','RSS %M','lean','-s65536','-o',n+'.olean',n+'.lean'],capture_output=True,text=True,timeout=250)
 print('PHASE',g,n,len(src.encode()),round(time.monotonic()-t,3),q.returncode,q.stderr[-110:],flush=True)
 if q.returncode:
  print(q.stdout[:500],q.stdout[-300:]);sys.exit(1)
 if '#print axioms' in src:
  print('CHECK',q.stdout[-300:])
  assert 'sorryAx' not in q.stdout
os.environ['LEAN_PATH']=str(Path.cwd())
preamble='import Std\nset_option Elab.async false\n'
ancestor=preamble+'theorem witness188 (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨_,rfl⟩\n'
banks={}
for tag,pin in zip(['root','c','cL'],probe['pins']):
 b=(D/'derived'/(g+tag+'.lean')).read_bytes()
 assert hashlib.sha256(b).hexdigest()==pin
 text=b.decode()
 ns=re.search(r'namespace (OMA\.R_\w+)',text)[1]
 ancestor+='namespace '+ns+'\n'
 for m in re.finditer(r'theorem (c6\w+) : ∃ b : Nat → Nat,\s*b = (\(fun .*?\))(?= := ⟨_| ∧\n  b 0)',text,re.S):
  name=m[1];body=m[2]
  ancestor+=opt+'theorem '+name+' : ∃ b : Nat → Nat, b = '+body+' := by exact witness188 _\n'
  banks[ns+'.'+name]=body
 ancestor+='end '+ns+'\n'
assert len(banks)==6
run('Witnesses',ancestor)
for mode in ('Copy','Index'):
 s='import Witnesses\nset_option Elab.async false\n'
 s+='''def rhsOf {α : Sort u} {a b : α} (_ : a=b) : α := b
theorem rhsProof {α : Sort u} {a b : α} (e : a=b) : a = rhsOf e := e
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< ((v &&& 8191)-1)) ||| mkLits n (v >>> 13)
'''
 names={}
 for i,(key,body) in enumerate(banks.items()):
  name='bank'+str(i); names[key]=name
  ns=key.rsplit('.',1)[0]
  deps=[]
  def replace(m):
   k=m[1] if '.' in m[1] else ns+'.'+m[1]
   if k not in deps:deps.append(k)
   return names[k]
  expr=re.sub(r'\(Classical.choose ([\w.]+)\)',replace,body)
  eq='(Classical.choose_spec '+key+')'
  if not deps:
   data='rhsOf '+eq if mode=='Index' else expr
   term='rhsProof '+eq if mode=='Index' else eq
  else:
   binders=' '.join(names[k] for k in deps)
   s+=opt+f'def f{i} ({binders} : Nat → Nat) : Nat → Nat := '+expr+'\n'
   data=f'f{i} '+binders
   term='Eq.trans '+eq+' ('+('congrArg' if len(deps)==1 else 'congr')+' f'+str(i)+' '+ ' '.join(names[k]+'Eq' for k in deps)+')'
   if len(deps)==2:term=f'Eq.trans {eq} (congr (congrArg f{i} {names[deps[0]]}Eq) {names[deps[1]]}Eq)'
  s+=opt+f'noncomputable def {name} : Nat → Nat := {data}\n'
  s+=opt+f'theorem {name}Eq : Classical.choose {key} = {name} := {term}\n'
 run(mode,s)
 for depth,idx in [(1,2),(2,4)]:
  b='import '+mode+'\nset_option Elab.async false\n'
  for name,j in [('inputs',idx),('out',5)]:
   refs=probe[str(depth)][name]
   if not refs:continue
   ys=', '.join(f'mkLits 64 {v}' for k,v in refs)
   xs=', '.join(f'bank{j} {k}' for k,v in refs)
   b+=opt+f'theorem {name}Check : [{xs}] = [{ys}] := by decide +kernel\n'
   b+=f'#print axioms bank{j}Eq\n#print axioms {name}Check\n'
  run(mode+str(depth),b)
