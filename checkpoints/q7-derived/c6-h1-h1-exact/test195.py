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
  ancestor+=opt+'theorem '+name+' : ∃ b : Nat → Nat, b = '+body+(' ∧ True := ⟨_,rfl,trivial⟩\n' if name=='c6RootBank' else ' := by exact witness188 _\n')
  banks[ns+'.'+name]=body
 ancestor+='end '+ns+'\n'
assert len(banks)==6
run('Witnesses',ancestor)
names=list(banks)
def eqs(name):
 deps=[]
 def visit(q):
  if q in deps:return
  deps.append(q)
  for k in re.findall(r'\(Classical.choose ([\w.]+)\)',banks[q]):visit(k if '.' in k else q.rsplit('.',1)[0]+'.'+k)
 visit(name)
 return ', '.join('(Classical.choose_spec '+q+').1' if q.endswith('.c6RootBank') else 'Classical.choose_spec '+q for q in deps)
def table(values):
 w=max(1,max(values).bit_length())
 e=hex(sum(x<<(w*j) for j,x in enumerate(values)))
 return f'(fun i : Nat => ({e} >>> ({w}*i)) &&& {hex((1<<w)-1)})'
lit='(Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ r v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| r (v >>> 13)) 64)'
h='import Witnesses\nset_option Elab.async false\n'
b='import Hot\nset_option Elab.async false\n'
for name,depth,j in [('seedA',1,2),('seedB',2,4),('output',2,5)]:
 refs=probe[str(depth)]['out' if j==5 else 'inputs']
 def convert(v):
  z=int(v,16)
  return sum(((z>>(13*k)&8191)-1)<<(13*k) for k in range((z.bit_length()+12)//13))
 keys=[x for x,v in refs]
 codes=[convert(v) for x,v in refs]
 n=len(refs)
 perm=[(19*i+7)%n for i in range(n)]
 assert len(set(perm))==n
 I,C=table(keys),table(codes)
 h+=opt+f'''theorem {name}Hot : ∀ j : Fin {n}, (Classical.choose {names[j]}) ({I} j.val) = {lit} ({C} j.val) := by
  rw [{eqs(names[j])}]
  decide +kernel
'''
 b+=f'''def {name}I := {table([keys[i] for i in perm])}
def {name}C := {table([codes[i] for i in perm])}
def {name}P := {table(perm)}
'''
 b+=opt+f'''theorem {name}Route : ∀ j : Fin {n}, {name}P j.val < {n} ∧
    {name}I j.val = {I} ({name}P j.val) ∧ {name}C j.val = {C} ({name}P j.val) := by decide +kernel
'''
 b+=opt+f'''theorem {name}Result (k : Fin {n}) :
    (Classical.choose {names[j]}) ({name}I k.val) = {lit} ({name}C k.val) := by
  obtain ⟨hb,hi,hc⟩ := {name}Route k
  rw [hi,hc]
  exact {name}Hot ⟨_,hb⟩
#print axioms {name}Result
'''
run('Hot',h)
run('Transport',b)
