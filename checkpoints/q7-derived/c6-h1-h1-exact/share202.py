import os,sys,re,time,json,gzip,hashlib,base64,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
A={k:v for letter in 'LR' for k,v in json.loads((D/f'G7-D6-V17-{letter}.json').read_bytes()).items()}
H=lambda b:hashlib.sha256(b).hexdigest()
unpack=lambda v:gzip.decompress(base64.b64decode(v[-1],validate=True))
cs=json.loads((D/'derived.json').read_bytes())
catalog={v[2]:D/'derived'/(v[1]+'.lean') for v in cs.values()}
for v in A.values():
 catalog[v[3]]=unpack(v)
 assert H(catalog[v[3]])==v[3]
def read(pin):
 b=catalog[pin]
 if isinstance(b,Path):b=b.read_bytes()
 assert H(b)==pin
 return b.decode()
P,rw,refs,pairs=json.loads((D/'G7-198-refs.json').read_text())
assert [k for k,c in pairs]==refs['LLL'] and len(set(refs['LLL']))==1979
assert sum(len(set(r)&set(refs['LLL'])) for r in refs.values())==6643
old=read(A['LLL'][3])
assert H(old.encode())=='2725d9bdecd993fa8fcc52009290b7bc708f198b5486542a000b0de198c2d5c4'
ns='OMA.R_'+A[''][0].replace('.','_')
parent=read(A[''][3])
assert parent.endswith('end '+ns+'\n')
opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
def table(values):
 w=max(1,max(values).bit_length())
 e=hex(sum(x<<(w*j) for j,x in enumerate(values)))
 return f'(fun i : Nat => ({e} >>> ({w}*i)) &&& {hex((1<<w)-1)})'
lit='(Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ r v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| r (v >>> 13)) 64)'

rec=lit[1:-4]
assert '('+rec+' 64)'==lit
lemma=opt+f'''theorem fromPacked (n v : Nat) : {rec} n v = mkLits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change (if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| {rec} n (v >>> 13)) = _
    rw [ih, mkLits]
'''
pages=[];bridges=[]
for x in range(0,len(pairs),64):
 p=pairs[x:x+64]
 n=len(p)
 I=table([k for k,v in p]);C=table([int(v,16) for k,v in p])
 pages.append(opt+f'''theorem shared{x} : ∀ j : Fin {n}, (Classical.choose {P}) ({I} j.val) = {lit} ({C} j.val) := by
  rw [{rw}]
  decide +kernel
''')
 bridges.append(opt+f'''theorem routeShared{x} : ∀ j : Fin {n}, refAt ({x}+j.val) = {I} j.val ∧ seedCode ({x}+j.val) = {C} j.val := by decide +kernel
'''+opt+f'''theorem seedPage{x} : ∀ j : Fin {n}, rawSeed ({x}+j.val) = bank11 (refAt ({x}+j.val)) := by
  intro j
  have e := {ns}.shared{x} j
  change orig11 ({I} j.val) = {lit} ({C} j.val) at e
  rw [bank11Eq] at e
  obtain ⟨hi,hc⟩ := routeShared{x} j
  unfold rawSeed
  rw [hi,hc,← fromPacked]
  exact e.symm
''')
i=old.index(opt+'theorem seedPage0 ')
j=old.index(opt+'theorem seedBridge ')
src=old[:i]+lemma+''.join(bridges)+old[j:]
par=parent[:-len('end '+ns+'\n')]+''.join(pages)+'end '+ns+'\n'
for k,z in [('',par),('LLL',src)]:
 prev=A[k][3]
 b=z.encode()
 assert len(b)<=1024*(512 if not k else 1850)
 assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide)\b|#eval',z)
 A[k][3:]=[H(b),len(b),base64.b64encode(gzip.compress(b,mtime=0)).decode()]
 for v in A.values():v[1][:]=[H(b) if h==prev else h for h in v[1]]
 print('CANDIDATE',k or 'parent',H(b),len(b),flush=True)
assert src[src.index(opt+'theorem seedBridge '):]==old[j:]
assert src[:i]==old[:i] and par.replace(''.join(pages),'')==parent
assert all(A[''][3] in v[1] for k,v in A.items() if k)


def sibling(code):
 s=read(A[code][3])
 bank=int(re.search(r'def rootMask .*:= orig(\d+) i',s)[1])
 u=bank
 prefix=''
 while u!=11:
  r=re.search(rf'def route{u} \(bank(\d+) bank\d+ : Nat → Nat\) : Nat → Nat := \(fun i : Nat => if i<(\d+) then bank\1 i else',s)
  assert r and int(r[2])>=9762,(u,code)
  prefix+=f'  unfold bank{u} route{u}\n  rw [if_pos (show i<{r[2]} by omega)]\n'
  u=int(r[1])
 slots={key:j for j,(key,_) in enumerate(pairs)}
 ks=[slots.get(key,1979) for key in refs[code]]
 assert all(k<9762 for k in slots)
 def build(a,b,indent):
  if b==a+1:
   lo=64*a
   return f'pageData{lo} (i-{lo})',indent+f'exact viaPage{lo} ⟨i-{lo},by omega⟩\n'
  m=(a+b)//2
  L,pl=build(a,m,indent+'  ');R,pr=build(m,b,indent+'  ')
  return f'(if i<{64*m} then {L} else {R})',indent+'split\n'+indent+'·\n'+pl+indent+'·\n'+pr
 expr,proof=build(0,31,'  ')
 defs='';bindings=''
 for x in range(0,len(pairs),64):
  p=pairs[x:x+64]
  n=len(p)
  I=table([k for k,v in p]);C=table([int(v,16) for k,v in p])
  defs+=opt+f'def pageData{x} (i : Nat) : Nat × Nat := ({I} i, {C} i)\n'
  bindings+=opt+f'''theorem viaPage{x} (j : Fin {n}) :
    bank11 (pageData{x} j.val).1 = mkLits 64 (pageData{x} j.val).2 := by
  have e := {ns}.shared{x} j
  change orig11 ({I} j.val) = {lit} ({C} j.val) at e
  rw [bank11Eq] at e
  unfold pageData{x}
  rw [← fromPacked]
  exact e
'''
 defs+=opt+f'def sharedData (i : Nat) : Nat × Nat := {expr}\n'
 bindings+=opt+'''theorem certifiedData (i : Nat) (hi : i<1979) :
    bank11 (sharedData i).1 = mkLits 64 (sharedData i).2 := by
  unfold sharedData
'''+proof
 defs+=opt+f'''theorem extendBank (i : Nat) (h : i<9762) : bank{bank} i = bank11 i := by
'''+prefix+opt+f'''noncomputable def useData (i k : Nat) : Bool :=
  if k<1979 then decide (refAt i < 9762 ∧ refAt i = (sharedData k).1 ∧ seedCode i = (sharedData k).2)
  else decide (rawSeed i = bank{bank} (refAt i))
'''+opt+f'''theorem useDataSound
    (all : ∀ i : Nat, i<1979 → bank11 (sharedData i).1 = mkLits 64 (sharedData i).2)
    (i k : Nat) (h : useData i k = true) : rawSeed i = bank{bank} (refAt i) := by
  unfold useData at h
  by_cases hk : k<1979
  · rw [if_pos hk] at h
    obtain ⟨hb,hk',hc⟩ := of_decide_eq_true h
    unfold rawSeed
    rw [extendBank _ hb, hk', hc]
    exact (all k hk).symm
  · rw [if_neg hk] at h
    exact of_decide_eq_true h
'''
 routes='';uses=''
 for x in range(0,len(ks),64):
  p=ks[x:x+64];n=len(p);route=table(p)
  routes+=opt+f'''theorem mixed{x} : ∀ j : Fin {n}, useData ({x}+j.val) ({route} j.val) = true := by decide +kernel
'''
  uses+=opt+f'''theorem seedPage{x} : ∀ j : Fin {n}, rawSeed ({x}+j.val) = bank{bank} (refAt ({x}+j.val)) := by
  intro j
  exact useDataSound certifiedData _ _ (mixed{x} j)
'''
 i=s.index(opt+'theorem seedPage0 ')
 j=s.index(opt+'theorem seedBridge ')
 z=s[:i]+lemma+defs+routes+bindings+uses+s[j:]
 assert z[z.index(opt+'theorem seedBridge '):]==s[j:]
 assert len(z.encode())<=1850*1024
 print('MIXED',code,sum(k<1979 for k in ks),len(ks),H(z.encode()),len(z.encode()),flush=True)
 return z,s,defs,routes,bindings,uses
for code in refs:
 if code=='LLL':continue
 mixed=sibling(code)
 if code=='LLR':sample=mixed
 b=mixed[0].encode()
 A[code][3:]=[H(b),len(b),base64.b64encode(gzip.compress(b,mtime=0)).decode()]

if sys.argv[1]=='prepare':
 root=A[''][0][:-3]
 assert root in (D/'FRONTIER-187.json').read_text() and len(A)==15
 for code,(p,anc,n,h,b,packed) in A.items():
  target=root+''.join('.R1.H'+str(1+'LR'.index(i)) for i in code)
  assert p==target+('.R1' if n else '') and n==(2 if len(code)<3 else 0)
  assert target not in cs
  k='g7share199'+code
  z=gzip.decompress(base64.b64decode(packed,validate=True))
  assert hashlib.sha256(z).hexdigest()==h and len(z)==b<=1024*(512 if n else 1850)
  f=D/'derived'/(k+'.lean')
  assert not f.exists()
  f.write_bytes(z)
  cs[target]=['derived',k,h,p,n,anc,b]
 (D/'derived.json').write_text(json.dumps(cs))
 (D/'lanes.json').write_text(json.dumps({'g7share199':[[root,15]]}))
 subprocess.run([sys.executable,'-I',str(D/'warm.py'),'g7share199','prepare'],check=True)
 q=json.loads((Path(os.environ['RUNNER_TEMP'])/'donor/queue.json').read_text())
 assert len(q)==15 and {t['sha256'] for t in q}=={v[3] for v in A.values()}
 print('PREFLIGHT ONLY',len(q))
 sys.exit()
assert sys.argv[1]=='reduced'
src,old,defs,routes,bindings,uses=sample
os.environ['LEAN_PATH']=str(Path.cwd())
w='import Std\nset_option Elab.async false\n'
req=set(re.findall(r'Classical.choose_spec (OMA\.\w+\.\w+)',old+rw))
for pin in A['LLR'][1][5:]:
 x=par if pin==A[''][3] else read(pin)
 space=re.search(r'namespace (OMA\.R_\w+)',x)[1]
 for m in re.finditer(r'theorem (c6\w+) : ∃ b : Nat → Nat,\s*b = (\(fun .*?\))(?= := ⟨_| := by exact bankWitness _| ∧\n  b 0)',x,re.S):
  q=space+'.'+m[1]
  if q not in req:continue
  req.remove(q)
  w+='namespace '+space+'\n'+opt+'theorem '+m[1]+' : ∃ b : Nat → Nat, b = '+m[2]+(' ∧ True := ⟨_,rfl,trivial⟩\n' if m[1]=='c6RootBank' else ' := ⟨_,rfl⟩\n')+'end '+space+'\n'
assert not req,req
s='import Witnesses\nset_option Elab.async false\n'+src.split('import Mathlib\n',1)[1]
s=s[:s.rindex('set_option maxRecDepth',0,s.index('theorem OMA.solution'))]
def before(key):
 i=s.index(key)
 if key.startswith('theorem') or s[:i].rstrip().endswith(' in'):i=s.rindex('set_option maxRecDepth',0,i)
 return i

beg=time.monotonic()
def phase(label,code):
 Path(label+'.lean').write_text(code)
 print('BEGIN',label,len(code.encode()),flush=True)
 t=time.monotonic()
 p=subprocess.run(['/usr/bin/time','-f','PEAK_KIB %M','timeout',str(max(1,int(1800-(t-beg)))),'lean','-s65536','-o',label+'.olean',label+'.lean'],capture_output=True,text=True)
 print('PHASE',label,p.returncode,round(time.monotonic()-t,3),p.stderr[-160:],flush=True)
 if p.returncode:
  print('\n'.join(z[:200] for z in p.stdout.splitlines() if 'error' in z)[:1300])
  print(p.stdout[-900:])
  sys.exit(1)
 if label=='Join':
  print('FINAL',p.stdout[-164:])
  assert "endToEnd' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout
phase('Witnesses',w)
start=time.monotonic()
def head(*args):
 return ''.join('import '+k+'\n' for k in args)+'set_option Elab.async false\n'
def shared(deps,ps):return head(deps)+'namespace '+ns+'\n'+''.join(ps)+'end '+ns+'\n'
def body(z):return 'namespace C6NextNew\nopen Replay ReplayFast\n'+z+'\nend C6NextNew\n'

a,b,c,d,e,f,g=[before(x) for x in ['namespace C6NextNew','theorem fromPacked','theorem mixed0','theorem viaPage0','theorem seedBridge','def p0 :','theorem outputBatch']]
phase('Engine',s[:a])
phase('Reader',head('Engine')+s[a:b]+'\nend C6NextNew\n')
phase('Tables',head('Reader')+body(s[b:c]))
phase('Mixed',head('Tables')+body(s[c:d]))
phase('Hot',shared('Witnesses',pages))
phase('Bindings',head('Hot','Tables')+body(s[d:s.index(opt+'theorem seedPage0 ')]))
phase('Seeds',head('Mixed','Bindings')+body(s[s.index(opt+'theorem seedPage0 '):f]))
phase('Replay',head('Seeds')+body(s[f:g]))
phase('Join',head('Replay')+'namespace C6NextNew\nopen Replay ReplayFast\n'+s[g:]+'\n#print axioms endToEnd\n')
print('INTEGRAL',round(time.monotonic()-start,3),flush=True)
stop=old.index(opt+'def p0 :')
block=old[old.index(opt+'theorem seedPage0 '):stop]
assert block.rstrip().endswith('(by decide)') and block.count('theorem seedPage')==31
assert old[stop:]==src[src.index(opt+'def p0 :'):]
print('DIRECT BLOCK',H(block.encode()),flush=True)
phase('Direct',head('Reader')+body(block))
