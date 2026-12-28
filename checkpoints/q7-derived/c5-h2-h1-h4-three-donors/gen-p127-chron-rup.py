import pathlib,zipfile,gzip,hashlib,json,array,re,importlib.util,collections,sys
D=pathlib.Path(__file__).parent
ARCH=D/'p127-stream/Q7-five-P127-archived-roots-regenerated-LRAT.zip'
assert hashlib.sha256(ARCH.read_bytes()).hexdigest()=='3b9f52609c10b569701fb51b452b85787d58f55f61136f529dd64886bd0f0439'
z=zipfile.ZipFile(ARCH)
cnf=z.read('P127/subset.cnf');assert hashlib.sha256(cnf).hexdigest()=='4caac450a443816ac61438ec05de3f5e4c8ab13bf12cb4dcaf7100d22b2f80d7'
def mask(xs):return sum(1<<(2*abs(x)+(x<0))for x in set(xs))
roots=[mask(map(int,l.split()[:-1]))for l in cnf.splitlines()[1:]]
assert len(roots)==5122
allm=dict(enumerate(roots,1)); rows=[];hints=array.array('I')
# Previously checked archived LRAT. Deterministic extraction of effective ordered hint prefix only.
even=sum(1<<(2*i)for i in range(2731));odd=even<<1
for raw in gzip.GzipFile(fileobj=z.open('P127/subset.lrat.gz')):
 a=raw.split()
 if a[1]==b'd':continue
 i=int(a[0]);j=a.index(b'0');m=mask(map(int,a[1:j]));u=m;lo=len(hints)
 for x in map(int,a[j+1:-1]):
  hints.append(x);v=allm[x]&~u
  if v==0:break
  u|=((v&even)<<1)|((v&odd)>>1)
 allm[i]=m;rows.append((i,lo,len(hints)))
goal=rows[-1][0];assert allm[goal]==0 and goal==119080
live={goal};liveRows=[]
for i,a,b in reversed(rows):
 if i in live:liveRows.append((i,a,b));live.update(hints[a:b])
liveRows.reverse()
assert len(liveRows)==101905 and sum(b-a for i,a,b in liveRows)==3007337
idx={i:k for k,(i,a,b) in enumerate(liveRows)};last={}
for k,(i,a,b) in enumerate(liveRows):
 for x in hints[a:b]:last[x]=k
last[goal]=len(liveRows)
# Exact approved 20k effective-hint packet boundaries, no new proof search.
plan=json.load(open(D/'p127-stream/P127-exact-rup-plan.json'))
bounds=[(p['start'],p['end'])for p in next(x for x in plan['packetPlans']if x['capHints']==20000)['packets']]
assert len(bounds)==151 and bounds[0][0]==0 and bounds[-1][1]==len(liveRows)
front={}
for b in [0]+[b for a,b in bounds]:front[b]=sorted(i for i,k in idx.items()if k<b and last.get(i,-1)>=b)
assert not front[0] and front[bounds[-1][1]]==[goal]
maxlit=max(allm[i].bit_count()for i in live);LD=max(32,maxlit)
assert LD<=128
def sparse(m,plus):
 c=0;j=0
 while m:
  b=m&-m;k=b.bit_length()-1
  assert k>0 and k+plus<8192
  c|=(k+plus)<<(13*j);j+=1;m^=b
 return c
def enc(codes):
 pages=[]
 for i in range(0,len(codes),64):
  cs=codes[i:i+64]+[0]*(64-len(codes[i:i+64]));n=v=off=0
  for j,c in enumerate(cs):off|=n<<(16*j);v|=c<<n;n+=max(1,c.bit_length())
  off|=n<<1024;assert n<65536
  pages.append((v,off))
 def tree(a,b):
  if b-a==1:return f'(0x{pages[a][0]:x}, 0x{pages[a][1]:x})'
  m=(a+b)//2;return f'(if page < {m} then {tree(a,m)} else {tree(m,b)})'
 return f'(fun j : Nat => let page := j/64; let pair : Nat × Nat := if page < {len(pages)} then {tree(0,len(pages))} else (0,0); let k := j%64; let a := (pair.2 >>> (16*k)) &&& 65535; let b := (pair.2 >>> (16*(k+1))) &&& 65535; (pair.1 >>> a) &&& ((1 <<< (b-a))-1))'
def packed_ref(xs):
 pages=[]
 for k in range(0,len(xs),64):
  v=0
  for j,x in enumerate(xs[k:k+64]):assert 0<=x<16384;v|=x<<(14*j)
  pages.append(v)
 def tree(a,b):
  if b-a==1:return f'0x{pages[a]:x}'
  m=(a+b)//2;return f'(if page < {m} then {tree(a,m)} else {tree(m,b)})'
 return f'let page := i/64; let v : Nat := if page < {len(pages)} then {tree(0,len(pages))} else 0; (v >>> (14*(i%64))) &&& 16383'
ROOT='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1'
PID='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2'
def ns(pid):return 'OMA.R_'+pid.replace('.','_')
def mod(n):return n.replace('OMA.','OMAReductions.')
def dec(n):return f'fun w : Nat => (List.range {n}).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
def valid(ref,count,decoder):
 return f'(∀ j < {count}, ∃ k, ({decoder} ((Classical.choose {ref}) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0))'
def typ(ib,ob):
 r=valid(ROOT+'.p127Roots',5122,'dec')
 return f'∀ f : Nat → Bool,\n  let dec := {dec(32)}\n  let ldec := {dec(LD)}\n  {r} → '+(valid(ib[0],ib[1],'ldec')+' → ' if ib else '')+(valid(ob[0],ob[1],'ldec')if ob else 'False')
def hdr(par):return f'import {mod(par)}\nimport Mathlib\n\n'
def bank(name,b):
 codes=[sparse(allm[i],1)for i in front[b]];assert codes
 return f'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem {name} : ∃ b : Nat → Nat,\n  b = {enc(codes)} ∧ b 0 = 0x{codes[0]:x} := by\n  refine ⟨_,rfl,?_⟩\n  decide +kernel\n'
ENGINE="namespace Q7Rup\ndef Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)\ndef Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)\ndef outside (m a : Nat) : Nat := m ^^^ (m &&& a)\ndef other (k : Nat) : Nat := if k%2=0 then k+1 else k-1\ndef augment (a k : Nat) := a ||| 2^(other k)\ntheorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by\n  intro i hi he\n  exact h ⟨i,hi,he⟩\ntheorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}\n    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by\n  intro i hi he\n  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi\n  rcases hi with hOld|hNew\n  · exact h i hOld he\n  · have hh := of_decide_eq_true hNew\n    subst i\n    unfold other at he\n    split at he\n    · have eq : (k+1)/2 = k/2 := by omega\n      have mod : (k+1)%2 = 1 := by omega\n      rw [eq,mod] at he\n      simp_all\n    · have eq : (k-1)/2 = k/2 := by omega\n      have mod : (k-1)%2 = 0 := by omega\n      rw [eq,mod] at he\n      simp_all\ntheorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :\n    (outside m a).testBit i = true := by\n  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]\ntheorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)\n    (eq : outside m a = 0) : False := by\n  obtain ⟨i,hi,he⟩ := hs\n  cases b : a.testBit i\n  · have t := outside_bit hi b\n    simp [eq] at t\n  · exact hb i b he\ntheorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)\n    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by\n  obtain ⟨i,hi,he⟩ := hs\n  cases b : a.testBit i\n  · have z := outside_bit hi b\n    rw [eq,Nat.testBit_two_pow] at z\n    have h := of_decide_eq_true z\n    subst i; exact he\n  · exact False.elim (hb i b he)\ninductive Store where\n | tip : Nat → Store\n | fork : Store → Store → Store\ndef get : Store → Nat → Nat\n | .tip v, _ => v\n | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)\ndef put : Nat → Store → Nat → Nat → Store\n | 0,_,_,x => .tip x\n | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)\n | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)\ndef Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)\ntheorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :\n    Good f (put n s i x) := by\n  induction n generalizing s i with\n  | zero => intro; exact a\n  | succ n ih =>\n    cases s with\n    | tip v =>\n      have t := ih h (i/2)\n      intro k\n      simp only [put]\n      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0\n    | fork l r =>\n      have L : Good f l := by\n        intro j\n        simpa [get] using h (2*j)\n      have R : Good f r := by\n        intro j\n        have e := h (2*j+1)\n        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e\n      intro k\n      simp only [put]\n      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)\n\ndef readBits : Nat → Nat → Nat\n | 0,_ => 0\n | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)\ndef val (w : Nat) := readBits 8192 w\ndef rup : Nat → Store → Nat → Nat → Bool\n | 0,_,_,_ => false\n | n+1,s,a,code =>\n   let m := get s (code%32768)\n   let d := outside m a\n   if d=0 then true\n   else let k := d.log2\n        d == 2^k && rup n s (augment a k) (code/32768)\ntheorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)\n    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by\n  induction n generalizing a code with\n  | zero => simp [rup] at ok\n  | succ n ih =>\n    simp only [rup] at ok\n    split at ok\n    · rename_i z\n      exact conflict (h _) bad z\n    rename_i nz\n    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok\n    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)\n    exact ih _ _ (bad_extend bad t) rest\ntheorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)\n    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by\n  apply Classical.byContradiction\n  intro no\n  exact rup_bad n s h a code (bad_of_not_sat no) ok\n\nstructure Step where\n  word : Nat\n  count : Nat\n  code : Nat\n\ndef build : Store → Nat → List Nat → Store\n | s,_,[] => s\n | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws\ntheorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)\n    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by\n  induction ws generalizing s i with\n  | nil => exact h\n  | cons x xs ih =>\n    apply ih\n    · exact insert 15 h i (hs x (by simp))\n    · intro w hw; exact hs w (by simp [hw])\ndef initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws\nset_option maxRecDepth 8192 in\ntheorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])\n    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by\n  apply build_good\n  · intro i\n    cases ws with\n    | nil => contradiction\n    | cons x xs => exact h x (by simp)\n  · exact h\n\ndef run : Store → Nat → List Step → Option Store\n | s,_,[] => some s\n | s,i,t::ts =>\n   if rup t.count s (val t.word) t.code then\n     run (put 15 s i (val t.word)) (i+1) ts\n   else none\ntheorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)\n    (out : Store) (e : run s i ts = some out) : Good f out := by\n  induction ts generalizing s i with\n  | nil => simp [run] at e; subst out; exact h\n  | cons t ts ih =>\n    simp only [run] at e\n    split at e\n    · rename_i ok\n      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e\n    · simp at e\ndef fits (s : Store) (os : List (Nat × Nat)) : Bool :=\n  os.all fun x => get s x.1 == val x.2\ndef check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=\n  if ws.isEmpty then false\n  else match run (initial ws) ws.length ts with\n       | none => false\n       | some s => fits s os\ntheorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))\n    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :\n    ∀ o ∈ os, Sat f (val o.2) := by\n  unfold check at ok\n  split at ok\n  · simp at ok\n  rename_i hn\n  have hne : ws ≠ [] := fun e => by subst ws; simp at hn\n  split at ok\n  · simp at ok\n  rename_i out e\n  have g := run_good _ (initial_good ws hne h) ws.length ts out e\n  intro o ho\n  have z := List.all_eq_true.mp ok o ho\n  rw [←beq_iff_eq.mp z]\n  exact g o.1\ntheorem refute {f : Nat → Bool} (h : Sat f 0) : False := by\n  obtain ⟨i,a,_⟩ := h\n  simp at a\ndef gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=\n  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0\ndef indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=\n  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)\ntheorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))\n    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :\n    ∀ w ∈ gather ss is, Sat f (val w) := by\n  intro w hw\n  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw\n  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)\n  have a := of_decide_eq_true ha\n  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢\n  have b := of_decide_eq_true hb\n  rw [List.getElem?_eq_getElem b,Option.getD_some]\n  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)\nend Q7Rup\n\n"
def pages(name,n,statement,unfold,rewrites):
 out='';chunks=[]
 for k in range(0,n,64):
  e=min(k+64,n);chunks.append((k,e))
  out+=f'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem {name}Pg{k} : ∀ i : Fin {e-k}, {statement(f"({k}+i.val)")} := by\n'
  if unfold:out+=f'  unfold {unfold}\n'
  if rewrites:out+='  rw ['+', '.join(f'(Classical.choose_spec {r}).1'for r in rewrites)+']\n'
  out+='  decide +kernel\n'
 out+=f'set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem {name}Eq (i : Nat) (hi : i<{n}) : {statement("i")} := by\n'
 def go(a,b,d):
  x=' '*d
  if b-a==1:
   k,e=chunks[a]
   return f'{x}have h := {name}Pg{k} ⟨i-{k},by omega⟩\n{x}rw [show {k}+(i-{k})=i by omega] at h\n{x}exact h\n'
  m=(a+b)//2
  return f'{x}by_cases he{a}_{m} : i<{chunks[m][0]}\n{x}· '+go(a,m,d+2).lstrip()+f'{x}· '+go(m,b,d+2).lstrip()
 return out+go(0,len(chunks),2)
def leaf(pid,par,target,ab,ib,ob):
 a,b=ab;inp=front[a];out=front[b];refs=set()
 for i,lo,hi in liveRows[a:b]:refs.update(x for x in hints[lo:hi] if x<=5122 or idx[x]<a)
 seeds=sorted(refs);slot={x:j for j,x in enumerate(seeds)};assert seeds;inidx={x:j for j,x in enumerate(inp)}
 seedref=[x-1 if x<=5122 else 5122+inidx[x] for x in seeds]
 ws=[sparse(allm[x],0)for x in seeds];ts=[]
 for i,lo,hi in liveRows[a:b]:
  code=0
  for j,x in enumerate(hints[lo:hi]):assert x in slot;code|=slot[x]<<(15*j)
  ts.append((sparse(allm[i],0),hi-lo,code));slot[i]=len(slot)
 assert len(slot)<32768
 new=[x for x in out if idx[x]>=a];newidx={x:j for j,x in enumerate(new)};outref=[inidx[x] if x in inidx else len(inp)+newidx[x]for x in out]
 os=[(slot[x],sparse(allm[x],0))for x in new];assert os
 # All root/ancestor payloads are immutable; duplicate only local source data, no raw trace.
 code=hdr(par)+ENGINE+'\nnamespace P127Packet\nopen Q7Rup\n'
 rootAlias='p127Roots';code+=f'open {ROOT} ({rootAlias})\n'
 ialias=ib[0].split('.')[-1] if ib else None
 oalias=ob[0].split('.')[-1] if ob else None
 if ib:code+=f'open {ib[0].rsplit(".",1)[0]} ({ialias})\n'
 if ob:code+=f'open {ob[0].rsplit(".",1)[0]} ({oalias})\n'
 code+=f'def rootDec := {dec(32)}\ndef bankDec := {dec(LD)}\n'
 code+='def ws : List Nat := ['+', '.join(f'0x{x:x}'for x in ws)+']\n'
 code+='def ts : List Step := ['+',\n  '.join(f'⟨0x{w:x},{n},0x{c:x}⟩'for w,n,c in ts)+']\n'
 code+='def os : List (Nat × Nat) := ['+', '.join(f'({j},0x{w:x})'for j,w in os)+']\n'
 code+=f'set_option maxRecDepth 65536 in\ntheorem wsLen : ws.length={len(ws)} := by decide +kernel\nset_option maxRecDepth 65536 in\ntheorem osLen : os.length={len(os)} := by decide +kernel\n'
 code+=f'def seedRef (i : Nat) : Nat := {packed_ref(seedref)}\ndef seedMask (i : Nat) := val (ws[i]?.getD 0)\n'
 if ib:code+=f'noncomputable def seedRhs (i : Nat) : Nat := let r:=seedRef i; if r<5122 then rootDec ((Classical.choose {rootAlias}) r) else bankDec ((Classical.choose {ialias}) (r-5122))\n'
 else:code+=f'noncomputable def seedRhs (i : Nat) := rootDec ((Classical.choose {rootAlias}) (seedRef i))\n'
 code+=pages('seed',len(ws),lambda i:f'seedMask {i}=seedRhs {i} ∧ seedRef {i}<{5122+len(inp)}','seedRhs',[rootAlias]+([ialias]if ib else []))
 hr=f'(hr : ∀ j<5122, Sat f (rootDec ((Classical.choose {rootAlias}) j)))';hi=f' (hi : ∀ j<{len(inp)}, Sat f (bankDec ((Classical.choose {ialias}) j)))'if ib else '';args='hr hi'if ib else'hr'
 code+=f'theorem seedOk (f : Nat → Bool) {hr}{hi} (i : Nat) (h : i<{len(ws)}) : Sat f (seedMask i) := by\n  have e := seedEq i h\n  rw [e.1]\n  unfold seedRhs\n'
 if ib:code+='  dsimp only\n  by_cases hroot : seedRef i<5122\n  · rw [if_pos hroot]; exact hr _ hroot\n  · rw [if_neg hroot]; exact hi _ (by omega)\n'
 else:code+='  exact hr _ e.2\n'
 code+=f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedGood (f : Nat → Bool) {hr}{hi} : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  have v := seedOk f {args} i hn
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checked : check ws ts os = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem newValid (f : Nat → Bool) (hs : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (h : i<{len(os)}) : Sat f (val (os[i]?.getD (0,0)).2) := by
  have hi : i<os.length := by rw [osLen]; exact h
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  exact hs _ (List.getElem_mem hi)
'''
 if ob:
  code+=f'def outRef (i : Nat) : Nat := {packed_ref(outref)}\nnoncomputable def wanted (i : Nat) := bankDec ((Classical.choose {oalias}) i)\n'
  if ib:code+=f'noncomputable def outRhs (i : Nat) := let r:=outRef i; if r<{len(inp)} then bankDec ((Classical.choose {ialias}) r) else val (os[r-{len(inp)}]?.getD (0,0)).2\n'
  else:code+='def outRhs (i : Nat) := val (os[outRef i]?.getD (0,0)).2\n'
  code+=pages('out',len(out),lambda i:f'wanted {i}=outRhs {i} ∧ outRef {i}<{len(inp)+len(os)}','wanted outRhs',[oalias]+([ialias]if ib else []))
 code+='\nend P127Packet\n\nopen Q7Rup P127Packet\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
 code+=f'theorem OMA.solution : {target} := by\n  unfold {target}\n  intro f\n  dsimp only\n  intro {args}\n  have hs := Q7Rup.check_sound ws ts os (seedGood f {args}) checked\n'
 if ob:
  code+='  intro j hj\n  change Sat f (wanted j)\n  have e := outEq j hj\n  rw [e.1]\n  unfold outRhs\n'
  if ib:code+=f'  dsimp only\n  by_cases hprev : outRef j<{len(inp)}\n  · rw [if_pos hprev]; exact hi _ hprev\n  · rw [if_neg hprev]; exact newValid f hs _ (by omega)\n'
  else:code+='  exact newValid f hs _ e.2\n'
 else:code+='  exact Q7Rup.refute (newValid f hs 0 (by decide))\n'
 return code,dict(rows=b-a,hints=sum(hi-lo for _,lo,hi in liveRows[a:b]),seedCount=len(ws),slots=len(slot),outputCount=len(out),newOutputs=len(os))
manifest=[];files={}
def put(path,s,meta):
 data=s.encode();assert len(data)<=524288,(path,len(data))
 assert not any(x in s for x in ('sorry','native_decide','admit ')),path
 files[path]=data;manifest.append(dict(path=path,sha=hashlib.sha256(data).hexdigest(),bytes=len(data),**meta))
def walk(pid,par,target,lo,hi,ib,ob,anc):
 if hi-lo==1:
  code,m=leaf(pid,par,target,bounds[lo],ib,ob);put('proofs/'+pid+'.lean',code,dict(kind='terminal',target=target,ancestorPaths=anc,packet=lo,**m));return
 mid=(lo+hi)//2;mr=bounds[mid][0];name='bankAt'+str(mid);rid=pid+'.R1';R=ns(rid);bref=(R+'.'+name,len(front[mr]))
 code=hdr(par)+f'namespace {R}\n\n'+bank(name,mr)+f'\ndef H1 : Prop :=\n  {typ(ib,bref)}\n\ndef H2 : Prop :=\n  {typ(bref,ob)}\n\ntheorem main : H1 → H2 → {target} := by\n  intro h1 h2\n  unfold {target}\n  intro f\n  dsimp only\n  intro hr'+(' hi'if ib else '')+'\n  exact h2 f hr (h1 f hr'+(' hi'if ib else '')+')\n\nend '+R+'\n'
 path='reductions/'+rid+'.lean';put(path,code,dict(kind='reduction',target=target,ancestorPaths=anc,splitAt=mid,bankCount=bref[1]))
 walk(rid+'.H1',R,R+'.H1',lo,mid,ib,bref,anc+[path]);walk(rid+'.H2',R,R+'.H2',mid,hi,bref,ob,anc+[path])
walk(PID,ROOT,ROOT+'.H2',0,len(bounds),None,None,[])
# Exact full tree source coverage and original top-level statement; no extra certificate data in ZIP.
assert sum(m['rows']for m in manifest if m['kind']=='terminal')==len(liveRows)
assert sum(m['hints']for m in manifest if m['kind']=='terminal')==3007337
assert len(manifest)==301
stats=dict(root=ROOT+'.H2',rootSHA='2fd61364414d1aa3e20f7d3bdfdfdf9fc8f15228a33eff3c61e8d97a6246feb9',sourceRoot=PID,packets=len(bounds),reductions=len(bounds)-1,sourceFiles=len(manifest),rows=101905,hints=3007337,learnedDecoderLits=LD,archiveSHA='3b9f52609c10b569701fb51b452b85787d58f55f61136f529dd64886bd0f0439',maxBytes=max(m['bytes']for m in manifest),maxSlots=max(m['slots']for m in manifest if m['kind']=='terminal'),status='SOURCE_ONLY_PENDING_PINNED_LINT_AND_ACTUAL_KERNEL')
out=D/'p127-stream/P127-chronological-direct-rup-source.zip'
with zipfile.ZipFile(out,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6)as zp:
 for p,s in files.items():zp.writestr(p,s)
 zp.writestr('MANIFEST.json',json.dumps(dict(summary=stats,files=manifest),indent=2)+'\n')
 zp.writestr('SHA256SUMS',''.join(m['sha']+'  '+m['path']+'\n'for m in manifest))
with zipfile.ZipFile(out)as zp:assert zp.testzip() is None
print(json.dumps(stats,indent=2));print('zipBytes',out.stat().st_size,'zipSHA',hashlib.sha256(out.read_bytes()).hexdigest())
