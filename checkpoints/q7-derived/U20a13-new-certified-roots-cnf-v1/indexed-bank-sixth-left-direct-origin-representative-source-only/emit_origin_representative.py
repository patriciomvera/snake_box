#!/usr/bin/env python3
'''Exact chronological RUP bank planning, no solving.'''
import gzip,zipfile,collections,json,hashlib,pathlib,itertools
z=zipfile.ZipFile("q7-U20a13-NEW-LRAT-52361236499.zip")
def bits(xs):return tuple(sorted({2*abs(x)+(x<0) for x in xs}))
roots=[bits(map(int,l.split()[:-1])) for l in z.read("U20a13-NEW-certified-roots.cnf").decode().splitlines()[1:]]
orig={};sha=hashlib.sha256()
for l in gzip.GzipFile(fileobj=z.open("U20a13-NEW.lrat.gz")):
    sha.update(l);a=l.split()
    if not a or a[1]==b"d":continue
    j=a.index(b"0",1);ix=int(a[0]);orig[ix]=(bits(map(int,a[1:j])),tuple(map(int,a[j+1:-1])))
assert sha.hexdigest()=="b981b743406c374de75024d2c9c3f9a92ec80e325ef2f4ac53ad80c06da29a52"
need=set();stack=[308152]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in orig:stack.extend(orig[i][1])
nodes=[(i,*orig[i]) for i in sorted(need&orig.keys())]
rids=sorted(need-orig.keys());assert len(nodes)==231986 and len(rids)==3492
data={i:roots[i-1] for i in rids}; data.update({i:m for i,m,h in nodes})
last={i:0 for i in data}
for n,(i,_,h) in enumerate(nodes,1):
    for x in h:last[x]=n
last[308152]=len(nodes)+1
def bank(c):
    return sorted((i for i in data if (i<=3628 or i<=nodes[c-1][0] if c else i<=3628) and last[i]>c),key=lambda i:(data[i],i))
def varint(n):
    b=bytearray()
    while n>=128:b.append(n%128+128);n//=128
    b.append(n);return b
def pack(rows):
    buf=bytearray(); prev=()
    for cur in rows:
        j=0
        while j<min(len(prev),len(cur)) and prev[j]==cur[j]:j+=1
        buf.extend(varint(j));buf.extend(varint(len(cur)-j));last=cur[j-1] if j else 0
        for k in cur[j:]:buf.extend(varint(k-last));last=k
        prev=cur
    return bytes(buf)
def unpack(buf):
    v=0;sh=0;words=[]
    for b in buf:
        v+=(b&127)<<sh;sh+=7
        if b<128:words.append(v);v=sh=0
    assert sh==0
    it=iter(words);out=[];prev=[]
    for j in it:
        n=next(it);cur=prev[:j];k=cur[-1] if cur else 0
        for _ in range(n):k+=next(it);cur.append(k)
        out.append(tuple(cur));prev=cur
    return out
def stats(c):
    ids=bank(c); pages=[pack([data[i] for i in ids[j:j+64]]) for j in range(0,len(ids),64)]
    assert [r for b in pages for r in unpack(b)]==[data[i] for i in ids]
    return dict(cut=c,count=len(ids),packedBytes=sum(map(len,pages)),leanHexBytes=2*sum(map(len,pages)),idsSHA=hashlib.sha256(','.join(map(str,ids)).encode()).hexdigest(),pages=len(pages))

import pathlib,json,re,hashlib,math
H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
def decode(rows):
 pages=[pack([data[i]for i in rows[j:j+64]])for j in range(0,len(rows),64)];assert [r for b in pages for r in unpack(b)]==[data[i]for i in rows]
 def branch(a,b):
  if b-a==1:return '(0x%x,%d)'%(int.from_bytes(pages[a],'little'),len(pages[a]))
  m=(a+b)//2;return f'(if page<{m} then {branch(a,m)} else {branch(m,b)})'
 return '''(fun j : Nat =>
    let page := j/64
    let k := j%%64
    let pair : Nat × Nat := if page<%d then %s else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0)'''%(len(pages),branch(0,len(pages)))
def valid(b,n):return f'∀ i<{n}, ∃ k, ((Classical.choose {b}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'
def word(i):return sum(k<<(13*j)for j,k in enumerate(data[i]))
def val(w):
 m=0
 while w:m|=1<<(w%8192);w//=8192
 return m
def mask(i):return sum(1<<k for k in data[i])
def fmt(xs,f):return '['+', '.join(f(x)for x in xs)+']'
def packed_ref(name,refs,bits):
 assert all(0<=r<1<<bits for r in refs)
 ps=[refs[j:j+64]for j in range(0,len(refs),64)];ints=[sum(r<<(bits*k)for k,r in enumerate(p))for p in ps]
 assert [((ints[j//64]>>(bits*(j%64)))&((1<<bits)-1))for j in range(len(refs))]==refs
 def go(a,b):
  if b-a==1:return hex(ints[a])
  m=(a+b)//2;return f'(if page<{m} then {go(a,m)} else {go(m,b)})'
 return f'def {name} (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(ps)} then {go(0,len(ps))} else 0; (w >>> ({bits}*(i%64))) &&& {(1<<bits)-1}\n'
def paged(prefix,start,end,decl):
 starts=list(range(start,end,64));pp=[opt+decl(j,min(64,end-j))for j in starts]
 def dispatch(a,b,t):
  if b-a==1:
   j=starts[a];return [' '*t+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*t+f'rw [show {j}+(i-{j})=i by omega] at h',' '*t+'exact h']
  m=(a+b)//2;l=dispatch(a,m,t+2);r=dispatch(m,b,t+2);return [' '*t+f'by_cases hh{starts[m]} : i<{starts[m]}',' '*t+'· '+l[0].lstrip(),*l[1:],' '*t+'· '+r[0].lstrip(),*r[1:]]
 return '\n'.join(pp),'\n'.join(dispatch(0,len(starts),2))

a0,b0=5379,5897; rootids=bank(a0);outids=bank(b0);assert len(rootids)==3909 and len(outids)==3928;old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
packets=[];a=0;hints=0
for i,(nid,m,hh) in enumerate(local):
 if i>a and (i-a>=200 or hints+len(hh)>900):packets.append((a,i));a=i;hints=0
 hints+=len(hh)
packets.append((a,len(local)))
prior=json.loads("{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2\",\"file\":\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean\",\"sha256\":\"779aebb6f806dbc183ace475aad8968b158646bd4f764cbfdece678d79cb2fd6\",\"subgoals\":2,\"inputs\":[\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\"],\"requires\":[]}");prev=pathlib.Path(prior['file']).stem;target=prev+'.H1';r=target+'.R1';N=ns(r)
stmt="∀ f : Nat → Bool, (∀ i<3909, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank5379) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3928, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u13Bank5897) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)"
inBank=re.search(r'Classical.choose ([^ )]*u13Bank5379)',stmt)[1];outBank=re.search(r'Classical.choose ([^ )]*u13Bank5897)',stmt)[1]
assert inBank and outBank
files={};sources={}
def emit(kind,t,s):
 f=kind+'/'+t+'.lean';b=s.encode();assert len(b)<=524288 and len(t.encode())+5<=255;files[f]=dict(sha256=H(b),bytes=len(b));sources[f]=s;return f
states=[inBank];counts=[old];fexpr=[];bankExpr=decode(rootids);records=[];s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'
for q,(a,b) in enumerate(packets,1):
 rows=local[a:b];freshids=[i for i,m,h in rows];freshExpr=decode(freshids);fexpr.append(freshExpr);size=b-a;cnt=old+a;fresh=f'u13Fresh{q}';state=f'u13State{q}';prevBank=states[-1];freshNs=N+'.'+fresh;stateNs=N+'.'+state;s+=f'{opt}theorem {fresh} : ∃ b : Nat → Nat, b = {freshExpr} := ⟨_,rfl⟩\n{opt}theorem {state} : ∃ b : Nat → Nat, b = (fun i => if i<{cnt} then (Classical.choose {prevBank}) i else (Classical.choose {fresh}) (i-{cnt})) := ⟨_,rfl⟩\n';states.append(stateNs);counts.append(cnt+size)
 rowset=set(freshids);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert seed and all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=900;outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)
 records.append(dict(packet=q,originalRange=[a0+a,a0+b],rows=size,hints=hc,seeds=len(seed),inputCount=cnt,outputCount=cnt+size,freshWitness=freshNs,stateWitness=stateNs,exactHintMasks=True))
 if q==1:first=(seed,prog,outs,external,size,freshNs,stateNs)
assert len(records)==len(states)-1 and counts[-1]==len(ids)

# Verified-origin interface: genuine theorem-only helper for each state transition.
for j,rec in enumerate(records,1):
 prevB=states[j-1];curB=states[j];freshB=rec['freshWitness'];lo=counts[j-1];hi=counts[j];n=hi-lo
 s+=f'''{opt}theorem u13Pull{j} (f : Nat → Bool) (h : {valid(curB,hi)}) : ({valid(prevB,lo)}) ∧ ({valid(freshB,n)}) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < {hi})
    rw [Classical.choose_spec {curB}] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h ({lo}+i) (by omega : {lo}+i < {hi})
    rw [Classical.choose_spec {curB}] at v
    simp only [if_neg (show ¬ {lo}+i < {lo} by omega), show {lo}+i-{lo}=i by omega] at v
    exact v
'''

# Shared root genuine H1 complete state transition, H2 exact target-index transfer. No arbitrary data defs or imports.
s+=f'''def H1 : Prop := ∀ f : Nat → Bool, ({valid(inBank,old)}) → {valid(states[-1],counts[-1])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[-1],counts[-1])}) → {valid(outBank,len(outids))}
{opt}theorem main : H1 → H2 → {ns(prev)}.H1 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {N}
''';rp=emit('reductions',r,s)
# Only leftmost balanced route produced for representative, rest explicit deterministic plan not generated.
planNodes=[]
def balanced(a,b,t,prev):
 if b-a==1:
  planNodes.append(dict(kind='proof',packet=a+1,target=t,inputState=a,outputState=b,prev=prev));return
 mid=(a+b)//2;rr=t+'.R1';planNodes.append(dict(kind='reduction',file='reductions/'+rr+'.lean',target=t,inputState=a,mid=mid,outputState=b,prev=prev));balanced(a,mid,rr+'.H1',rr);balanced(mid,b,rr+'.H2',rr)
balanced(0,len(packets),r+'.H1',r)
a=0;b=len(packets);t=r+'.H1';pp=r;ances=[]
while b-a>1:
 mid=(a+b)//2;rr=t+'.R1';nn=ns(rr);ss=f'''{imp(pp)}\nimport Mathlib\nnamespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[a],counts[a])}) → {valid(states[mid],counts[mid])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mid],counts[mid])}) → {valid(states[b],counts[b])}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
''';ances.append(emit('reductions',rr,ss));t=rr+'.H1';pp=rr;b=mid
seed,prog,outs,external,size,fresh,state=first;cnt=old;engine="namespace Q7Rup\ndef Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)\ndef Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)\ndef outside (m a : Nat) : Nat := m ^^^ (m &&& a)\ndef other (k : Nat) : Nat := if k%2=0 then k+1 else k-1\ndef augment (a k : Nat) := a ||| 2^(other k)\ntheorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by\n  intro i hi he\n  exact h ⟨i,hi,he⟩\ntheorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}\n    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by\n  intro i hi he\n  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi\n  rcases hi with hOld|hNew\n  · exact h i hOld he\n  · have hh := of_decide_eq_true hNew\n    subst i\n    unfold other at he\n    split at he\n    · have eq : (k+1)/2 = k/2 := by omega\n      have mod : (k+1)%2 = 1 := by omega\n      rw [eq,mod] at he\n      simp_all\n    · have eq : (k-1)/2 = k/2 := by omega\n      have mod : (k-1)%2 = 0 := by omega\n      rw [eq,mod] at he\n      simp_all\ntheorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :\n    (outside m a).testBit i = true := by\n  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]\ntheorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)\n    (eq : outside m a = 0) : False := by\n  obtain ⟨i,hi,he⟩ := hs\n  cases b : a.testBit i\n  · have t := outside_bit hi b\n    simp [eq] at t\n  · exact hb i b he\ntheorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)\n    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by\n  obtain ⟨i,hi,he⟩ := hs\n  cases b : a.testBit i\n  · have z := outside_bit hi b\n    rw [eq,Nat.testBit_two_pow] at z\n    have h := of_decide_eq_true z\n    subst i; exact he\n  · exact False.elim (hb i b he)\ninductive Store where\n | tip : Nat → Store\n | fork : Store → Store → Store\ndef get : Store → Nat → Nat\n | .tip v, _ => v\n | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)\ndef put : Nat → Store → Nat → Nat → Store\n | 0,_,_,x => .tip x\n | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)\n | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)\ndef Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)\ntheorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :\n    Good f (put n s i x) := by\n  induction n generalizing s i with\n  | zero => intro; exact a\n  | succ n ih =>\n    cases s with\n    | tip v =>\n      have t := ih h (i/2)\n      intro k\n      simp only [put]\n      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0\n    | fork l r =>\n      have L : Good f l := by\n        intro j\n        simpa [get] using h (2*j)\n      have R : Good f r := by\n        intro j\n        have e := h (2*j+1)\n        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e\n      intro k\n      simp only [put]\n      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)\n\ndef readBits : Nat → Nat → Nat\n | 0,_ => 0\n | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)\ndef val (w : Nat) := readBits 8192 w\ndef rup : Nat → Store → Nat → Nat → Bool\n | 0,_,_,_ => false\n | n+1,s,a,code =>\n   let m := get s (code%32768)\n   let d := outside m a\n   if d=0 then true\n   else let k := d.log2\n        d == 2^k && rup n s (augment a k) (code/32768)\ntheorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)\n    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by\n  induction n generalizing a code with\n  | zero => simp [rup] at ok\n  | succ n ih =>\n    simp only [rup] at ok\n    split at ok\n    · rename_i z\n      exact conflict (h _) bad z\n    rename_i nz\n    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok\n    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)\n    exact ih _ _ (bad_extend bad t) rest\ntheorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)\n    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by\n  apply Classical.byContradiction\n  intro no\n  exact rup_bad n s h a code (bad_of_not_sat no) ok\n\nstructure Step where\n  word : Nat\n  count : Nat\n  code : Nat\n\ndef build : Store → Nat → List Nat → Store\n | s,_,[] => s\n | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws\ntheorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)\n    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by\n  induction ws generalizing s i with\n  | nil => exact h\n  | cons x xs ih =>\n    apply ih\n    · exact insert 15 h i (hs x (by simp))\n    · intro w hw; exact hs w (by simp [hw])\ndef initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws\nset_option maxRecDepth 8192 in\ntheorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])\n    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by\n  apply build_good\n  · intro i\n    cases ws with\n    | nil => contradiction\n    | cons x xs => exact h x (by simp)\n  · exact h\n\ndef run : Store → Nat → List Step → Option Store\n | s,_,[] => some s\n | s,i,t::ts =>\n   if rup t.count s (val t.word) t.code then\n     run (put 15 s i (val t.word)) (i+1) ts\n   else none\ntheorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)\n    (out : Store) (e : run s i ts = some out) : Good f out := by\n  induction ts generalizing s i with\n  | nil => simp [run] at e; subst out; exact h\n  | cons t ts ih =>\n    simp only [run] at e\n    split at e\n    · rename_i ok\n      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e\n    · simp at e\ndef fits (s : Store) (os : List (Nat × Nat)) : Bool :=\n  os.all fun x => get s x.1 == val x.2\ndef check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=\n  if ws.isEmpty then false\n  else match run (initial ws) ws.length ts with\n       | none => false\n       | some s => fits s os\ntheorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))\n    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :\n    ∀ o ∈ os, Sat f (val o.2) := by\n  unfold check at ok\n  split at ok\n  · simp at ok\n  rename_i hn\n  have hne : ws ≠ [] := fun e => by subst ws; simp at hn\n  split at ok\n  · simp at ok\n  rename_i out e\n  have g := run_good _ (initial_good ws hne h) ws.length ts out e\n  intro o ho\n  have z := List.all_eq_true.mp ok o ho\n  rw [←beq_iff_eq.mp z]\n  exact g o.1\ntheorem refute {f : Nat → Bool} (h : Sat f 0) : False := by\n  obtain ⟨i,a,_⟩ := h\n  simp at a\ndef gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=\n  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0\ndef indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=\n  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)\ntheorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))\n    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :\n    ∀ w ∈ gather ss is, Sat f (val w) := by\n  intro w hw\n  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw\n  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)\n  have a := of_decide_eq_true ha\n  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢\n  have b := of_decide_eq_true hb\n  rw [List.getElem?_eq_getElem b,Option.getD_some]\n  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)\nend Q7Rup\n";assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
s=f'{imp(pp)}\nimport Mathlib\n'+engine+f'\nnamespace U13NextBalanced\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem bankInEq : bankIn = Classical.choose {inBank} := by\n  unfold bankIn\n  rw [Classical.choose_spec {inBank}]\n'
s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
cond=lambda i:f'seedRef ({i})<{cnt} ∧ seedMask ({i})=bankIn (seedRef ({i}))';pg,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel');s+=pg+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {inBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨b,q⟩ := seedEq i hn
  have v := h (seedRef i) b
  rw [← bankInEq, ← q] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
{opt}theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = {size} := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) i
''';cond=lambda i:f'wantedMask ({i})=outMask ({i})';pg,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U13NextBalanced
open U13NextBalanced Q7Rup
{opt}theorem OMA.solution : {ns(pp)}.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec {state}]
  by_cases h : i<{cnt}
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-{cnt} < {size} := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-{cnt}) hj
    change Sat f (wantedMask (i-{cnt}))
    rw [q]
    exact outGood f good _ hj
''';lp=emit('proofs',t,s)
# Complete exact map metadata, not generated final transfer proof or other packet leaves.
mapout=[ix[x]for x in outids];assert all(mask(ids[j])==mask(x)for x,j in zip(outids,mapout));assert len(mapout)==3928
obj=dict(status='SOURCE_ONLY_BOUNDED_REPRESENTATIVE_NO_FULL_LEAN_NO_RUNTIME',parentSource=prior,originalTarget=target,inputCut=a0,outputCut=b0,packetCount=len(records),rows=sum(x['rows']for x in records),hints=sum(x['hints']for x in records),maxPacketHints=max(x['hints']for x in records),inputRows=old,appendRows=counts[-1],exactFinalMapRows=len(mapout),inheritedFinalRows=sum(i<old for i in mapout),freshFinalRows=sum(i>=old for i in mapout),exactAllHintMasks=True,allOriginalRowsPreserved=True,sharedRoot=rp,firstAncestors=ances,firstLeaf=lp,balancedPlan=planNodes,records=records,files=files,finalMapOrdinals=mapout,remainingSourceNotGenerated=True)

assert obj['rows']==518 and obj['hints']==15995

oldmeta=json.loads(json.dumps(obj));firstFiles=dict(files)
sharedRoot=oldmeta['sharedRoot'];R=pathlib.Path(sharedRoot).stem;N=ns(R);sharedSourceSHA=files[sharedRoot]['sha256'];allstates=states;allcounts=counts
for node in planNodes:
 if node['kind']!='reduction':continue
 a,mid,b=node['inputState'],node['mid'],node['outputState'];rr=pathlib.Path(node['file']).stem;t=node['target'];pp=node['prev'];nn=ns(rr)
 ss=f'''{imp(pp)}\nimport Mathlib\nnamespace {nn}
def H1 : Prop := ∀ f : Nat → Bool, ({valid(states[a],counts[a])}) → {valid(states[mid],counts[mid])}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(states[mid],counts[mid])}) → {valid(states[b],counts[b])}
{opt}theorem main : H1 → H2 → {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end {nn}
'''
 if node['file'] in files:assert sources[node['file']]==ss
 else:emit('reductions',rr,ss)

final=R+'.H2';M=final+'.R1';MN=ns(M);ranges=[(0,960),(960,1920),(1920,2880),(2880,len(outids))];cnt=counts[-1];mapout=oldmeta['finalMapOrdinals'];assert len(mapout)==len(outids)and all(mask(ids[j])==mask(x)for x,j in zip(outids,mapout));parts=[f'∀ f : Nat → Bool, ({valid(states[-1],cnt)}) → ∀ i : Nat, {a} ≤ i → i < {b} → ∃ k, ((Classical.choose {outBank}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'for a,b in ranges]
s=imp(R)+'\nimport Mathlib\nnamespace '+MN+'\n'+''.join(f'def H{i+1} : Prop := {q}\n'for i,q in enumerate(parts))+opt+f'''theorem main : H1 → H2 → H3 → H4 → {N}.H2 := by
  intro a b c d f hf i hi
  by_cases q1 : i < 960
  · exact a f hf i (by omega) q1
  by_cases q2 : i < 1920
  · exact b f hf i (by omega) q2
  by_cases q3 : i < 2880
  · exact c f hf i (by omega) q3
  exact d f hf i (by omega) hi
end {MN}
''';emit('reductions',M,s)

assert all(files[f]==m for f,m in firstFiles.items())
newfiles={f:m for f,m in files.items() if f not in firstFiles}; assert len(newfiles)==len(packets)-len(ances) and all(f.startswith('reductions/') for f in newfiles)
meta=dict(status="SOURCE_ONLY remaining genuine roots; no packet/final map proofs",priorRepFiles=firstFiles,source=oldmeta,files=newfiles,finalMapRoot=M,finalMapRanges=ranges,remainingRootCount=len(newfiles),actualRepresentativePrerequisite="PENDING run52490451399; do not launch before strict actual representative seal")



def concrete_state(q):
 expr=decode(rootids);rw=[inBank]
 for j in range(q):
  expr=f'(fun i : Nat => if i<{counts[j]} then ({expr}) i else ({fexpr[j]}) (i-{counts[j]}))';rw=[states[j+1],*rw,N+f'.u13Fresh{j+1}']
 return expr,rw
def packet_body(q,t,pp):
 a,b=packets[q-1];cnt=old+a;rows=local[a:b];freshids=[i for i,m,h in rows];size=b-a;fresh=N+f'.u13Fresh{q}';state=states[q];prevBank=states[q-1];bankExpr,rw=concrete_state(q-1)
 rowset=set(freshids);external=sorted({x for _,_,hh in rows for x in hh if x not in rowset},key=ix.__getitem__);assert all(ix[x]<cnt for x in external);seed=[word(x)for x in external];assert seed and all(val(w)==mask(x)for w,x in zip(seed,external));localidx={x:j for j,x in enumerate(external)};localidx.update({x:len(external)+j for j,x in enumerate(freshids)});prog=[];ms=list(map(val,seed));hc=0
 for nid,m,hh in rows:
  ws=word(nid);assert val(ws)==mask(nid);bad=val(ws);code=0;hc+=len(hh)
  for pos,x in enumerate(hh):
   j=localidx[x];assert j<len(ms) and ms[j]==mask(x) and j<32768;code|=j<<(15*pos);u=ms[j]&~bad
   if not u:assert pos==len(hh)-1;break
   assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
  else:raise AssertionError('no conflict')
  prog.append((ws,len(hh),code));ms.append(val(ws))
 assert hc<=900 and hc==records[q-1]['hints'];outs=[(len(external)+j,word(x))for j,x in enumerate(freshids)];assert all(ms[j]==val(w)for j,w in outs)

 # Use direct origin branch routing: input decoder or exact fresh witness, no nested append bank expansion.
 def bex(a,b):
  if b-a==1:
   return f'({decode(rootids)}) i' if a==0 else f'({fexpr[a-1]}) (i-{counts[a-1]})'
  m=(a+b)//2
  return f'(if i<{counts[m-1]} then {bex(a,m)} else {bex(m,b)})'
 bankExpr=f'(fun i : Nat => {bex(0,q)})'
 def proof(a,b,d):
  sp=' '*d
  if b-a==1:
   if a==0:return [sp+'have v := hs0 i (by omega)',sp+f'rw [Classical.choose_spec {inBank}] at v',sp+'exact v']
   return [sp+f'have v := hg{a} (i-{counts[a-1]}) (by omega)',sp+f'rw [Classical.choose_spec {N}.u13Fresh{a}] at v',sp+'exact v']
  m=(a+b)//2;th=counts[m-1];h=f'hm{m}'
  return [sp+f'by_cases {h} : i < {th}',sp+f'· simp only [if_pos {h}]',*proof(a,m,d+2),sp+f'· simp only [if_neg {h}]',*proof(m,b,d+2)]
 s=f'{imp(pp)}\nimport Mathlib\n'+engine+f'\nnamespace U13NextBalanced\nopen Q7Rup\ndef bankIn : Nat → Nat := {bankExpr}\n{opt}theorem originGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {prevBank}) j)) (i : Nat) (hi : i<{cnt}) : Sat f (bankIn i) := by\n  have hs{q-1} := h\n'
 for j in range(q-1,0,-1):
  s+=f'  have hv{j} := {N}.u13Pull{j} f hs{j}\n  have hs{j-1} := hv{j}.1\n  have hg{j} := hv{j}.2\n'
 s+='  unfold bankIn\n'+'\n'.join(proof(0,q,2))+'\n'
 s+=f'def ws : List Nat := {fmt(seed,hex)}\ndef ts : List Step := {fmt(prog,lambda x:f"⟨{hex(x[0])},{x[1]},{hex(x[2])}⟩")}\ndef os : List (Nat × Nat) := {fmt(outs,lambda x:f"({x[0]},{hex(x[1])})")}\ndef seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)\ntheorem wsLen : ws.length = {len(seed)} := by decide +kernel\n'+packed_ref('seedRef',[ix[x]for x in external],13)
 cond=lambda i:f'seedRef ({i})<{cnt} ∧ seedMask ({i})=bankIn (seedRef ({i}))';pg,dp=paged('seed',0,len(seed),lambda j,n:f'theorem seedPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by decide +kernel');s+=pg+'\n'+opt+f'theorem seedEq (i : Nat) (hi : i<{len(seed)}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem seedGood (f : Nat → Bool) (h : ∀ j<{cnt}, Sat f ((Classical.choose {prevBank}) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨b,q⟩ := seedEq i hn
  have v := originGood f h (seedRef i) b
  rw [← q] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
{opt}theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = {size} := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose {fresh}) i
''';cond=lambda i:f'wantedMask ({i})=outMask ({i})';pg,dp=paged('out',0,size,lambda j,n:f'theorem outPg{j} : ∀ k : Fin {n}, {cond(str(j)+"+k.val")} := by\n  unfold wantedMask\n  rw [Classical.choose_spec {fresh}]\n  decide +kernel');s+=pg+'\n'+opt+f'theorem outEq (i : Nat) (hi : i<{size}) : {cond("i")} := by\n'+dp+'\n'
 s+=f'''{opt}theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<{size}) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U13NextBalanced
open U13NextBalanced Q7Rup
{opt}theorem OMA.solution : {ns(pp)}.H{t.rsplit('.H',1)[1]} := by
  intro f hf i hi
  rw [Classical.choose_spec {state}]
  by_cases h : i<{cnt}
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-{cnt} < {size} := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-{cnt}) hj
    change Sat f (wantedMask (i-{cnt}))
    rw [q]
    exact outGood f good _ hj
''';return s
q=8
node=next(x for x in planNodes if x['kind']=='proof' and x['packet']==q)
pp=node['prev'];t=node['target'];f=emit('proofs',t,packet_body(q,t,pp))
selected=[f for f in files if f.startswith('reductions/') and t.startswith(pathlib.Path(f).stem+'.H')]+[f]
selected.sort(key=lambda f:(f.startswith('proofs/'),len(f)))
assert selected[0]==sharedRoot and selected[-1]==f and len(selected)>=2

def origin_route(i,a,b):
 if b-a==1:return a
 m=(a+b)//2
 return origin_route(i,a,m) if i<counts[m-1] else origin_route(i,m,b)
for i in range(counts[q-1]):
 j=origin_route(i,0,q)
 if j==0: x=rootids[i]
 else:
  start=packets[j-1][0]
  x=local[start+i-counts[j-1]][0]
 assert x==ids[i] and mask(x)==mask(ids[i])
meta=dict(schema='q7.u13.sixth-left.direct-origin-representative.source-only.v1',status='SOURCE_ONLY no Lean; midpoint prerequisite pending',parentSource=prior,inputCut=a0,outputCut=b0,rootCount=len(packets)+1,packetCount=len(packets),rows=len(local),hints=sum(x['hints'] for x in records),maxPacketHints=max(x['hints']for x in records),inputRows=old,outputRows=len(outids),appendRows=counts[-1],selectedPacket=q,selectedRecord=records[q-1],selectedFiles={f:files[f]for f in selected},sharedRoot=sharedRoot,leaf=f,balancedPlan=planNodes,records=records,exactAllHintMasks=True,directOriginBank=True,directOriginOrdinalRoundtrip=counts[q-1],allOriginalRowsPreserved=True,finalMapOrdinals=mapout)
print(json.dumps(dict(meta=meta,sources={f:sources[f]for f in selected}),ensure_ascii=False))
