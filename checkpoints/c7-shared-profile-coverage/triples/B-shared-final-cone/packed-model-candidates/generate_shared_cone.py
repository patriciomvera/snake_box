SP="let p:List Nat:=[0,3,63]\nlet N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))\nlet E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0\nlet D:=fun x:Nat=>281+x\nlet T:=fun x j:Nat=>344+7*x+j\nlet S:=fun f:Nat\u2192Bool=>\n (\u2200 x\u2208p, f (x+1)\u2227f (x+65)\u2227\u2200 b\u2208[0,64],\u2203 j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))\u2227\n (\u2200 i:Fin 128,f (i.val+1)\u2192(N i.val).countP f\u22642\u2227(2\u2264(N i.val).countP f\u2228(E i.val\u2227f (129+i.val))))\u2227\n (\u2200 i:Fin 128,E i.val\u2192f (129+i.val)\u2192\u2200 j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))\u2227\n (\u2200 j:Fin 12,\u00ac(f (257+2*j.val)\u2227f (258+2*j.val)))\u2227\n (\u2200 x:Fin 64,\u00acE x.val\u2192let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));\n ((m = 0) \u2192 f (x.val+1) \u2228 f (x.val+65)) \u2227 ((1 < m) \u2192 \u00ac f (x.val+1) \u2227 \u00ac f (x.val+65))) \u2227\n (\u2200 i:Fin 128,\u2200 j l:Fin 7,j<l\u2192\u00aci.val.testBit j.val\u2192\u00aci.val.testBit l.val\u2192\n \u00ac(f (i.val+1)\u2227f (1+(i.val^^^(1<<<j.val)))\u2227f (1+(i.val^^^(1<<<l.val)))\u2227f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))\u2227\n (\u2200 x:Fin 64,f (D x.val)\u2192f (x.val+1)\u2227f (x.val+65))\u2227\n (\u2200 x:Fin 64,\u2200 j:Fin 7,f (T (x.val+1) (j.val+1))\u2192(f (T x.val (j.val+1))\u2228f (D x.val))\u2227(0<j.val\u2192f (T x.val (j.val+1))\u2228f (T x.val j.val)))\u2227\n (\u2200 j:Fin 7,\u00acf (T 0 (j.val+1)))\u2227f (T 64 7)\n"
PARENT="OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1"
NS="OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1"
import zipfile,io,pathlib,heapq,hashlib,gzip,base64,json,sys
p=pathlib.Path(sys.argv[1]);z=zipfile.ZipFile(io.BytesIO((p/'TripleB-checked.zip.001').read_bytes()+(p/'TripleB-checked.zip.002').read_bytes()))
get=lambda name: z.read(next(n for n in z.namelist() if n==name or n.endswith('/'+name)))
cnf=get('p.cnf');lrat=get('p.lrat')
assert hashlib.sha256(cnf).hexdigest()=='600ff44abec9fa0b27320eb6d3d451a9183e4ba328c85cf85d9c78fa68d2226c'
assert hashlib.sha256(lrat).hexdigest()=='0aec59cd74bdb9d2c73d27b1ebeac032bbe77368db7f232ed8c6af76bfc3aabe'
base={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate([l for l in cnf.splitlines() if l and not l.startswith((b'p',b'c'))],1)}
rows={}
for l in lrat.splitlines():
 t=l.split()
 if len(t)>2 and t[1]!=b'd':
  k=int(t[0]);a=list(map(int,t[1:]));i=a.index(0);rows[k]=(tuple(a[:i]),a[i+1:-1])
del lrat,cnf
cost=lambda k:3+sum(len(str(v))+2 for v in rows[k][0])
def cut(lim):
 live={349261,349258};done=set();sz=sum(cost(k) for k in live);hints=0;roots=set()
 while live:
  best=None
  for t in live:
   deps={j for j in rows[t][1] if j in rows and j not in done and j not in live}
   d=sum(cost(j) for j in deps)-cost(t)
   if sz+d>lim:continue
   sc=(d,-len(rows[t][1]),-t)
   if best is None or sc<best[0]:best=(sc,t,deps,d)
  if best is None:break
  _,t,deps,d=best
  live.remove(t);done.add(t);live.update(deps);sz+=d;hints+=len(rows[t][1]);roots.update(j for j in rows[t][1] if j not in rows)
  if hints>=85000:break
 return sorted(done),sorted(live),sorted(roots),hints
def bits(c):return sum(1<<(2*abs(x)+(x<0)) for x in set(c))
hx=lambda x:hex(x)
def lit(c):return '['+', '.join(map(str,c))+']'
def pos(k,proof):return f'q7_literal_word (f:=f) (k:={k}) (b:=true) {proof} (by decide)'
def neg(k,proof):return f'q7_literal_word (f:=f) (k:={k}) (b:=false) (Bool.eq_false_iff.mpr {proof}) (by decide)'
def fin(i):return '⟨'+str(i)+',by decide⟩'
def rootproof(c):
 a=c[0];res=[]
 if a>=345:return ['exact '+pos(a,'hfinish')]
 if -a>=345:
  n,j=divmod(-a-345,7);j+=1
  if n==0:return ['exact '+neg(-a,f'(hstart {fin(j-1)})')]
  x=n-1;res=[f'by_cases h : f {-a}',f'· have w := hcnt {fin(x)} {fin(j-1)} h']
  if c[-1]<345:res+=['  rcases w.1 with w|w','  · exact '+pos(c[1],'w'),'  · exact '+pos(c[2],'w')]
  else:res+=['  rcases w.2 (by decide) with w|w','  · exact '+pos(c[1],'w'),'  · exact '+pos(c[2],'w')]
  return res+['· exact '+neg(-a,'h')]
 if -a>=281:
  x=-a-281;side=(c[-1]-1)//64
  return [f'by_cases h : f {-a}','· exact '+pos(c[-1],f'((hdelta {fin(x)} h).{side+1})'),'· exact '+neg(-a,'h')]
 if -a>=257:
  j=(-a-257)//2
  return [f'by_cases h : f {-a}',f'· have w : ¬ f {-c[1]} := fun w => hcon {fin(j)} ⟨h,w⟩','  exact '+neg(-c[1],'w'),'· exact '+neg(-a,'h')]
 if -a>=129:
  i=-a-129;j=((c[-1]-257)%12)//2
  return [f'by_cases h : f {-a}','· exact '+pos(c[-1],f'(hbit {fin(i)} (by decide) h {fin(j)})'),'· exact '+neg(-a,'h')]
 if len(c)==1:
  x=(abs(a)-1)%64;side=(abs(a)-1)//64
  if a>0:return ['exact '+pos(a,f'((hp {x} (by decide)).'+('1' if side==0 else '2.1')+')')]
  return ['exact '+neg(-a,f'((hfill {fin(x)} (by decide)).2 (by decide)).{side+1}')]
 if a>0:
  x=(a-1)%64
  if len(c)==2:return [f'rcases (hfill {fin(x)} (by decide)).1 (by decide) with h|h','· exact '+pos(c[0],'h'),'· exact '+pos(c[1],'h')]
  xs=[(v-1)%64 for v in c];u=xs[0]^1;side=(a-1)//64;b=64*side;w=bits(c)
  return [f'obtain ⟨j,h⟩ := (hp {u} (by decide)).2.2 {b} (by decide)',f'have hm : ∀ j : Fin 6, ({hx(w)} : Nat).testBit (2*(1+(({u}+{b}) ^^^ (1 <<< j.val)))) = true := by decide','exact q7_literal_word (b:=true) h (hm j)']
 if len(c)==4 and all(((abs(a)-1)^(abs(v)-1)).bit_count()==1 for v in c[1:]):
  i=-a-1;ns=[(i^(1<<j))+1 for j in range(7)];a1,a2,a3=map(abs,c[1:])
  return [f'rcases q7_root_upper (f:=f) (i:={i+1}) (a:={a1}) (b:={a2}) (c:={a3}) (ns:={lit(ns)}) (fun h => (hdeg {fin(i)} h).1) (by decide) (by decide) with h|h|h|h',
    '· exact '+neg(i+1,'h'),'· exact '+neg(a1,'h'),'· exact '+neg(a2,'h'),'· exact '+neg(a3,'h')]
 if len(c)==4:
  i=-a-1;j=((i^(-c[1]-1)).bit_length()-1);k=((i^(-c[2]-1)).bit_length()-1)
  assert j<k and i&(1<<j|1<<k)==0
  v=list(map(abs,c))
  return [f'by_cases h0 : f {v[0]}',f'· by_cases h1 : f {v[1]}',f'  · by_cases h2 : f {v[2]}',f'    · have h3 : ¬ f {v[3]} := fun h3 => hcycle {fin(i)} {fin(j)} {fin(k)} (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩','      exact '+neg(v[3],'h3'),'    · exact '+neg(v[2],'h2'),'  · exact '+neg(v[1],'h1'),'· exact '+neg(v[0],'h0')]
 i=-a-1;ns=[(i^(1<<j))+1 for j in range(7)];rest=list(c[1:7]);omit=next(x for x in ns if x not in rest);w=bits(c)
 res=[f'rcases q7_root_lower (f:=f) (i:={i+1}) (omitted:={omit}) (ns:={lit(ns)}) (rest:={lit(rest)}) (fun h => (hdeg {fin(i)} h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h','· exact '+neg(i+1,'h'),f'· have hm : ∀ y ∈ ({lit(rest)} : List Nat), ({hx(w)} : Nat).testBit (2*y) = true := by decide','  exact q7_literal_word (b:=true) h (hm y hy)']
 if len(c)==8:res+=['· exact '+pos(c[-1],'h.2')]
 else:res+=[f'· exact False.elim ((by decide : ¬ (((List.range 6).countP ({i}%64).testBit)%2=0)) h.1)']
 return res
even=sum(1<<(2*i) for i in range(801));odd=even*2
flip=lambda x:((x&even)<<1)|((x&odd)>>1)
def emit(lim):
 done,front,roots,hints=cut(lim)
 # Four genuine grouped frontier hypotheses, balanced source size. 
 groups=[[] for _ in range(4)];sz=[0]*4
 for k in sorted(front,key=lambda k:-len(lit(rows[k][0]))):
  j=min(range(4),key=lambda j:sz[j]);groups[j].append(k);sz[j]+=len(lit(rows[k][0]))+2
 assert all(groups)
 # exact S prefix and target namespace supplied by caller
 H=[]
 for group in groups:
  H.append(SP+'∀ f, S f → ∀ c ∈ (['+', '.join(lit(rows[k][0]) for k in group)+'] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)')
 if max(map(len,H))>2000:return None,{'reason':'hypothesis too long','sizes':list(map(len,H))}
 lines=[f'import {PARENT.replace("OMA.","OMAReductions.")}','import Mathlib',f'namespace {NS}',f'open {PARENT}']
 for j,h in enumerate(H,1):lines+=['def H'+str(j)+' : Prop :=',h]
 lines+=['set_option maxRecDepth 524288 in','set_option maxHeartbeats 2000000000 in',f'theorem main : H1 → H2 → H3 → H4 → {PARENT}.H2 := by','  intro h1 h2 h3 h4 f hs','  let Sat := fun w : Nat => ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0)','  have hs0 := hs','  rcases hs with ⟨hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish⟩']
 M={};names={};serial=0
 for j,g in enumerate(groups,1):
  for k in g:
   c=rows[k][0];m=bits(c);M[k]=m;names[k]=f'v{k}'
   lines+=[f'  have v{k} : Sat {hx(m)} := q7_signed_clause_word (h{j} f hs0 {lit(c)} (by decide)) (by decide)']
 for k in roots:
  c=base[k];m=bits(c);M[k]=m;names[k]=f'v{k}';lines+=[f'  have v{k} : Sat {hx(m)} := by']+['    '+s for s in rootproof(c)]
 # exact binary RUP replay, not SAT/path search
 res=0;weak=0
 for k in done:
  c,refs=rows[k];target=bits(c);ass=target;stack=[];conflict=False
  for j in refs:
   u=M[j];v=u&~ass
   if v==0:conflict=True;cur=names[j];break
   assert v&(v-1)==0,(k,j)
   if flip(v)&ass:continue
   stack.append((j,v));ass|=flip(v)
  assert conflict,(k,refs)
  for j,p in reversed(stack):
   q=flip(p)
   if not q&u:continue
   new=(u^q)|(M[j]^p);a,b=(cur,names[j]) if q&even else (names[j],cur)
   serial+=1;res+=1;name=f'b{serial}';lines.append(f'  have {name} : Sat {hx(new)} := q7_clause_resolve_shift {a} {b} {(p.bit_length()-1)//2}')
   u=new;cur=name
  assert not u&~target,(k,u,target)
  name=f'v{k}'
  if u==target:lines.append(f'  have {name} : Sat {hx(target)} := {cur}')
  else:
   weak+=1;lines.append(f'  have {name} : Sat {hx(target)} := q7_clause_or (y:={hx(target^u)}) {cur}')
  M[k]=target;names[k]=name
 lines+=['  constructor']
 for k,var in [(349261,35),(349258,99)]:
  lines += [f'  · obtain ⟨j,hj,hf⟩ := v{k}',f'    change (2^{2*var}:Nat).testBit j = true at hj',f'    have e : j = {2*var} := by simpa [Nat.testBit_two_pow,eq_comm] using hj','    subst j','    simpa using hf']
 lines+=[f'end {NS}','']
 out='\n'.join(lines).replace(' := ',':=').replace(' : Sat ',':Sat ');meta={'limit':lim,'additions':len(done),'hints':hints,'roots':len(roots),'frontier':len(front),'group_counts':list(map(len,groups)),'hypothesis_chars':list(map(len,H)),'binary_resolutions':res,'weakening':weak,'bytes':len(out.encode()),'sha256':hashlib.sha256(out.encode()).hexdigest(),'frontier_ids':groups}
 return out,meta
for lim in [int(sys.argv[2]) if len(sys.argv)>2 else 2400]:
 out,meta=emit(lim);print(json.dumps(meta),flush=True)
 if out:
  pathlib.Path(sys.argv[3] if len(sys.argv)>3 else 'direct-cone.lean').write_bytes(out.encode())
