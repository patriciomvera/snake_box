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

def prefix_pack(n):
 targets=[349261,349258];seen=set();todo=targets[:]
 while todo:
  k=todo.pop()
  if k not in rows or k in seen:continue
  seen.add(k);todo.extend(rows[k][1])
 seq=sorted(seen);done=seq[:n];doneSet=set(done)
 boundary=sorted({j for k in seq[n:] for j in rows[k][1] if j in doneSet})
 roots=sorted({j for k in done for j in rows[k][1] if j not in rows})
 # exact prefix from original reachable order, no arbitrary proof dependencies
 assert all(all(j in roots or j in doneSet for j in rows[k][1]) for k in done)
 M={k:bits(base[k]) for k in roots};ix={k:i for i,k in enumerate(roots)};words=[M[k] for k in roots];ops=[]
 for k in done:
  c,refs=rows[k];target=bits(c);ass=target;stack=[];conflict=False
  for j in refs:
   u=M[j];v=u&~ass
   if v==0:conflict=True;cur=ix[j];break
   assert v&(v-1)==0,(k,j)
   if flip(v)&ass:continue
   stack.append((j,v));ass|=flip(v)
  assert conflict,(k,refs)
  for j,p in reversed(stack):
   q=flip(p)
   if not q&u:continue
   new=(u^q)|(M[j]^p);a,b=(cur,ix[j]) if q&even else (ix[j],cur)
   pivot=(p.bit_length()-1)//2
   calc=(words[a]^(1<<(2*pivot)))|(words[b]^(1<<(2*pivot+1)))
   assert calc==new
   ops.append((a,b,pivot));cur=len(words);words.append(new);u=new
  assert not u&~target,(k,u,target)
  M[k]=u;ix[k]=cur
 # Shared true prefix outputs only live clauses; actual minimization may strengthen archived clauses.
 masks=[M[k] for k in boundary];indices=[ix[k] for k in boundary]
 assert [words[i]for i in indices]==masks
 w=max(1,max(max(a,b)for a,b,k in ops).bit_length());pw=max(1,max(k for a,b,k in ops).bit_length());stride=2*w+pw;im=(1<<w)-1;pm=(1<<pw)-1;wm=(1<<stride)-1
 blocks=[]
 for start in range(0,len(ops),64):
  a=ops[start:start+64];word=sum((x|(y<<w)|(k<<(2*w)))<<(stride*j) for j,(x,y,k) in enumerate(a))
  for j,o in enumerate(a):
   t=(word>>(stride*j))&wm;assert (t&im,(t>>w)&im,(t>>(2*w))&pm)==o
  blocks.append((len(a),word))
 def array_tree(ids):
  if len(ids)==1:return f'(q7_array_single_sound (f:=f) v{ids[0]})'
  mid=len(ids)//2
  return f'(q7_array_append_sound {array_tree(ids[:mid])} {array_tree(ids[mid:])})'
 d=hx(words[0]);v0='v'+str(roots[0]);maskList='['+','.join(map(hx,masks))+']'
 lines=[f'theorem q7_B_prefix{n} (f : Nat \u2192 Bool) :',SP,f'S f \u2192 \u2200 w \u2208 ({maskList} : List Nat), \u2203 j, w.testBit j = true \u2227 f (j/2) = (j%2 == 0) := by','  dsimp only','  intro hs','  let Sat := fun w : Nat => \u2203 j, w.testBit j = true \u2227 f (j/2) = (j%2 == 0)','  have hs0 := hs','  rcases hs with \u27e8hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish\u27e9']
 for k in roots:
  c=base[k];a=c[0];mask=hx(M[k])
  if a<0 and abs(a)<129 and len(c)==4 and all(((abs(a)-1)^(abs(v)-1)).bit_count()==1 for v in c[1:]):
   i=-a-1;b,cc,dd=map(abs,c[1:]);lines.append(f'  have v{k} : Sat {mask} := q7_B_upper f {fin(i)} {b} {cc} {dd} hs0 (by decide) (by decide) (by decide)')
  elif a<0 and abs(a)<129 and len(c) in (7,8):
   i=-a-1;rest=list(c[1:7]);ns=[(i^(1<<j))+1 for j in range(7)];omit=next(x for x in ns if x not in rest)
   lines.append(f'  have v{k} : Sat {mask} := q7_B_lower f {fin(i)} {omit} {lit(rest)} hs0 (by decide) (by decide) (by decide) (by decide) (by decide)')
  else:lines+=[f'  have v{k} : Sat {mask} := by']+['    '+s for s in rootproof(c)]
 lines += [f'  let initial : Array Nat := #[{",".join(map(hx,words[:len(roots)]))}]',
 f'  have initialGood : \u2200 x \u2208 initial, Sat x := {array_tree(roots)}',
 '  let packed : List (Nat \u00d7 Nat) := ['+','.join(f'({n},{hx(b)})' for n,b in blocks)+']',
 f'  let prog : List (Nat \u00d7 Nat \u00d7 Nat) := packed.flatMap (fun b => (List.range b.1).map (fun j => let u := (b.2 >>> ({stride}*j)) &&& {wm}; (u &&& {im}, (u >>> {w}) &&& {im}, (u >>> {2*w}) &&& {pm})))',
 f'  let final := prog.foldl (fun acc op => acc.push ((acc.getD op.1 {d} ^^^ (1 <<< (2*op.2.2))) ||| (acc.getD op.2.1 {d} ^^^ (1 <<< (2*op.2.2+1))))) initial',
 f'  have finalGood : \u2200 x \u2208 final, Sat x := q7_array_replay_sound {v0} prog initial initialGood',
 f'  let indices : List Nat := [{",".join(map(str,indices))}]',
 f'  have same : indices.map (fun i => final.getD i {d}) = {maskList} := by rfl',
 '  intro x hx',
 '  rw [\u2190 same] at hx',
 '  obtain \u27e8i,_,rfl\u27e9 := List.mem_map.mp hx',
 f'  exact q7_array_getD_sound {v0} finalGood i','']
 out='\n'.join(lines).replace(' := ',':=').replace(' : Sat ',':Sat ')
 meta={'prefix_additions':n,'max_learned_id':done[-1],'roots':len(roots),'binary_ops':len(ops),'boundary_count':len(boundary),'strengthened_boundary':sum(M[k]!=bits(rows[k][0])for k in boundary),'bytes':len(out.encode()),'sha256':hashlib.sha256(out.encode()).hexdigest(),'boundary_ids_and_masks':[[k,hx(M[k]),hx(bits(rows[k][0]))]for k in boundary]}
 return out,meta
out,meta=prefix_pack(int(sys.argv[2]) if len(sys.argv)>2 else 500)
print(json.dumps(meta),flush=True);pathlib.Path(sys.argv[3] if len(sys.argv)>3 else 'prefix-helper.lean').write_bytes(out.encode())
