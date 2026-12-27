"""Complete pure Lean modular source emission from independently verified exact
conditioned RUP traces. No solver, unsafe declarations, or external data IO in
Lean. Modules require an approved multi-file source verification environment.
Every root expression is the archived checked physical link, or one of the
exact D units derived from portPin/delta. Every RUP chunk has real imported
prior-output dependencies and its own kernel-decide obligation.
"""
import gzip,json,re,hashlib,shutil
from pathlib import Path
from collections import defaultdict
ROOT=Path('.')
OUT=Path('direct-project')
CAP=512*1024
BLOCK=256
GROUPS=[('P127','P127-exact-20',(0,12,48,7,20),[11,19,20]),
 ('P1221','P1221-exact-24',(0,12,48,21,24),[7,11,22,24,25,26,41,42,60]),
 ('P1231','P1231-exact-20',(0,12,48,31,20),[7,19,20,21,35,36,37,55,60]),
 ('P1231','P1231-exact-36',(0,12,48,31,36),[7,19,20,21,35,36,37,55,60])]
def sha(b):return hashlib.sha256(b).hexdigest()
def mask(ls):return sum(1<<(2*abs(x)+(x<0)) for x in set(ls))
def word(m):
 v=0;j=0
 while m:
  b=m&-m;k=b.bit_length()-1;assert 1<k<8192
  v|=k<<(13*j);m-=b;j+=1
 return v
def decode(w):
 m=0
 while w:
  k=w%8192;assert k>1;m|=1<<k;w//=8192
 return m
def list_nat(xs):return '['+', '.join(hex(x) for x in xs)+']'
def nlist(xs):return '['+', '.join(map(str,xs))+']'
def pairs(xs):return '['+', '.join(f'({a}, {b})' for a,b in xs)+']'
def code_refs(xs):
 t=0
 for i,x in enumerate(xs):
  assert 0<=x<32768;t|=x<<(15*i)
 return t
def rup(store,m,rs):
 a=m
 for idx in rs:
  d=store[idx] ^ (store[idx]&a)
  if not d:return True
  assert d.bit_count()==1
  k=d.bit_length()-1;a|=1<<(k^1)
 return False
def root_exprs(g):
 s=(ROOT/g/(g+'Link.lean')).read_text();parts=re.split(r'(?m)^theorem linkRoots([LR]*)\s',s);out=[]
 for i in range(1,len(parts),2):
  body=parts[i+1].split(':=',1)[1]
  if not body.lstrip().startswith('⟨'):continue
  depth=0;start=None
  for j,c in enumerate(body):
   if c=='(':
    if depth==0:start=j
    depth+=1
   elif c==')':
    depth-=1
    if depth==0 and start is not None:out.append(body[start:j+1]);start=None
 assert len(out)==len((ROOT/g/'root_ids').read_text().splitlines())
 return [x.replace('Higher.','Wedge.').replace('Q7.Orbit001247.','Wedge.') for x in out]
def unit_expr(v,D):
 if 281<=abs(v)<=344:
  x=abs(v)-281
  if v>0:
   assert x in D
   return f'(CertFive.posOk ((Q7.FiveReach.delta (p:=p) (d:=d) (t:=t) {x} (by decide)).mpr ((full {x}).mpr (by decide))))'
  assert x not in D
  return f'(CertFive.negOk (f:=Q7.FiveReach.total t p d) (i:=Q7.FiveReach.D {x}) (fun a => (by decide : {x} ∉ ({nlist(D)} : List Nat)) ((full {x}).mp ((Q7.FiveReach.delta (p:=p) (d:=d) (t:=t) {x} (by decide)).mp a))))'
 assert 1<=v<=128
 x,s=(v-1)%64,(v-1)//64;assert x in D
 return f'(Q7.FiveReach.portPin h {x} {s} ((full {x}).mpr (by decide)) (by decide))'
def context(D,xs):
 return f'{{p : Wedge.Path}} {{d t : List Nat}} (h : Q7.FiveReach.Physical d t p) (sub : {nlist(D[:4])} ⊆ d) (fit : Wedge.Fifth.Fits {nlist(D[:4])} {nlist(xs)} d) (full : ∀ x, x ∈ d ↔ x ∈ ({nlist(D)} : List Nat))'
def imports(ms):
 return ''.join('import '+x+'\n' for x in sorted(set(ms)))
def write(module,text,order,stats):
 b=text.encode();assert len(b)<=CAP,(module,len(b))
 assert not re.search(r'(?m)^\s*(sorry|admit|axiom|run_cmd)\b',text),module
 path=OUT/(module+'.lean');path.write_bytes(b);order.append(module)
 stats[module]={'sha256':sha(b),'bytes':len(b)}
def root_modules(g,name,D,xs,roots,used,units,order,stats):
 terms=root_exprs(g);old=len(terms);assert old+len(units)==len(roots)
 # Exact input CNF and original root table must agree; units match their signed masks.
 org=[int(l.split()[1])for l in (ROOT/g/'root_ids').read_text().splitlines()]
 assert org==[roots[i] for i in range(1,old+1)]
 assert [roots[i]for i in range(old+1,len(roots)+1)]==[mask([v]) for v in units]
 used_roots=sorted(k for k in used if k in roots)
 loc={}
 for block in range(0,len(used_roots),256):
  mod=f'{name}Root{block//256:03}'
  s=imports(['C5Physical','RupReplay5'])+f'namespace {name}\nopen Wedge CertFive Q7.FiveReach\n'
  for i in range(block,min(block+256,len(used_roots)),32):
   rr=used_roots[i:min(i+32,block+256,len(used_roots))]
   tag=f'R{i:05d}'
   w=[word(roots[r])for r in rr]
   assert [decode(x)for x in w]==[roots[r]for r in rr]
   s+=f'def {tag}Words : List Nat := {list_nat(w)}\n'
   s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem {tag}Proof {context(D,xs)} :\n    ∀ w ∈ {tag}Words, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
   s+=f'  intro w hw\n  simp only [{tag}Words,List.mem_cons,List.not_mem_nil,or_false] at hw\n'
   if len(rr)==1:s+='  rcases hw with rfl\n'
   else:s+='  rcases hw with '+'|'.join(['rfl']*len(rr))+'\n'
   for j,r in enumerate(rr):
    expr=terms[r-1] if r<=old else unit_expr(units[r-old-1],D)
    s+='  · exact '+expr+'\n';loc[r]=(mod,tag+'Words',tag+'Proof',j)
  s+=f'end {name}\n'
  write(mod,s,order,stats)
 return loc,len(used_roots)
def final_source(name,last,D,xs):
 dl=nlist(D);rl=nlist(D[:4]);xl=nlist(xs);lastword=name+'.'+last+'Words';lastproof=name+'.'+last+'Proof'
 return f'''import {name}{last}
namespace {name}
open Wedge CertFive Q7.FiveReach
set_option maxHeartbeats 4000000 in
theorem exclude :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  (∀ n ∈ ({dl} : List Nat), has n) → False := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ({dl} : List Nat) ⊆ u := by
    intro x hx
    have lt : x < 64 := by simp at hx; omega
    exact Carries.port (has x hx) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ({dl}:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ({dl}:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::{dl} ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ {dl} by decide) hx))⟩
  have sub : ({rl}:List Nat) ⊆ u := fun x hx => incl ((show ({rl}:List Nat) ⊆ {dl} by decide) hx)
  have fit : Wedge.Fifth.Fits {rl} {xl} u := by
    refine ⟨{D[-1]},by decide,incl (by decide),?_⟩
    intro x hx
    exact (show ({dl}:List Nat) ⊆ {rl} ++ [{D[-1]}] by decide) ((full x).mp hx)
  have result := {last}Proof hp sub fit full 0 (by decide +kernel)
  exact Q7Rup.refute (by simpa [Q7Rup.val,Q7Rup.readBits] using result)
#print axioms exclude
end {name}
'''
def emit(g,dname,D,xs,order,stats):
 d=ROOT/dname
 certified=json.load(open(d/'verified-rup.json'));inputs=json.load(open(d/'conditioned-input-manifest.json'))
 assert certified['cnf_sha256']==inputs['conditioned_cnf_sha256']==sha((d/'subset.cnf').read_bytes())
 assert certified['lrat_gz_sha256']==sha((d/'subset.lrat.gz').read_bytes())
 assert tuple(inputs['D'])==D
 cnf=(d/'subset.cnf').read_text().splitlines();_,_,n,m=cnf[0].split();n,m=int(n),int(m)
 roots={i:mask(map(int,l.split()[:-1]))for i,l in enumerate(cnf[1:],1)};assert len(roots)==m
 rows={}
 with gzip.open(d/'subset.lrat.gz','rt') as f:
  for l in f:
   a=l.split()
   if a[1]=='d':continue
   k=int(a[0]);j=a.index('0');rows[k]=(mask(map(int,a[1:j])),tuple(map(int,a[j+1:-1])))
 goal=k;assert goal==certified['empty_clause_id'] and rows[goal][0]==0
 used={goal}
 for k,(mm,rs) in reversed(rows.items()):
  if k in used:used.update(rs)
 orderrows=[k for k in rows if k in used];last={}
 for k in orderrows:
  for a in rows[k][1]:assert a<k;last[a]=k
 name=g+'Exact'+str(D[-1])
 loc,rootused=root_modules(g,name,D,xs,roots,used,inputs['added_units'],order,stats)
 count=0;hints=0;maxext=0;maxout=0;maxchars=0
 for i in range(0,len(orderrows),BLOCK):
  ks=orderrows[i:i+BLOCK];lo,hi=ks[0],ks[-1]
  external=sorted({a for k in ks for a in rows[k][1] if a<lo});maxext=max(maxext,len(external))
  assert all(a in loc for a in external)
  outs=[k for k in ks if k==goal or last.get(k,0)>hi];assert outs
  maxout=max(maxout,len(outs))
  tag=f'C{count:04d}';mod=name+tag
  slots={k:j for j,k in enumerate(external+ks)};assert len(slots)==len(external)+len(ks)<32768
  # Pick exact source lists with actual proved earlier-output dependency.
  strips=sorted({loc[a][:3]for a in external})
  smap={s:j for j,s in enumerate(strips)}
  refs=[(smap[loc[a][:3]],loc[a][3])for a in external]
  srcwords=[x[1]for x in strips];proofs=[x[2]for x in strips]
  extm=[roots[a]if a in roots else rows[a][0]for a in external]
  dat=[];store=extm[:]
  for k in ks:
   mm,rs=rows[k];rslots=[slots[a]for a in rs]
   assert all(a<len(store)for a in rslots) and rup(store,mm,rslots),(dname,k)
   v=word(mm);assert decode(v)==mm
   c=code_refs(rslots);assert [(c>>(15*j))%32768 for j in range(len(rs))]==rslots
   dat.append(f'⟨{hex(v)}, {len(rs)}, {hex(c)}⟩')
   store.append(mm);hints+=len(rs)
  oo=[(slots[k],word(rows[k][0]))for k in outs]
  assert all(store[a]==decode(w)for a,w in oo)
  source=imports([s[0]for s in strips]+['C5Physical','RupReplay5'])+f'namespace {name}\nopen Wedge CertFive Q7.FiveReach\n'
  source+=f'def {tag}Lists : List (List Nat) := ['+', '.join(srcwords)+']\n'
  source+=f'def {tag}Refs : List (Nat × Nat) := {pairs(refs)}\n'
  source+=f'def {tag}WS : List Nat := Q7Rup.gather {tag}Lists {tag}Refs\n'
  source+=f'def {tag}Steps : List Q7Rup.Step := [\n  '+',\n  '.join(dat)+'\n]\n'
  source+=f'def {tag}OS : List (Nat × Nat) := ['+', '.join(f'({a}, {hex(w)})'for a,w in oo)+']\n'
  source+=f'def {tag}Words : List Nat := {tag}OS.map Prod.snd\n'
  source+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem {tag}MapOK : Q7Rup.indexOK {tag}Lists {tag}Refs = true := by decide +kernel\n'
  source+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem {tag}Check : Q7Rup.check {tag}WS {tag}Steps {tag}OS = true := by decide +kernel\n'
  source+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem {tag}Proof {context(D,xs)} : ∀ w ∈ {tag}Words, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
  source+=f'  have good : ∀ s ∈ {tag}Lists, ∀ w ∈ s, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n    intro s hs\n    simp only [{tag}Lists,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
  source+='    rcases hs with '+'|'.join(['rfl']*len(proofs))+'\n'
  for proof in proofs:source+=f'    · exact {proof} h sub fit full\n'
  source+=f'  have hw : ∀ w ∈ {tag}WS, Q7Rup.Sat (total t p d) (Q7Rup.val w) := Q7Rup.gather_sound {tag}Lists {tag}Refs good {tag}MapOK\n'
  source+=f'  have ho := Q7Rup.check_sound {tag}WS {tag}Steps {tag}OS hw {tag}Check\n'
  source+=f'  intro w hw\n  change w ∈ {tag}OS.map Prod.snd at hw\n  obtain ⟨o,hm,rfl⟩ := List.mem_map.mp hw\n  exact ho o hm\nend {name}\n'
  write(mod,source,order,stats);maxchars=max(maxchars,len(source.encode()))
  for j,k in enumerate(outs):loc[k]=(mod,tag+'Words',tag+'Proof',j)
  count+=1
 assert goal in loc and rows[goal][0]==0
 lasttag=loc[goal][1][:-5]
 write(name+'Final',final_source(name,lasttag,D,xs),order,stats)
 o={'name':name,'dname':dname,'D':D,'root_count':m,'used_root_count':rootused,'rup_actions':len(orderrows),'hint_refs':hints,'chunks':count,'max_external':maxext,'max_outputs':maxout,'max_chunk_bytes':maxchars,'goal':goal,'conditioned_cnf_sha256':certified['cnf_sha256'],'conditioned_lrat_sha256':certified['lrat_gz_sha256'],'final_theorem':name+'.exclude'}
 print(json.dumps(o),flush=True);return o
def combined(names):
 dls=[list(D)for _,_,D,_ in GROUPS]
 q=imports([n+'Final'for n in names])+'''namespace FourShared5
theorem exclude :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
'''
 q+=f'  ∀ r ∈ ({dls} : List (List Nat)), (∀ n ∈ r, has n) → False := by\n  intro s q inj adj a b c d e f total b2 c2 d2 e2 shape r hr hp\n'
 q+='  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr\n  rcases hr with '+'|'.join(['rfl']*len(names))+'\n'
 for n in names:q+=f'  · exact {n}.exclude s q inj adj a b c d e f total b2 c2 d2 e2 shape hp\n'
 return q+'#print axioms exclude\nend FourShared5\n'
if __name__=='__main__':
 OUT.mkdir(exist_ok=True);order=[];stats={}
 write('C5Physical',(Path('C5SourceHeader.lean') if Path('C5SourceHeader.lean').exists() else Path('C5Physical.lean')).read_text(),order,stats)
 write('RupReplay5',(Path('RupReplay5.lean') if Path('RupReplay5.lean').exists() else Path('../c5triangle/RupReplay5.lean')).read_text(),order,stats)
 results=[emit(*g,order,stats)for g in GROUPS]
 write('FourShared5',combined([o['name']for o in results]),order,stats)
 (OUT/'BUILD-ORDER.txt').write_text('\n'.join(order)+'\n')
 (OUT/'MODULES.json').write_text(json.dumps({'projects':results,'module_count':len(stats),'total_source_bytes':sum(a['bytes']for a in stats.values()),'max_module_bytes':max(a['bytes']for a in stats.values()),'modules':stats},indent=2)+'\n')
 print('total modules',len(stats),'bytes',sum(a['bytes']for a in stats.values()),'max',max(a['bytes']for a in stats.values()),flush=True)
