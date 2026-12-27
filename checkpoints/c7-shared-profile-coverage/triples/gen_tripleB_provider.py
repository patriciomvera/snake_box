"""Source-only root provider for exact archived TripleB RUP (no solver calls)."""
import sys,re,json,hashlib,zipfile,shutil
from pathlib import Path
sys.path.insert(0,str(Path('../c5triangle').resolve()))
import gen_rup_chunks as R
out=Path('private-triples/TripleB-direct')
out.mkdir(exist_ok=True)
cnf=Path('private-triples/TripleB-inputs/exactTripleB.cnf')
lrat=Path('private-triples/TripleB-inputs/exactTripleB.lrat')
assert hashlib.sha256(cnf.read_bytes()).hexdigest()=='600ff44abec9fa0b27320eb6d3d451a9183e4ba328c85cf85d9c78fa68d2226c'
assert hashlib.file_digest(lrat.open('rb'),'sha256').hexdigest()=='0aec59cd74bdb9d2c73d27b1ebeac032bbe77368db7f232ed8c6af76bfc3aabe'
roots,rows,words,last=R.parse(cnf,lrat)
used=sorted({int(x) for _,_,rr in rows for x in rr if x<len(roots)})
clauses=[None]+[tuple(map(int,l.split()[:-1])) for l in cnf.read_text().splitlines()[1:]]
assert len(clauses)==len(roots)
def call(i):
 c=clauses[i];a=c[0];x=(abs(a)-1)%64;s=(abs(a)-1)//64
 if abs(a)>=345:
  if a>0:return '(finish h)'
  n,j=divmod(-a-345,7)
  if not n:r=f'start h {j+1}'
  else:r=('inc' if c[-1]<345 else 'prev')+f' h {n-1} {j+1}'
 elif -a>=281:r=f'pinD h {-a-281} {(c[-1]-1)//64}'
 elif -a>=257:r=f'conC h {(-a-257)//2}'
 elif -a>=129:r=f'bitC h {x} {s-2} {((c[-1]-257)%12)//2}'
 elif len(c)==1:r=('pinC' if a>0 else 'forced')+f' h {x} {s}'
 elif a>0:
  if len(c)==2:r=f'filled h {x}'
  else:
   xs=[(n-1)%64 for n in c];u=xs[0]^1
   r=f'row h {u} {s} {xs}'
 elif len(c)==4:
  if all((x^y).bit_count()==1 for x,y in [(abs(a)-1,abs(v)-1) for v in c[1:]]):r=f'up h {-a} {[-v for v in c[1:]]}'
  else:r=f'cycle h {[-v for v in c]}'
 else:r=f'low h {-a} {list(c[1:7])}'
 return '('+r+' (by decide))'
# Compare the regenerated root bridge expressions with every historical checked root.
z=zipfile.ZipFile('private-triples/TripleB-checked.zip');s=z.read('Link.lean').decode()
parts=re.split(r'(?m)^theorem linkRoots([LR]*)\s',s);terms=[]
for j in range(1,len(parts),2):
 body=parts[j+1].split(':=',1)[1]
 if not body.lstrip().startswith('⟨'):continue
 depth=0;start=None
 for i,c in enumerate(body):
  if c=='(':
   if depth==0:start=i
   depth+=1
  elif c==')':
   depth-=1
   if depth==0 and start is not None:terms.append(body[start:i+1]);start=None
# Recover the original ordered historical root mapping from the exact
# theorem call sequence. No need to allocate the binary-resolved DAG.
from collections import defaultdict
candidates=defaultdict(list)
for i in range(1,len(clauses)):candidates[call(i)].append(i)
hist=[];prev=0
for t in terms:
 ids=[i for i in candidates[t] if i>prev]
 assert ids,t
 hist.append(ids[0]);prev=ids[0]
data=''.join(str(i)+' '+str(R.mask(clauses[i]))+'\n' for i in hist)
expected='52f31c1a7c340e59305a218aaf4fe463d94f3e3939448552e9cdf260c01721a8'
actual=hashlib.sha256(data.encode()).hexdigest()
assert actual==expected,(len(hist),actual)
assert set(used).issubset(hist)
print('matched',len(hist),'exact historical root expressions and root_ids SHA',actual,'RUP-visible roots',len(used),'additions',len(rows),'hints',sum(len(rr)for _,_,rr in rows),flush=True)
# Standalone public source header, no private imports or data. C7 base only, not coverage row table.
base=Path('Base.lean').read_text();phys=Path('TripleBPhysical.lean').read_text().split('\n',1)[1]
makephys=Path('ModelHelpers.lean').read_text().split('def neighbours')[0]+'end Q7.OrbitH7\n'
(out/'TripleBHeader.lean').write_text(base+phys+makephys)
(out/'RupReplay5.lean').write_bytes(Path('../c5triangle/RupReplay5.lean').read_bytes())
(out/'RupList5.lean').write_bytes(Path('../c5triangle/RupList5.lean').read_bytes())
(out/'TripleBRupRoots.lean').write_text('import RupReplay5\nnamespace Q7Direct.TripleBRupRoots\nset_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\ndef words : List Nat := ['+', '.join(hex(roots[i]) for i in used)+']\nend Q7Direct.TripleBRupRoots\n')
modules=[];strips=[];stats={}
for k in range(0,len(used),256):
 mod=f'TripleBRootProof{k//256:03}';text='import TripleBHeader\nimport RupReplay5\nnamespace TripleBRoot\nopen Wedge CertH7 Q7.OrbitH7\n'
 for j in range(k,min(k+256,len(used)),32):
  group=used[j:min(j+32,k+256,len(used))];tag=f'R{j:05d}'
  text+=f'def {tag}Words : List Nat := ['+', '.join(hex(roots[r]) for r in group)+']\n'
  text+=f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem {tag}Proof {{p : Wedge.Path}} {{d t : List Nat}} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ {tag}Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [{tag}Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with {('|'.join(['rfl']*len(group)))}
'''
  for i in group:text+='  · exact '+call(i)+'\n'
  strips.append((mod,tag))
 text+='end TripleBRoot\n'
 assert len(text.encode())<=512*1024
 (out/(mod+'.lean')).write_text(text);modules.append(mod)
# check exact global root-word ordering without depending on the physical path.
text='import TripleBRupRoots\n'+''.join('import '+m+'\n' for m in modules)
text+='namespace TripleBRoot\nopen Wedge CertH7 Q7.OrbitH7\n'
text+='def strips : List (List Nat) := ['+', '.join(t+'Words' for _,t in strips)+']\n'
text+='''set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem mapping : Q7Direct.TripleBRupRoots.words = strips.flatten := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem rootsSound {p : Wedge.Path} {d t : List Nat} (h : Physical d t p) :
  ∀ w ∈ Q7Direct.TripleBRupRoots.words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  rw [mapping] at hw
  obtain ⟨s,hs,m⟩ := List.mem_flatten.mp hw
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with '''+'|'.join(['rfl']*len(strips))+'\n'
for _,t in strips:text+='  · exact '+t+'Proof h w m\n'
text+='end TripleBRoot\n'
(out/'TripleBRootProvider.lean').write_text(text)
(out/'BUILD-PHYSICAL.txt').write_text('\n'.join(['RupReplay5','RupList5','TripleBHeader','TripleBRupRoots']+modules+['TripleBRootProvider'])+'\n')
(out/'provider.json').write_text(json.dumps({'tag':'TripleBRup','used_root_ids':used,'archived_root_count':len(hist),'archived_root_mapping_verified':True,'used_roots':len(used),'clauses':len(roots)-1,'reachable_rup_additions':len(rows),'ordered_hints':sum(len(rr)for _,_,rr in rows),'modules':modules},indent=2)+'\n')
print('provider modules',len(modules),'physical source bytes',sum(p.stat().st_size for p in out.glob('*.lean')),flush=True)
