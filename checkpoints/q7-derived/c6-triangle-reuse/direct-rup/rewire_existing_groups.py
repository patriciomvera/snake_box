"""Rewire existing direct modular G-group source layouts to exact 32-root
chunks, using only generated text (no raw CNF/LRAT, no proof search).
Every D/B file checked byte-identical. For each A routing proof, independent
literal equality against the already generated exact D inputs is checked."""
from pathlib import Path
import re,ast,json,hashlib,sys
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def rec(g):
 d=Path('rup-groups')/g;m=json.load((d/'manifest.json').open());assert 'pre_root_chunk_hashes' not in m;old=m['source_sha256'].copy()
 cfg=g+'Config';R=f'Q7Direct.{g}Roots';nblocks=len(m['blocks'])
 rootrows=[];rootwords=[]
 for f in m['root_parts']:
  p=d/(f+'.lean');assert sha(p)==old[p.name]
  s=p.read_text().split('def rows : List (Rule × Nat) := [\n',1)[1].split('\n]',1)[0]
  for row in s.splitlines():
   r=row.strip().rstrip(',');word=re.search(r', (0x[0-9a-f]+)\)$',r)[1]
   rootrows.append(r);rootwords.append(int(word,16))
 assert len(rootwords)==m['root_count']
 N=(len(rootwords)+31)//32
 s=f'import RupReplay5\nnamespace {R}\nopen Q7Rup\n'
 for j in range(N):s+=f'set_option maxRecDepth 32768 in\ndef c{j} : List Nat := ['+', '.join(hex(w)for w in rootwords[32*j:32*(j+1)])+']\n'
 s+='set_option maxRecDepth 32768 in\ndef chunks : Array (List Nat) := #['+', '.join(f'c{j}'for j in range(N))+']\n'
 s+='def get (j : Nat) : List Nat := chunks[j]!\n'
 s+=f'def ValidRoots (f : Nat → Bool) : Prop := ∀ j, j<{N} → ∀ w∈get j, Sat f (val w)\nend {R}\n'
 (d/(g+'Roots.lean')).write_text(s)
 for j in range(N):
  name=f'{g}RootPart{j:03d}';s=f'''import {cfg}
import {g}Roots
namespace Q7Direct.{name}
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
set_option maxRecDepth 32768 in
def rows : List (Rule × Nat) := [
'''+',\n'.join('  '+r for r in rootrows[32*j:32*(j+1)])+f'''
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wordMatch : rows.map Prod.snd = {R}.get {j} := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked : TriangleRup.checked {cfg}.root {cfg}.root {cfg}.support {cfg}.pairs {cfg}.cap [] rows = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6) (sub : {cfg}.root ⊆ d)
    (fit : Higher.Family.Fits {cfg}.root {cfg}.pairs d)
    (lim : ((side true).map (penalty {cfg}.support w)).sum ≤ {cfg}.cap) :
    ∀ u ∈ {R}.get {j}, Q7Rup.Sat (model p d w) (Q7Rup.val u) := by
  rw [←wordMatch]
  exact TriangleRup.sound h c sub sub (by decide) rfl fit lim (by simp) rows checked
end Q7Direct.{name}
'''
  (d/(name+'.lean')).write_text(s)
 s=''.join(f'import {g}RootPart{j:03d}\n'for j in range(N))+f'''namespace Q7Direct.{g}RootProof
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : {cfg}.root ⊆ d) (fit : Higher.Family.Fits {cfg}.root {cfg}.pairs d) :
    {R}.ValidRoots (model p d w) := by
  have lim : ((side true).map (penalty {cfg}.support w)).sum ≤ {cfg}.cap :=
    budget h (fun x hx => sub ((by decide : {cfg}.support ⊆ {cfg}.root) hx)) (by decide)
  intro j hj
'''
 # Balanced cases avoid one enormous disjunction/omega search.
 def dispatch(lo,hi,indent='  '):
  if hi-lo==1:return f'{indent}have eq : j={lo} := by omega\n{indent}subst j\n{indent}exact {g}RootPart{lo:03d}.sound h c sub fit lim\n'
  mid=(lo+hi)//2
  return f'{indent}by_cases h{lo}_{hi} : j<{mid}\n'+indent+'·\n'+dispatch(lo,mid,indent+'  ')+indent+'·\n'+dispatch(mid,hi,indent+'  ')
 s+=dispatch(0,N)+f'end Q7Direct.{g}RootProof\n#print axioms Q7Direct.{g}RootProof.sound\n'
 (d/(g+'RootProof.lean')).write_text(s)
 outs={};joinparts=[];checked_inputs=0
 for k in range(nblocks):
  D=d/f'{g}D{k:05d}.lean';B=d/f'{g}B{k:05d}.lean';A=d/f'{g}A{k:05d}.lean'
  assert sha(D)==old[D.name] and sha(B)==old[B.name] and sha(A)==old[A.name]
  ds=D.read_text();inp=ast.literal_eval(re.search(r'def inputs : List Nat := (\[.*\])',ds)[1]);ol=ast.literal_eval(re.search(r'def outputs : List \(Nat × Nat\) := (\[.*\])',ds)[1])
  asrc=A.read_text();sources=re.search(r'def sources : List \(List Nat\) := (\[.*\])',asrc)[1][1:-1].split(', ');route=ast.literal_eval(re.search(r'def route : List \(Nat × Nat\) := (\[.*\])',asrc)[1])
  route2=[];direct=[]
  for a,b in route:
   x=sources[a]
   if x==R+'.words':
    route2.append((-1-b//32,b%32));direct.append(rootwords[b])
   else:
    n=int(re.fullmatch(r'Q7Direct\.'+g+r'B(\d{5})\.outputWords',x)[1]);assert n<k
    route2.append((n,b));direct.append(outs[n][b])
  assert direct==inp,k;checked_inputs+=len(inp)
  deps=sorted({j for j,i in route2});di={j:i for i,j in enumerate(deps)}
  routes=[(di[j],i)for j,i in route2]
  srcs=[f'{R}.get {-j-1}'if j<0 else f'Q7Direct.{g}B{j:05d}.outputWords'for j in deps]
  ans=f'Q7Direct.{g}A{k:05d}';bns=f'Q7Direct.{g}B{k:05d}'
  s=f'import {g}Roots\nimport {g}D{k:05d}\n'+''.join(f'import {g}D{j:05d}\n'for j in deps if j>=0)+f'''namespace {ans}
open Q7Rup
set_option maxRecDepth 32768 in
def sources : List (List Nat) := ['''+', '.join(srcs)+''']
set_option maxRecDepth 32768 in
def route : List (Nat × Nat) := ['''+', '.join(f'({a},{b})'for a,b in routes)+f''']
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem indices : indexOK sources route = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mapping : {bns}.inputs = gather sources route := by decide +kernel
end {ans}
'''
  A.write_text(s)
  s=f'''namespace {ans}
open Q7Rup
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sound {{f : Nat → Bool}} (h : {R}.ValidRoots f) : ∀ w ∈ {bns}.outputWords, Sat f (val w) := by
  apply {bns}.sound
  rw [mapping]
  apply gather_sound sources route _ indices
  intro s hs
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at hs
'''
  exp=lambda j:f'h {-j-1} (by decide)'if j<0 else f'Q7Direct.{g}A{j:05d}.sound h'
  if len(deps)==1:s+=f'  subst s\n  exact {exp(deps[0])}\n'
  else:s+='  rcases hs with '+'|'.join(['rfl']*len(deps))+'\n'+''.join('  · exact '+exp(j)+'\n'for j in deps)
  joinparts.append(s+f'end {ans}\n');outs[k]=[w for _,w in ol]
 for j in range(0,nblocks,16):
  k=j//16;end=min(j+16,nblocks)
  s=(f'import {g}J{k-1:04d}\n'if k else '')+''.join(f'import {g}A{i:05d}\nimport {g}B{i:05d}\n'for i in range(j,end))+''.join(joinparts[j:end])
  (d/f'{g}J{k:04d}.lean').write_text(s)
 f=d/(g+'Done.lean');s=f.read_text().replace(f'import {g}J{(nblocks-1)//16:04d}\n',f'import {g}J{(nblocks-1)//16:04d}\nimport {g}RootProof\n').replace(f'Q7Direct.{g}Roots.sound',f'Q7Direct.{g}RootProof.sound');f.write_text(s)
 m['pre_root_chunk_hashes']=old;m['root_chunks']=N;m['root_chunk_words']=32;m['root_parts']=[f'{g}RootPart{j:03d}'for j in range(N)]
 m['rewired_exact_input_words']=checked_inputs
 files=sorted(d.glob('*.lean'));m['source_sha256']={p.name:sha(p)for p in files};m['source_count']=len(files);m['source_bytes']=sum(f.stat().st_size for f in files)
 assert all(m['source_sha256'][f]==h for f,h in old.items()if re.fullmatch(g+r'[BD][0-9]{5}.lean',f))
 (d/'manifest.json').write_text(json.dumps(m,indent=2))
 print(g,'exact later-input words',checked_inputs,'root chunks',N,'D/B unchanged',nblocks,'source count',len(files),flush=True)
if __name__=='__main__':
 for g in sys.argv[1:]:rec(g)
