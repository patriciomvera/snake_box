"""Rewire G9 to the independently validated C4 32-root-word chunk layout.
Preserve every original D/B certificate module byte-for-byte. This script
only changes root model data/proof packing, A clause mappings and J joins."""
from pathlib import Path
import sys,json,hashlib,ast,re
sys.path.insert(0,str(Path('../c5triangle').resolve()))
from gen_rup_chunks import parse
from root_rules import constructors
d=Path('rup-final-groups/G9');m=json.load((d/'manifest.json').open());assert 'pre_root_chunk_hashes' not in m
old=m['source_sha256'].copy();g='G9';cfg='G9Config';nblocks=len(m['blocks'])
roots,rows,words,last=parse(Path('private/G9/p.cnf'),Path('private/G9/p.lrat'))
used=sorted({x for _,_,rr in rows for x in rr if x<len(roots)})
rules,C=constructors(g);assert len(used)==3197
N=(len(used)+31)//32
R='Q7Direct.G9Roots'
s=f'import RupReplay5\nnamespace {R}\nopen Q7Rup\n'
for j in range(N):s+=f'set_option maxRecDepth 32768 in\ndef c{j} : List Nat := ['+', '.join(hex(roots[i])for i in used[32*j:32*(j+1)])+']\n'
s+='set_option maxRecDepth 32768 in\ndef chunks : Array (List Nat) := #['+', '.join(f'c{j}'for j in range(N))+']\n'
s+='def get (j : Nat) : List Nat := chunks[j]!\n'
s+=f'def ValidRoots (f : Nat → Bool) : Prop := ∀ j, j<{N} → ∀ w∈get j, Sat f (val w)\nend {R}\n'
(d/'G9Roots.lean').write_text(s)
for j in range(N):
 name=f'G9RootPart{j:03d}';s=f'''import G9Config
import G9Roots
namespace Q7Direct.{name}
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
set_option maxRecDepth 32768 in
def rows : List (Rule × Nat) := [
'''+',\n'.join(f'  ({rules[i-1]}, {hex(roots[i])})'for i in used[32*j:32*(j+1)])+f'''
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
 # G9Config declarations live in Q7Direct.G9Config, so open that namespace
 # via Q7Direct at this child namespace, and explicit qualification stays clear.
 (d/f'{name}.lean').write_text(s)
s=''.join(f'import G9RootPart{j:03d}\n'for j in range(N))+f'''namespace Q7Direct.G9RootProof
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sound {{p : Path}} {{d w : List Nat}} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : {cfg}.root ⊆ d) (fit : Higher.Family.Fits {cfg}.root {cfg}.pairs d) :
    {R}.ValidRoots (model p d w) := by
  have lim : ((side true).map (penalty {cfg}.support w)).sum ≤ {cfg}.cap :=
    budget h (fun x hx => sub ((by decide : {cfg}.support ⊆ {cfg}.root) hx)) (by decide)
  intro j hj
  have cases : '''+' ∨ '.join(f'j={i}'for i in range(N))+''' := by omega
  rcases cases with '''+'|'.join(['rfl']*N)+'\n'
for j in range(N):s+=f'  · exact G9RootPart{j:03d}.sound h c sub fit lim\n'
s+='end Q7Direct.G9RootProof\n#print axioms Q7Direct.G9RootProof.sound\n';(d/'G9RootProof.lean').write_text(s)
provider={i:(-1-j//32,j%32)for j,i in enumerate(used)};joinparts=[]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for bmeta in m['blocks']:
 k,j,end=bmeta['block'],bmeta['start'],bmeta['end'];I=set();seen=set()
 for i,w,rr in rows[j:end]:I.update(x for x in rr if x not in seen);seen.add(i)
 I=sorted(I);slots={i:k for k,i in enumerate(I)}
 for i,w,rr in rows[j:end]:slots[i]=len(slots)
 O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
 D=d/f'G9D{k:05d}.lean';B=d/f'G9B{k:05d}.lean';A=d/f'G9A{k:05d}.lean'
 assert sha(D)==old[D.name] and sha(B)==old[B.name]
 ds=D.read_text();il=ast.literal_eval(re.search(r'def inputs : List Nat := (\[.*\])',ds)[1]);ol=ast.literal_eval(re.search(r'def outputs : List \(Nat × Nat\) := (\[.*\])',ds)[1])
 assert il==[words[i]for i in I] and ol==[(slots[i],words[i])for i in O],k
 deps=sorted(set(provider[i][0]for i in I));dmap={j:i for i,j in enumerate(deps)}
 srcs=[f'{R}.get {-j-1}'if j<0 else f'Q7Direct.G9B{j:05d}.outputWords'for j in deps]
 routes=[(dmap[provider[i][0]],provider[i][1])for i in I]
 ans=f'Q7Direct.G9A{k:05d}';bns=f'Q7Direct.G9B{k:05d}'
 s=f'import G9Roots\nimport G9D{k:05d}\n'+''.join(f'import G9D{j:05d}\n'for j in deps if j>=0)+f'''namespace {ans}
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
 exp=lambda j:f'h {-j-1} (by decide)'if j<0 else f'Q7Direct.G9A{j:05d}.sound h'
 if len(deps)==1:s+=f'  subst s\n  exact {exp(deps[0])}\n'
 else:
  s+='  rcases hs with '+'|'.join(['rfl']*len(deps))+'\n'
  s+=''.join('  · exact '+exp(j)+'\n'for j in deps)
 joinparts.append(s+f'end {ans}\n')
 for oi,i in enumerate(O):provider[i]=(k,oi)
for j in range(0,nblocks,16):
 k=j//16;end=min(j+16,nblocks)
 s=(f'import G9J{k-1:04d}\n'if k else '')+''.join(f'import G9A{i:05d}\nimport G9B{i:05d}\n'for i in range(j,end))+''.join(joinparts[j:end])
 (d/f'G9J{k:04d}.lean').write_text(s)
f=d/'G9Done.lean';s=f.read_text().replace(f'import G9J{(nblocks-1)//16:04d}\n',f'import G9J{(nblocks-1)//16:04d}\nimport G9RootProof\n').replace('Q7Direct.G9Roots.sound','Q7Direct.G9RootProof.sound');f.write_text(s)
m['pre_root_chunk_hashes']=old;m['root_chunks']=N;m['root_chunk_words']=32;m['root_parts']=[f'G9RootPart{j:03d}'for j in range(N)]
files=sorted(d.glob('*.lean'));m['source_sha256']={p.name:sha(p)for p in files};m['source_count']=len(files);m['source_bytes']=sum(f.stat().st_size for f in files)
assert all(m['source_sha256'][f]==h for f,h in old.items()if re.fullmatch('G9[BD][0-9]{5}.lean',f))
(d/'manifest.json').write_text(json.dumps(m,indent=2))
print('REWIRED',N,'root chunks',nblocks,'exact B/D unchanged',m['source_count'],'sources',m['source_bytes'],'bytes')
