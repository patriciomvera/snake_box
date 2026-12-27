"""Exact 32-root routing rewrite for a generated direct RUP project (B replay bytes unchanged)."""
import json,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);o=Path(sys.argv[2]);o.mkdir(parents=True,exist_ok=True)
d=json.load(open(p/'blocks.json'));tag=d['tag'];N=(d['root_count']+31)//32;R=f'Q7Direct.{tag}RootChunks';RN=f'Q7Direct.{tag}Roots'
root=f'import {tag}Roots\nnamespace {R}\nopen Q7Rup\ndef chunks : Array (List Nat) := #['+', '.join(f'{RN}.r{32*j}'for j in range(N))+']\ndef get (j : Nat) : List Nat := chunks[j]!\n'
root+=f'def ValidRoots (f : Nat → Bool) : Prop := ∀ j, j < {N} → ∀ w ∈ get j, Sat f (val w)\nend {R}\n'
(o/f'{tag}RootChunks.lean').write_text(root)
provider={i:(-1-(i-1)//32,(i-1)%32)for i in range(1,d['root_count']+1)}
for m in d['blocks']:
 k=m['block'];I=m['input_ids'];B=f'{tag}B{k:05d}';A=f'{tag}A{k:05d}';ns=f'Q7Direct.{A}';bns=f'Q7Direct.{B}'
 assert hashlib.sha256((p/f'{B}.lean').read_bytes()).hexdigest()==m['block_sha256']
 deps=sorted(set(provider[i][0]for i in I));dmap={j:i for i,j in enumerate(deps)}
 srcs=[f'{R}.get {-j-1}'if j<0 else f'Q7Direct.{tag}B{j:05d}.outputWords'for j in deps]
 routes=[(dmap[provider[i][0]],provider[i][1])for i in I]
 s=f'import {tag}RootChunks\nimport {B}\n'+''.join(f'import {tag}A{j:05d}\n'for j in deps if j>=0)
 s+=f'namespace {ns}\nopen Q7Rup\ndef sources : List (List Nat) := ['+', '.join(srcs)+']\n'
 s+='def route : List (Nat × Nat) := ['+', '.join(f'({a}, {b})'for a,b in routes)+']\n'
 s+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem indices : indexOK sources route = true := by decide +kernel\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem mapping : {bns}.inputs = gather sources route := by decide +kernel\n'
 s+=f'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\ntheorem sound {{f : Nat → Bool}} (h : {R}.ValidRoots f) : ∀ w ∈ {bns}.outputWords, Sat f (val w) := by\n  apply {bns}.sound\n  rw [mapping]\n  apply gather_sound sources route _ indices\n  intro s hs\n  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
 exp=lambda j:f'h {-j-1} (by decide)'if j<0 else f'Q7Direct.{tag}A{j:05d}.sound h'
 if len(deps)==1:s+=f'  subst s\n  exact {exp(deps[0])}\n'
 else:
  s+='  rcases hs with '+'|'.join(['rfl']*len(deps))+'\n'
  s+=''.join('  · exact '+exp(j)+'\n'for j in deps)
 s+=f'end {ns}\n';(o/f'{A}.lean').write_text(s);m['assembly_sha256']=hashlib.sha256(s.encode()).hexdigest();m['assembly_bytes']=len(s.encode())
 for oi,i in enumerate(m['output_ids']):provider[i]=(k,oi)
# Exact root-chunk validity uses already verified physical root links, no global gather.
link=(p/f'{tag}RootLink.lean').read_text();imports='\n'.join(line for line in link.splitlines() if line.startswith('import '));s=imports+f'\nimport {tag}RootChunks\nnamespace Q7.KReach.{tag}ChunkValidity\nopen Wedge CertK Q7.KReach Q7.KReach.{tag}Public\n'
s+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\n'
assert tag=='P40331'
s+=f'theorem sound {{p : Path}} {{d t}} (h : Physical d t p) (ori : oriented p) (sub : [0, 40, 48, 33] ⊆ d) (fit : Wedge.KFifth.Fits [0, 40, 48, 33] [34] d) : {R}.ValidRoots (total t p d) := by\n  intro j hj\n'
s+='  have hcase : '+' ∨ '.join(f'j = {j}'for j in range(N))+' := by omega\n  rcases hcase with '+'|'.join(['rfl']*N)+'\n'
for j in range(N):s+=f'  · exact link{32*j} h ori sub fit\n'
s+=f'end Q7.KReach.{tag}ChunkValidity\n#print axioms Q7.KReach.{tag}ChunkValidity.sound\n'
(o/f'{tag}ChunkValidity.lean').write_text(s)
s=(p/f'{tag}Refutation.lean').read_text().replace(f'∀ w ∈ {RN}.words, Sat f (val w)',f'{R}.ValidRoots f')
(o/f'{tag}Refutation.lean').write_text(s)
s=(p/f'{tag}Group.lean').read_text().replace(f'import {tag}RootLink',f'import {tag}ChunkValidity').replace(f'{tag}RootLink.sound',f'{tag}ChunkValidity.sound')
(o/f'{tag}Group.lean').write_text(s)
(o/'blocks.json').write_text(json.dumps(d,indent=2)+'\n')
print(tag,N,'root chunks',len(d['blocks']),'exact reroutes; all B source hashes unchanged')
