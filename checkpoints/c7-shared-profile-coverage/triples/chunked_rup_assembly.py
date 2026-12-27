"""Source-only root-chunk A route. B replay source/data unchanged."""
def assembly(tag,k,provider,inputs):
 b=f'{tag}B{k:05d}';name=f'{tag}A{k:05d}';ns=f'Q7Direct.{name}';bns=f'Q7Direct.{b}';rns=f'Q7Direct.{tag}RootChunks'
 deps=sorted(set(provider[i][0]for i in inputs))
 dm={j:i for i,j in enumerate(deps)}
 srcs=[f'{rns}.get {-j-1}'if j<0 else f'Q7Direct.{tag}B{j:05d}.outputWords'for j in deps]
 routes=[(dm[provider[i][0]],provider[i][1])for i in inputs]
 s=f'import {tag}RootChunks\nimport {b}\n'+''.join(f'import {tag}A{j:05d}\n'for j in deps if j>=0)
 s+=f'namespace {ns}\nopen Q7Rup\ndef sources : List (List Nat) := ['+', '.join(srcs)+']\n'
 s+='def route : List (Nat × Nat) := ['+', '.join(f'({a}, {b})'for a,b in routes)+']\n'
 s+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem indices : indexOK sources route = true := by decide +kernel\n'
 s+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem mapping : {bns}.inputs = gather sources route := by decide +kernel\n'
 s+=f'theorem sound {{f : Nat → Bool}} (h : {rns}.ValidRoots f) : ∀ w ∈ {bns}.outputWords, Sat f (val w) := by\n'
 s+=f'  apply {bns}.sound\n  rw [mapping]\n  apply gather_sound sources route _ indices\n  intro s hs\n  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
 arg=lambda j:f'h {-j-1} (by decide)'if j<0 else f'Q7Direct.{tag}A{j:05d}.sound h'
 if len(deps)==1:s+='  subst s\n  exact '+arg(deps[0])+'\n'
 else:
  s+='  rcases hs with '+'|'.join(['rfl']*len(deps))+'\n'
  for j in deps:s+='  · exact '+arg(j)+'\n'
 s+=f'end {ns}\n'
 return name,s
