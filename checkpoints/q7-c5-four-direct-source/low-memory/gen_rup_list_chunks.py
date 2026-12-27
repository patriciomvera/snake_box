"""Memory-bounded per-learned-clause RUP proofs.
Reuses exact parse, dependency routing and manifests from gen_rup_chunks.py.
Each clause gets a tiny testList kernel check; no evolving Store evaluation.
"""
import argparse
from pathlib import Path
import gen_rup_chunks as base
def source_block(tag,k,inputs,ts,outs):
 name=f'{tag}B{k:05d}'; ns=f'Q7Direct.{name}'
 n=len(inputs)
 s=f'import RupList5\nnamespace {ns}\nopen Q7Rup\n'
 s+='def inputArray : Array Nat := #['+', '.join(map(hex,inputs))+']\n'
 s+='def inputs : List Nat := inputArray.toList\n'
 s+='def inputMask (i : Nat) := val (arrayWord inputArray i)\n'
 s+='theorem inputProof {f : Nat → Bool} (h : ∀ w ∈ inputs, Sat f (val w)) (i : Nat) (hi : i < inputArray.size) : Sat f (inputMask i) := array_input inputArray h i hi\n'
 for j,(w,count,code) in enumerate(ts):
  slot=n+j;rr=[]
  for i in range(count):rr.append(code%32768);code//=32768
  assert code==0 and max(rr)<slot
  s+=f'def c{slot} : Nat := val {hex(w)}\n'
  cls=[f'inputMask {i}'if i<n else f'c{i}' for i in rr]
  ps=[f'inputProof h {i} (by decide)'if i<n else f'v{i} h' for i in rr]
  s+=f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\ntheorem v{slot} {{f : Nat → Bool}} (h : ∀ w ∈ inputs, Sat f (val w)) : Sat f c{slot} :=\n'
  s+=f'  testList_sound c{slot} ['+', '.join(cls)+']\n    ⟨'+', '.join(ps)+', True.intro⟩ (by decide +kernel)\n'
 s+='def outputWords : List Nat := ['+', '.join(hex(w) for _,w in outs)+']\n'
 s+='set_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\ntheorem sound {f : Nat → Bool} (h : ∀ w ∈ inputs, Sat f (val w)) : ∀ w ∈ outputWords, Sat f (val w) := by\n'
 s+='  intro w hw\n  simp only [outputWords,List.mem_cons,List.not_mem_nil,or_false] at hw\n'
 if outs:
  s+='  rcases hw with '+'|'.join(['rfl']*len(outs))+'\n'
  for i,w in outs:s+=f'  · exact v{i} h\n'
 else:s+='  contradiction\n'
 s+=f'end {ns}\n'
 return name,s
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('dest',type=Path);p.add_argument('--adds',type=int,default=1000);p.add_argument('--hints',type=int,default=18000);p.add_argument('--bytes',type=int,default=500000)
 a=p.parse_args();base.source_block=source_block;base.generate(a.tag,a.cnf,a.lrat,a.dest,a.adds,a.hints,a.bytes)
