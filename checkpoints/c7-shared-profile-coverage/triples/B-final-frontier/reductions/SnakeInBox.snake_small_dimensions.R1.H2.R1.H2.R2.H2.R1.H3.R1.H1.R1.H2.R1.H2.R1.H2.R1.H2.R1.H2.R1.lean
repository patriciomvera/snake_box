import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈p, ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) → ∃ f, S f
def H2 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → f 35
def H3 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → f 99
def H4 : Prop :=
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
∀ f, S f → ¬ (f 35 ∧ f 99)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm ha hb hc z inj rel side l holes seen dbl
  obtain ⟨f,hf⟩ := hm z inj rel side l holes seen dbl
  exact hc f hf ⟨ha f hf, hb f hf⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
