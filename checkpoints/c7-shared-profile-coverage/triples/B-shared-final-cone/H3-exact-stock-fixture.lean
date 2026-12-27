import Lean

def Target : Prop :=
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

/- Exact short dependency cone of archived LRAT row 33891: rows 26181, 29319, 8643, 27220; nine CNF input clauses 5973,5976,5971,1624,1626,1629,4600,4602,4605. -/
theorem solution : Target := by
  intro f hs hBoth
  rcases hs with ⟨_,hd,_,_,hf,_⟩
  have d0 := (hd ⟨34,by decide⟩ hBoth.1).1
  have d1 := (hd ⟨98,by decide⟩ hBoth.2).1
  change ([36,33,39,43,51,3,99] : List Nat).countP f ≤ 2 at d0
  change ([100,97,103,107,115,67,35] : List Nat).countP f ≤ 2 at d1
  have h39 : f 39 ∨ f 103 := (hf ⟨38,by decide⟩ (by decide)).1 (by decide)
  have h43 : f 43 ∨ f 107 := (hf ⟨42,by decide⟩ (by decide)).1 (by decide)
  have h51 : f 51 ∨ f 115 := (hf ⟨50,by decide⟩ (by decide)).1 (by decide)
  have n0a (a : f 39) (b : f 43) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n0b (a : f 39) (b : f 51) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n0c (a : f 43) (b : f 51) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n1a (a : f 103) (b : f 107) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  have n1b (a : f 103) (b : f 115) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  have n1c (a : f 107) (b : f 115) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  rcases h39 with a | a <;> rcases h43 with b | b <;> rcases h51 with c | c
  all_goals first | exact n0a a b | exact n0b a c | exact n0c b c | exact n1a a b | exact n1b a c | exact n1c b c

#print axioms solution
