import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c2c2c31a503ae010d175b3f410b00019f31e4350180360500582c34d301080516011b40023d221f0e002d2d712e8502f001050309135409053808391000582c34d301081c1b400d3209191f0d003a04af043d040003972d44328f0a08022c0a350906131f0e002c2c2c31a503ae010d171a413f410c002c2c2c34d301081728011707050d070d12030f17182015005802bf2d329408770d1220091906190d002c5801e52e32c001050305160615022d120d3209191a0515002c2c2c34d3010805171a41023d0405380f002d32fd1f20043d600f0f01051a0c002e328c49374132093308012c5801e52e32c001050305160615022b02120d32091304018401e52e32c00108051c15022b02120d3205041808130515002c2c30e5049a0121031a033e020b3209380f0001050c120111092221245a0b002c2c2c31a504092c2c2c02932f9203ae010d171a410b03582c02932f9203ae010206051204011a21203f083912002e328c34010203010205070f202a1f320503110202912e328c340102030305070d021b210e143d11032c02912e328c340102030305070a05011a431d20083405150002bf2ea603e6340102060516011a431e1f0e022d2d7130f501050309103e19090538083910002e30c301c93401050305070a05011a053e0b131f053714012c01872d2f33c80103020f101a4106061a1e0c100e0d14012d02a52f30b710120d0302122a0e02301719100e0607051500150a03020f2d0f31144c0a002c2c2c31a503ae01090401f2090002912e2fdc02b0340102030404070f1b2f143d050334130102912e2fdc02b0340102030404070f1b2f143d0503211314012e2fdc02b0340105040b371b12090b3205033411012d44319b340102030103040402101b0705091307140a33050a2d051a002c2c01882fdd01b502e5010904720245390d002d33f701050103081201421b1e600d002c2c01882fdd01b502e501090472023e0c022c30e501b501e97c010904175b021d210d020291308902e50102030404070f01421b3e07391000010203010304070f011a0c1c1b3e0e3210000105040813114c241d090204b4043903002c2c01882fdd6c03ae0109047248380c002c02bd2e32c00105010304070f430712020407122005043316012c02bd019f31cf0105010304070b05231f19020406130702180806121b051b0034cb600105040b0b045c021d091b08152010002c2c30e5049a010916055b020b12291f190f00,898) else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13State : ∃ b : Nat → Nat, b = (fun i => if i<5101 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i else (Classical.choose u13Fresh) (i-5101)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5101, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<48, ∃ k, ((Classical.choose u13Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5149, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3296, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<5149, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u13State]
    by_cases h : j<5101
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-5101) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
