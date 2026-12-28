import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u19Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c5802912eb21403fc0123011a410d270b030210022c01e32d2f8b0490150f011a41010c270b050110012c2c2c5c018a2ef103fb0f3101863b0b002c02e92d455b30f40304011d01110907331437010619170516002d455b30f4081d011f04180c0d0840041f041812002c02e92d3297041e011110020315030412070d35020103381600582c5c018a32ec0906250c42122110013b0f002c33db77043c4e7307002c2c02bd2d452dc00490060e0f021a070e22173305053614002c03db5b2ce504b3021a0205034437013b0e0004892d319802019e02063508002c2c2c5c5c5a32c10e161b0181400c002c2c2c5c01b630cb01ff0531023e4306011e1910002c2c2c5c01b632c10a35400e3e350c002c2c2c5c01b630cb0284310209354306011e1910007728243506013707002c2c2c5c33f7241b400e3304013b0d002c02bd2d455b30c1343f3a143301030105310511002c2c2c5c33f7241b400e33020323180e002c2c2c5c5c339b241b410d33053b0d005b30f528170a020f100e093f0104051e1810002c2c2c5c5c339b241b241d0d33050d012c2c2c5c5c339b241b241d0d3302033b0f0001a002d8572004651906050c0a010184018b2d2f8b4d01c601fd150f011a0309185d0203031e120815002c2c01b72d319d3e01c0150c041a053c0d330203211a13002c2c02bd32c2150f011a241d0d330202013b100001c137071c140506002c2c02bd318201c0150f011a21031d0d330202013b12002d30c17f180822370730050a002c2c02bd32c2150c041a023f0d3302033b0f0034ad01807e0d15203e07002c02e92d732d2fb501c03f0c150308150d320302041904160516002d732d319920040315061346081d0d010f08070c051c0303090a3b301c0d0003dd2f2d8403c3150f0f30510b10310c005b2d8403837f20041d3f03023c0b002d01f95b2d8401f5020828018c250f0818071506133b0b25170516002c03db2dc01403fc150f011a0c350d32061e021b110034ad019f043c1f0d353e080001c132050718180507002c2c2c5c5c2e32a746241b410d32060e022c58018b2d2e2edd03ca4624011a410d0d250402211a13002c02e92d455b2dfc4f02b01e011109022205181f070a1818180817002d01cb5b2ce501ac018450721e242c100f0a27221e061a13002f2d845f02d40180431d1014070a01028f2d2e019d01892cb74d5f0184440408019024011a05072405054906180402151b01028f2d2e58455b2ce501ac01844808044646241b0c090f100303070d0d0a0f0f0618060e070522002d30fd627e031503041101143506380e002d2ce501ac01cc380180280315031508240f2d2010002d01cb5b2f9550721e1f051319100f0a491e061a12002f01cb2d2e9101cc01e0031503157f04050d00,1011) else (0,0)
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
theorem u19State : ∃ b : Nat → Nat, b = (fun i => if i<4730 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i else (Classical.choose u19Fresh) (i-4730)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4730, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<52, ∃ k, ((Classical.choose u19Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4782, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3372, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4782, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u19State]
    by_cases h : j<4730
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4730) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
