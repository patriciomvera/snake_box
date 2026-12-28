import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u19Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3040e030c04200318019d0a002c2c2c5c01b733804d442f090002bf2d2fa37801f80301a4231d190a002c2c2c5c01b7338027264409012c2c2c5c01b733804d07032c2c2c5c01b73380202d370d2f0b00319b01f602af0a062618030105132719251c0f0002a0190501112b02435a090001c1320c18180506002c2c2c5c01b733804007022c2c2c5c01b73380231d0d730a00369728183f120b0407050c080b002c2c2c5c01b733802307042c2c2c5c01b73380200304190d730c002d31dd019d021014350638090002eb2d435b30fb1e01112a0304122d1902102f11002c03db5b319a1b2316070d32050d2a050e0002e95a01cd2cb75503e01b060c022c0d390c2e0f00019f318a01e00b040031bc018a02002ed103d801b03b04002c2c2c5c5c2e2c32cf01f2090002e92d455b2ff97b07011e112a0613143202030112012c2c2c5c33f7404d32063b0a00018402912d329507390b15030412070d3203023c11002d455b30f6051e01112a06132d1902040f015b30b501801f0404193f08022c2c2c5c33f7403f0e32063b0b00319b0490150f271803010513023e251c0e002c2c2c5c33f7403f0e3202043b0c002c2c2c5c5c2e2c32cf3101c10a002c2c2c5c5c2e32fb3141450a012c01e32d2f8b04900e070509021a410d0d032c2c2c5c5c339b03211b41010c36020e012c2c2c5c5c339b030b3109042c2c01b72d2f8b0490030b070509021a41440f022c2c2c5c5c339b03211b41020b37010e015b2ef701fe0114105d3d02040a012c2c2c5c5c2e32ed3f41030a383b0d00,573) else (0,0)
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
theorem u19State : ∃ b : Nat → Nat, b = (fun i => if i<4782 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i else (Classical.choose u19Fresh) (i-4782)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4782, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<39, ∃ k, ((Classical.choose u19Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4821, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3372, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4821, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u19State]
    by_cases h : j<4782
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4782) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
