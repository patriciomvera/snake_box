import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u19Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c5802937031d001061e1a410d033209082d10002c02eb702fae04045a01c001060e030d1a020f0a260d3e08161717002c2c2c5c5c2e2d33c00d250a042c5801b72f2d2eb01403fc01061e0c0e410d020b181009072e1600702e8d4b5e01da4001060e0d0f06084132100905032d14002c5802932eb01403fc01061e0c0e410d020b180511032c5802bf2e841401e0029c071b031a410d02281410022c2c2c5c5c2e593294023d410d3509072e10005802bf2ed101a701e83407384e0638082d0d00028f2f01cb2d2ef934019434070e1b010e3a142b1311032c028f2f019d2dc01403fc02050e100a020e3a070d023313042c03db01892cb71403fe041f0a0205093a070d02280b09082815015801b72f2ef103b04c072a0e3a1403010907112001230505150001e30d0e0148050201dd060d0f06423907012c01b72f31f578081a0f0e3a070d254e0e002c2c2c5c5c2e2d32bf01810d3509350d002c2c2c5c018a2d32bf320e410d3509062f0f002c2c2c5c5c2e32fb07022c2c2c5c5c2e32ed0e01be340a002c58018b2d5b705b2e8402f107380c2e070d370d110102eb705b30f5070e2a09314602100c012c58018b2d5b705b2e8402f10711270c2e070d35020d13012d31dd01804332030f2f08005b2e8402b14001060e2a0901300742020c3010002c58018b2d5b702dc0019f02f107110d1a0c350d360e120134ad01807e0d02330f070158018b2d01cb2dc0029201807e07110d1a0a02350d32040e13012d31dd0180433506092f080001e32d01cb2dc002921e20427e070806101a0504011a120403db5b2ce5039201803d20041d0d353e0c0001fe01060e2a0a01b707002d31dd01804335061226080034ad01807e0d12231f1f08002c2c2c31ef02e40806171a0c3501800c002c2c2c5c018a2d2ec4048a724c072d0c0001b72f2edd01ac7401807003040e0f011a0c35143c110101f00f050b181930070003040e0a0513080c01b5090031da0189018070070e2a41140b31300c002c2c2c5c018a2d2ec4048a724408072d0d0032c702e403040e2a0c1c030e1060180d0001f807052b111f217808002c5830d7019802e4040338410d370f190c030510002c2c2c5c018a2d2ec4048a72440404070d012c2c2c31ef02e340410d370f2d0b002c2c2c5c01b72ec403fc0e314144040407191410002d2e9102cc1f20782907032d30dd018037091709240f050a0001ac02e403040e101a0c55600a0001fc030a02350f2d07002c5802932eb014019802e4071e1a0c350d0334040b191413002c2c2c31ef02e4081d1a0c350d3704380e002c2c2c5c018a2d2ec4048a7209062c2c2c5c01b72ec40483073141440b052c5802932eb01403fc0707171a410d3704040718151200,997) else (0,0)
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
theorem u19State : ∃ b : Nat → Nat, b = (fun i => if i<4892 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i else (Classical.choose u19Fresh) (i-4892)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4892, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<56, ∃ k, ((Classical.choose u19Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4948, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3372, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4948, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u19State]
    by_cases h : j<4892
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4892) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
