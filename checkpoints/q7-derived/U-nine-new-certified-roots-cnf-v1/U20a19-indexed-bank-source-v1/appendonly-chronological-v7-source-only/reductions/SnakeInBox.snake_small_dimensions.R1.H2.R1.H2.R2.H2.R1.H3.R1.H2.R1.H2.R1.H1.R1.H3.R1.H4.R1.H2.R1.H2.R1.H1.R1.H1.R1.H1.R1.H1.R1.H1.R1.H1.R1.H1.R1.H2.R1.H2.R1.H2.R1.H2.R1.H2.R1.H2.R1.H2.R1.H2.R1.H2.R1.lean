import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u19Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x17018831d001eb040033f46273030001b333bb02002d2ee504ad01af040034a2627303005b31d001eb03005b32ca4031040001801f213f03020408080001e0100e0141018a06002f32a50180571009123e08090001e0011707050d0707002d35b27303002fa9059629040400019b33a42d03002d35b0730300080403210c03050a1e24640b0034e7166273040033af01fc0c092f407c070002eb200401d50400329b01ec0180780d3b1f1908002f33ec0185025405002c2c2c5c348501f206002fa903d801eb03002c2c2c5c5c2e32fb01f208002c2c2c5c5c018732d3410d340208062f0e0003db2e8d03c315101a057c01102604050d004331e601eb030031e60206780801050408002c58018b2d01872e844d4a02f9070e101a41410208351200028f2d0187019f2ce50490071e120805102c0f2809010708010b2416002c0397019f2fb401c1070e2a2f2a1f0a0208350f0034d315032703024c304009002c2c2c02bf2ed103c2404e340208350c002c2c2c5c5c2e32fb01b63c09002c58018b2d01872e840490071e120809013708050b1f09010307051818012d0187019f2ce503a070071e120805040c2c0f091f09010f011716012c01e32d0187019f2ce50490071e120804050307022c080502091f0a03070518181c0034d315031f080306012522300b350d002c2c2c5c5c2e32fb01b604380a002c2c2c5c01e32e9803fb191f080c350d03300103053713002c2c2c5c01b732c738410d090603972d019e2db20803bb0738130239330103040335110003972d019e2db20803bb3f15393301030403062f10002c2c2c5c5c2e32fb01b10504380b002c58029332c0071e1a430b3202030403072e10002c58029332c0071e1a41010c32020304033510002c2c2c02bf019f30f40838410d3202033c0e002c2c2c5c018a2d2ec4048406723f020304030f015802932eb01403807c08060a020b030f080c350d03280702031602319b14018b4f081e01807c010706010603020b030f080309350d2b0c07351b002c2c2c5c5c2e32fb71018109002c2c2c5c5c2e32fb72423e0a002c2c2c018b2d2e32ed0206373a070d350f2f10002c58018b2d2e019d31d00707310a0a048731d0010607072a0a250b070d3509060f0204b52d2efd380a0401b207030431030403250b1138010803032a17012d2efd4204019a1807030434040201250b4a0701032d0515000401bc0434040201111455040403320e0004875b30f501060e2a0a30070d350207052b0511002c2c2c5c5c2e2d33c00d3509072e0d0001f00f0504191f3007002c028f2f2d019e2d30f501060e2a4e02082b09082805130034870180780d027106002c2c2c01e62d7031d001241a410d033209082d1100,992) else (0x4334890401d604002e348501f203005936a502000205a96b030036d11f2130080601070800,37)) else (0,0)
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
theorem u19State : ∃ b : Nat → Nat, b = (fun i => if i<4948 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i else (Classical.choose u19Fresh) (i-4948)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4948, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<69, ∃ k, ((Classical.choose u19Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5017, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3372, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<5017, ∃ k, ((Classical.choose u19State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u19State]
    by_cases h : j<4948
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4948) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
