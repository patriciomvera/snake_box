import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c01b701b62ff678781f0802570d730c0002e901f930f50105040b0a4320043f09320e002c01e35b01b5432e2ec801ff0105040802150d4307020406130b1a1c0e121a0034af01807c060618203c0800049f432ef701fe01050408343c043f09320e005b01b5432e2ec8333438600102030408020c09110a5b01b5432e2ef9022e06386001050408020c0202050d4307021d0506360e121d005b01b5432fd70601980105040810070d43091d0206035614005b01b5432fa736386001020304080e03060d4307021d0506362018005b319f01e010070d43260808044d0c002d32bb611f0108571f050f2d200c0033af01fc060e018b045d07002c2c2c018b33c801091c0357020b393a0e00028f2d01e3432ef701fe01050408170d4307021d09290f20140001887130c1340105040b6d0a132f111c050f00582c018b33c80102071c0357020b13260b2f10002c2c2c018b33c8050b2c2c2c018b31ac029c01091c0357020b1a1f1a201100582c018b33c801091c035702010a390d02582c018b33c8040c582c018b31ac029c01091c035702010a37020b2f11002d01e34330f50105040816010d043f091d0209561200028f5b2d2d5b432e2efb01cc010203040802150d430908150803051f030f0e121d000105040810060111301828560c0003972d5b43319e401011182c030f0c012d32bb60010504080e090d4307021d05043820120001887130c1340105040b6d0a13250a111c0510002d31cf01e0101206631008490a00582c018b31ac029c01022303570d13260b2f0f0031ac028c10150a030204143232170f0d0401e52f0187432e2ee701d0101f0302050e0f5a260b1d0d0514002f5c02d230e6100105041c0359010a162e0f01582c018b029031b80103061c035702010a440f01582c018b02902e8c0190029c22040357030c042f5c02d22eda028c36060c36150a162e2f0e000204ad403d04002f2f2d02d22faa01bc34021632150a16141a2f100003c7432dc90202b2019f020e490a02740c002c2c2c018b33c801091c0357020b390d0e01582c018b018832c00102071c035702010a460f0101842f5c018830c201fe0105041c035702010307100301842f5c018830a4029c0123020201570303010632141201018b31d801f0181f4c0a06402d0a002d2d712fdd01c001222e0e3808390c002d329f7f205d0303064709015801b701882ea6049a0102071c01025702010a321411012f2d2d319f01807c0303010d12010222350303061a2d2d1500585b01882f01b543319b0102570d320933050f0001f807061b20380600582c01b75c32c00102071f5702010a33130f01582c029332c001091d0216053e010a330b082d11002d31df018040380a0528050900582c01b75c32c00102071e01223502010a33132d1200018402bf019f30f5010504082d03020e022e0109340b03052815015802bf2d2d712e2d9a03ad0102030408160116020a2e090a34040a051b0d051c002c2c2c018b33c801091c0357020209390d2d1000582c01e52e30c8083201be03071e1702211e0d320a0a0d20150033873a01be03070b13190a172637410d002e328c49374132050532050a0002912f2f930201b23a7e4003070b131801211e460d0d201400582c018b33c801020719030357020209390d2d1100,1198) else (0,0)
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
theorem u13State : ∃ b : Nat → Nat, b = (fun i => if i<4972 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i else (Classical.choose u13Fresh) (i-4972)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4972, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<61, ∃ k, ((Classical.choose u13Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5033, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3296, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<5033, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u13State]
    by_cases h : j<4972
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4972) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
