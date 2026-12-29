import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x582c018b018832c00102071906164102020912342d1200039732c001050405060b03060e0841020e0f140c141b0d05160003977131cf01050405060b090e08112907020e0f051b050c3017002d31d3413e023f3f050c07090b016001050405060b090e19072207020e0f053c20130017018830c70f03020f1437222f10041b120f005801e32f2d2d2ee703ac0102030408111c152e0a0310141b05280518005802bf2d2ee703ac0102030408111408152e0a082c0e050910080c18002d31fc01eb03005d348d0c022230040208032f2fc004cd0c022236070334c9210c02223402420e040a0031ea7812030031ea78080a0400019d31e401eb03002c2c2c01e632ed01090471037e0b00028f5b2fdd03900102030405061f0b051c22023c3b05130014164a029c01020309052b051c243c0e01582c5d018932ed010904155c03013d400e00028f5b2fc1023a0a444242019e0109051009010b0b210613270a51180102bb2f5a019e2dc91c03900105010305030d0a1605020c020c0c0d09010306072d0e2d052000582c018b5b32ed01090415065603011c0e02028f2d339b01020301030401060e065603010a12214014002d32cf4c01020301030401030a07061602050e2b03011c210e2d051a0002a207030202010d0723020201091a1a46321100028f5b5a3293010302010305030e091605020c020c0c0a0c0103020512051c401e0002bb2f5a019e2dc91c019860019801050103050316011605020c020c0c0d0901030204072d200302e95b019e2dc91c0390010504082d0205040802042a01030607051f090e2d051c00028f2d2fef018802a40105010305030e091605020c020c160c010307060c21401c0003c101a130f5010504082d070c022e0406340202010906270516002c5d2f2fc00487010904155c03013d400e002c2c2c5d018932ed0109195c0a042c2c2c5d018932ed0109190656030b32410f00028f2d2fef1c03900105010305060d01050106050413171d03040202021e0d08050a061a1222003801c00703051405071003093d780d00028f2d2fef1c03900105010305060d06010b04090a15021d03040202021e060708050a061a122300028f2d2fef021a6e6401c81806010b040801050c1017130c12060708050a2d051d0001c50e2c0604175d07012c029132ba340105040b141b3b030b1220411000019f2ea30202f64937330e323c050b003a01be0304030b13190a172637410d002c2c2c01e632ed010904165b037e0c002c2c2c018b5b32ed01091a020356030b131f10012c018a01872ed403e63401091a020316400d042c018a2fdb029c01fe01091a0203160c34030b0f022c018a2fdb01fe029c01230203371f0e32410e0003c13296010504081716070c020c160c043903020109200804061800019f319b4937413704330509002c2c2c01e632ed010904165b033e0c0101c007380309156007012c2c2c018b5b2d32c001091a020356030b13204012002c2c2c01b8339b010904160556033e0d022c2c2c01b8339b010904160556031d21053b100033b40c021a08780e0408002c2c2c018b2d339b060c2c2c2c018b2d5b32c001091a05391d030b12213b12012c2c2c018b2d5b32c001091a05391d030b12210437051400,1182) else (0,0)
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
theorem u13State : ∃ b : Nat → Nat, b = (fun i => if i<4915 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i else (Classical.choose u13Fresh) (i-4915)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4915, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<57, ∃ k, ((Classical.choose u13Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4972, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3296, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4972, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u13State]
    by_cases h : j<4915
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4915) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
